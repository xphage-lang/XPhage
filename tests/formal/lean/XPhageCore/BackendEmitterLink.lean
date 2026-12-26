/- XPhage formal core — BackendEmitterLink: C++ emitter
   aggregate/variant/Vec lowering linkage. -/

import XPhageCore.BackendNestedHeap

namespace XPhageCore

namespace EmitterLink

/- ── C++ emitter linkage: aggregate / variant / Vec lowering ──

   The layers below mechanize abstract machines (stack slots,
   heap cells) and state plainly that the C++ emitter's
   lowering is not linked.  This layer is that link, in the
   translation-validation form the ownership linkage already
   uses (Pnueli, Siegel & Singerman, "Translation
   Validation", TACAS 1998): an abstract model of exactly
   what the transpiler emits for `forge`, `enum` and `Vec<T>`,
   proved ∀ over the modelled shapes, plus a finite linkage
   table (`emitterLinkageTable`) of emitted-C++ fragments
   that `tests/formal/check_emitter_linkage.py` checks
   against the real emitter's `--emit=cpp` output for a
   corpus program, which it also builds and runs.  A
   lowering change on either side alone — model or C++ —
   fails that check; that is the linkage, and its honest
   limit: it is not a CompCert-style proof that the emitter
   refines the model on every program (Leroy, "Formal
   Verification of a Realistic Compiler", CACM 52(7), 2009,
   is the standard this does not meet).

   What the emitter does, read from
   `compiler/xphage_codegen_transpiler/` (`emit_forge`,
   `emit_enum`, `emit_probe`, the SpawnExpr and Vec method
   emission, and the `_xp_vec` runtime class in
   `transpiler_detail.hpp`):

   - `forge F { x: int, y: int }` → `struct F { long long x;
     long long y; … }`, fields in declaration order, with
     fieldwise `operator==`/`operator<` over field VALUES
     (never raw struct memory).  `spawn F { x: a, y: b }` →
     a lambda that default-constructs `_xp_s_` and assigns
     `_xp_s_.x = a; _xp_s_.y = b;` in written order.
   - `enum E { A(int), B(int, int), C }` → `struct E {
     enum class XpTag {A, B, C}; XpTag xp_tag;
     std::variant<long long, std::tuple<long long,
     long long>, std::monostate> payload; … }`: one
     alternative per variant, in declaration order, a
     zero-payload variant as `std::monostate`, a one-payload
     variant as the payload type itself, a multi-payload
     variant as a `std::tuple`.  Construction is
     `make_B(a0, a1)`, which sets `xp_tag = XpTag::B` and
     `payload = payload_t(std::in_place_index<1>,
     std::make_tuple(a0, a1))` — the tag and the variant
     index are the same number, written by the same
     function.  `probe` is an if/else chain in arm order:
     `if (tmp.xp_tag == E::XpTag::B) { auto x =
     std::get<0>(std::get<1>(tmp.payload)); … }`, first
     match wins, a wildcard arm matches everything and arms
     after it are not emitted.  The `std::get<idx>` is safe
     exactly because the guard already established
     `xp_tag == idx`, and construction keeps tag and index
     in agreement (`std::variant`/`std::get` semantics:
     cppreference, "std::variant", C++17 — `index()` is the
     zero-based alternative, `get<I>` throws
     `bad_variant_access` on the wrong index; the model
     below is that contract with the throw as `none`).
     This is the defunctionalized tagged-union form of
     Appel, *Modern Compiler Implementation* (1998) and
     Appel & Jim, POPL 1989, in the emitter's own shape.
   - `Vec<T>` → `_xp_vec<cpp(T)>`, a value-semantics
     growable array (`push_back` appends, `operator[]`
     unchecked, `size()` the length, copy deep).  The
     surface operations lower to bounds-checked forms:
     `get`/`set`/`pop` check first and `panic(…)` with the
     contract message instead of reading out of bounds;
     `len` is `(long long)v.size()`; `push` is
     `v.push_back(x)`.  The model is the value semantics
     (a list); capacity, growth and reallocation are space
     behaviour and are not modelled, as with the heap
     layers' persistent cells.

   Honest scope: scalar payloads int/bool/str in the type
   model (float/char/closure/pointer fields, generics and
   monomorphized instantiations, impl methods, hash
   emission, Map/Set, tuples as a surface type, and the
   XIL/LLVM/Lysogen emitters are outside); values are
   mathematical (no 2^64 wrap, no padding/layout claim);
   panic is `none`, its message and exit path are pinned
   only as linkage-table fragments and corpus behaviour;
   aliasing through `ref`/`mut_ref` into a field or element
   is the ownership cores', not this layer's.  Not a
   whole-language claim; the limitations section stays.
   The model and proofs are this project's own. -/

/- ── Source and emitted type shapes ──

   `SrcTy` is the aggregate/variant/Vec fragment of XPhage
   types; `CppTy` is what `cpp_type`/`emit_forge`/
   `emit_enum` produce for it.  The two are separate
   inductives so the lowering is a real function with
   something to prove, not the identity. -/

mutual

inductive SrcTy where
  | int
  | bool
  | str
  | vec (elem : SrcTy)
  | forge (fields : List SrcField)
  | enum (variants : List SrcVariant)

inductive SrcField where
  | mk (name : String) (ty : SrcTy)

inductive SrcVariant where
  | mk (name : String) (payload : List SrcTy)

end

mutual

inductive CppTy where
  | longLong
  | boolean
  | string
  | xpVec (elem : CppTy)
  | structOf (fields : List CppField)
  | taggedUnion (variants : List CppVariant)

inductive CppField where
  | mk (name : String) (ty : CppTy)

inductive CppVariant where
  | mk (name : String) (payload : List CppTy)

end

namespace SrcField

def name : SrcField → String
  | .mk n _ => n

def ty : SrcField → SrcTy
  | .mk _ t => t

end SrcField

namespace SrcVariant

def name : SrcVariant → String
  | .mk n _ => n

def payload : SrcVariant → List SrcTy
  | .mk _ p => p

end SrcVariant

namespace CppField

def name : CppField → String
  | .mk n _ => n

def ty : CppField → CppTy
  | .mk _ t => t

end CppField

namespace CppVariant

def name : CppVariant → String
  | .mk n _ => n

def payload : CppVariant → List CppTy
  | .mk _ p => p

end CppVariant

/- The emitter's type lowering (`cpp_type` for the scalar
   and `Vec<T>` cases, `emit_forge`'s field list,
   `emit_enum`'s variant list), as a function on shapes. -/
mutual

def cppTypeOf : SrcTy → CppTy
  | .int => .longLong
  | .bool => .boolean
  | .str => .string
  | .vec e => .xpVec (cppTypeOf e)
  | .forge fs => .structOf (cppFieldsOf fs)
  | .enum vs => .taggedUnion (cppVariantsOf vs)

def cppFieldsOf : List SrcField → List CppField
  | [] => []
  | .mk n t :: fs => .mk n (cppTypeOf t) :: cppFieldsOf fs

def cppVariantsOf : List SrcVariant → List CppVariant
  | [] => []
  | .mk n p :: vs => .mk n (cppPayloadOf p) :: cppVariantsOf vs

def cppPayloadOf : List SrcTy → List CppTy
  | [] => []
  | t :: ts => cppTypeOf t :: cppPayloadOf ts

end

theorem cppTypeOf_vec (e : SrcTy) :
    cppTypeOf (.vec e) = .xpVec (cppTypeOf e) := rfl

/-- Nested vectors lower to nested `_xp_vec`, to any depth:
    the type-level shadow of the nested-heap layer. -/
theorem cppTypeOf_vec_vec (e : SrcTy) :
    cppTypeOf (.vec (.vec e)) =
      .xpVec (.xpVec (cppTypeOf e)) := rfl

theorem cppFieldsOf_length (fs : List SrcField) :
    (cppFieldsOf fs).length = fs.length := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    cases f with
    | mk n t => simp [cppFieldsOf, ih]

/-- Forge fields keep their names and their order: the
    struct's member list is the declaration list. -/
theorem cppFieldsOf_names (fs : List SrcField) :
    (cppFieldsOf fs).map CppField.name =
      fs.map SrcField.name := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    cases f with
    | mk n t => simp [cppFieldsOf, CppField.name, SrcField.name, ih]

theorem cppVariantsOf_length (vs : List SrcVariant) :
    (cppVariantsOf vs).length = vs.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    cases v with
    | mk n p => simp [cppVariantsOf, ih]

/-- Enum variants keep their names and their order, so the
    `XpTag` enumerator order and the `std::variant`
    alternative order are both the declaration order — the
    fact that lets one number serve as tag and index. -/
theorem cppVariantsOf_names (vs : List SrcVariant) :
    (cppVariantsOf vs).map CppVariant.name =
      vs.map SrcVariant.name := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    cases v with
    | mk n p =>
      simp [cppVariantsOf, CppVariant.name, SrcVariant.name, ih]

theorem cppPayloadOf_length (p : List SrcTy) :
    (cppPayloadOf p).length = p.length := by
  induction p with
  | nil => rfl
  | cons t ts ih => simp [cppPayloadOf, ih]

/-- Each variant's payload arity is preserved, so the
    alternative shape (monostate / single / tuple) the
    emitter picks is decided by the source arity alone. -/
theorem cppVariantsOf_payload_lengths (vs : List SrcVariant) :
    (cppVariantsOf vs).map (fun v => v.payload.length) =
      vs.map (fun v => v.payload.length) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    cases v with
    | mk n p =>
      show (cppPayloadOf p).length ::
          (cppVariantsOf vs).map (fun v => v.payload.length) =
        p.length ::
          vs.map (fun v => v.payload.length)
      rw [cppPayloadOf_length, ih]

/- ── Emitted values ──

   A value of the emitted C++: scalars, an `_xp_vec` as its
   element list, a struct as its field list, a tagged union
   as tag plus payload list.  The payload list is the
   tuple's elements (empty for `std::monostate`, a singleton
   for a one-payload variant). -/

inductive CppVal where
  | intVal (n : Int)
  | boolVal (b : Bool)
  | strVal (s : String)
  | vecVal (elems : List CppVal)
  | structVal (fields : List (String × CppVal))
  | variantVal (tag : Nat) (payload : List CppVal)

/-- Struct fields match the declaration list in order,
    name by name, each value well-formed at its field
    type.  Parameterized by the value predicate so the
    three well-formedness inductives stay non-mutual. -/
inductive FieldsWF (WF : CppTy → CppVal → Prop) :
    List CppField → List (String × CppVal) → Prop where
  | nil : FieldsWF WF [] []
  | cons {n : String} {t : CppTy} {v : CppVal}
      {fs : List CppField} {vs : List (String × CppVal)}
      (hv : WF t v) (h : FieldsWF WF fs vs) :
      FieldsWF WF (.mk n t :: fs) ((n, v) :: vs)

/-- A variant payload tuple is elementwise well-formed at
    the alternative's payload types. -/
inductive PayloadWF (WF : CppTy → CppVal → Prop) :
    List CppTy → List CppVal → Prop where
  | nil : PayloadWF WF [] []
  | cons {t : CppTy} {v : CppVal}
      {ts : List CppTy} {vs : List CppVal}
      (hv : WF t v) (h : PayloadWF WF ts vs) :
      PayloadWF WF (t :: ts) (v :: vs)

/-- Well-formedness of an emitted value at an emitted type:
    the invariant the generated code maintains.  For a
    tagged union it is exactly tag/index agreement — the
    tag names an alternative and the payload is that
    alternative's tuple, elementwise well-formed. -/
inductive CppValWF : CppTy → CppVal → Prop where
  | intWF (n : Int) : CppValWF .longLong (.intVal n)
  | boolWF (b : Bool) : CppValWF .boolean (.boolVal b)
  | strWF (s : String) : CppValWF .string (.strVal s)
  | vecWF {t : CppTy} {vs : List CppVal}
      (h : ∀ v ∈ vs, CppValWF t v) :
      CppValWF (.xpVec t) (.vecVal vs)
  | structWF {fs : List CppField}
      {vs : List (String × CppVal)}
      (h : FieldsWF CppValWF fs vs) :
      CppValWF (.structOf fs) (.structVal vs)
  | variantWF {vs : List CppVariant} {tag : Nat}
      {payload : List CppVal} {ptys : List CppTy}
      (htag : (vs[tag]?).map CppVariant.payload = some ptys)
      (hpay : PayloadWF CppValWF ptys payload) :
      CppValWF (.taggedUnion vs) (.variantVal tag payload)

theorem PayloadWF.length_eq {WF : CppTy → CppVal → Prop}
    {ts : List CppTy} {vs : List CppVal}
    (h : PayloadWF WF ts vs) :
    vs.length = ts.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem FieldsWF.length_eq {WF : CppTy → CppVal → Prop}
    {fs : List CppField} {vs : List (String × CppVal)}
    (h : FieldsWF WF fs vs) :
    vs.length = fs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem FieldsWF.names_eq {WF : CppTy → CppVal → Prop}
    {fs : List CppField} {vs : List (String × CppVal)}
    (h : FieldsWF WF fs vs) :
    vs.map Prod.fst = fs.map CppField.name := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [CppField.name, ih]

/- ── Forge lowering: spawn assignments and field reads ──

   `spawn` default-constructs, then assigns each written
   field in written order.  `assignField` is one
   `_xp_s_.name = v;` on the field list (replace the
   member, or — for a name the struct does not declare,
   which sema rejects before emission — append, so the
   function stays total); `assignFields` is the whole
   assignment sequence; `getField` is a member read. -/

def getField : List (String × CppVal) → String →
    Option CppVal
  | [], _ => none
  | (n, v) :: rest, name =>
    if n = name then some v else getField rest name

def assignField : List (String × CppVal) → String → CppVal →
    List (String × CppVal)
  | [], name, v => [(name, v)]
  | (n, w) :: rest, name, v =>
    if n = name then (n, v) :: rest
    else (n, w) :: assignField rest name v

def assignFields (base : List (String × CppVal)) :
    List (String × CppVal) → List (String × CppVal)
  | [] => base
  | (n, v) :: rest => assignFields (assignField base n v) rest

/-- Reading a field just assigned reads the assigned value,
    whatever the struct held before. -/
theorem getField_setField_self
    (vs : List (String × CppVal)) (name : String)
    (v : CppVal) :
    getField (assignField vs name v) name = some v := by
  induction vs with
  | nil => simp [assignField, getField]
  | cons p rest ih =>
    obtain ⟨n, w⟩ := p
    by_cases h : n = name
    · simp [assignField, getField, h]
    · simp [assignField, getField, h, ih]

/-- Assigning one field leaves every other field's read
    unchanged (the frame condition of the spawn lambda). -/
theorem getField_setField_other
    (vs : List (String × CppVal)) {name other : String}
    (h : other ≠ name) (v : CppVal) :
    getField (assignField vs name v) other = getField vs other := by
  induction vs with
  | nil => simp [assignField, getField, Ne.symm h]
  | cons p rest ih =>
    obtain ⟨n, w⟩ := p
    by_cases hn : n = name
    · subst hn
      simp [assignField, getField, Ne.symm h]
    · by_cases ho : n = other
      · simp [assignField, getField, ho, h]
      · simp [assignField, getField, hn, ho, ih]

/-- A lookup that succeeds in the left part of an append
    succeeds in the whole append, with the same value. -/
theorem getField_append_of_some {xs : List (String × CppVal)}
    {name : String} {w : CppVal}
    (h : getField xs name = some w)
    (ys : List (String × CppVal)) :
    getField (xs ++ ys) name = some w := by
  induction xs with
  | nil => simp [getField] at h
  | cons p rest ih =>
    obtain ⟨n, v⟩ := p
    by_cases hn : n = name
    · simp [getField, hn] at h ⊢
      exact h
    · simp [getField, hn] at h ⊢
      exact ih h

/-- A lookup that fails in the left part of an append is
    the lookup in the right part. -/
theorem getField_append_of_none {xs : List (String × CppVal)}
    {name : String} (h : getField xs name = none)
    (ys : List (String × CppVal)) :
    getField (xs ++ ys) name = getField ys name := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨n, v⟩ := p
    by_cases hn : n = name
    · simp [getField, hn] at h
    · simp [getField, hn] at h ⊢
      exact ih h

/-- The whole spawn sequence: a field read after the
    assignments is the last assignment to that field if
    there is one, and the default-constructed base value
    otherwise.  Later assignments win, in written order —
    the emitted lambda's semantics, for every base and
    every assignment list. -/
theorem getField_assignFields
    (base assigns : List (String × CppVal)) (name : String) :
    getField (assignFields base assigns) name =
      match getField assigns.reverse name with
      | some v => some v
      | none => getField base name := by
  induction assigns generalizing base with
  | nil => simp [assignFields, getField]
  | cons p rest ih =>
    obtain ⟨n, v⟩ := p
    simp only [assignFields, List.reverse_cons]
    rw [ih]
    cases hr : getField rest.reverse name with
    | some w => rw [getField_append_of_some hr]
    | none =>
      rw [getField_append_of_none hr]
      by_cases h : n = name
      · subst h
        simp [getField, getField_setField_self]
      · rw [getField_setField_other base (Ne.symm h) v]
        simp [getField, h]

/-- Assigning a well-formed value to a declared field keeps
    the struct well-formed (spawn preserves the invariant
    field by field). -/
theorem FieldsWF.setField {fs : List CppField}
    {vs : List (String × CppVal)}
    (h : FieldsWF CppValWF fs vs)
    (hnodup : (fs.map CppField.name).Nodup)
    {name : String} {t : CppTy} {v : CppVal}
    (hmem : CppField.mk name t ∈ fs) (hv : CppValWF t v) :
    FieldsWF CppValWF fs (assignField vs name v) := by
  induction h with
  | nil => simp at hmem
  | @cons n ft w fs vs hw hrest ih =>
    rw [List.map_cons, List.nodup_cons] at hnodup
    by_cases hn : n = name
    · subst hn
      have ht : ft = t := by
        cases hmem with
        | head => rfl
        | tail _ htail =>
          -- A second field of the same name would put the
          -- name in the tail's names, against nodup: a
          -- struct cannot declare a member twice.
          exfalso
          apply hnodup.1
          simp [CppField.name]
          exact ⟨.mk n t, htail, rfl⟩
      subst ht
      unfold assignField
      simp
      exact FieldsWF.cons hv hrest
    · unfold assignField
      simp [hn]
      apply FieldsWF.cons hw
      apply ih hnodup.2
      cases hmem with
      | head => exact absurd rfl hn
      | tail _ htail => exact htail

/- ── Enum lowering: make_*, tag guard, probe chain ──

   `makeVariant tag payload` is `make_<Variant>(…)`: it
   writes the tag and the `in_place_index<tag>` payload
   together.  `variantPayloadAt idx v` is the probe arm's
   guarded read: the `xp_tag == XpTag::<Variant>` test
   first, then `std::get<idx>(payload)` — `none` is the
   guard failing (arm not taken), never a wrong-index
   `get`, because the read only happens under the guard. -/

def makeVariant (tag : Nat) (payload : List CppVal) : CppVal :=
  .variantVal tag payload

def variantTag : CppVal → Option Nat
  | .variantVal tag _ => some tag
  | _ => none

def variantPayloadAt (idx : Nat) : CppVal → Option (List CppVal)
  | .variantVal tag payload =>
    if tag = idx then some payload else none
  | _ => none

theorem variantTag_makeVariant (tag : Nat)
    (payload : List CppVal) :
    variantTag (makeVariant tag payload) = some tag := rfl

/-- The probe beta law: probing a just-constructed variant
    with its own arm reads back exactly the payload tuple
    that was constructed — `std::get<tag>` after
    `in_place_index<tag>`. -/
theorem variantPayloadAt_makeVariant_self (tag : Nat)
    (payload : List CppVal) :
    variantPayloadAt tag (makeVariant tag payload) =
      some payload := by
  simp [makeVariant, variantPayloadAt]

/-- A different variant's arm never reads this payload:
    the guard fails, so the wrong-index `std::get` is
    never reached. -/
theorem variantPayloadAt_makeVariant_other {tag idx : Nat}
    (h : tag ≠ idx) (payload : List CppVal) :
    variantPayloadAt idx (makeVariant tag payload) = none := by
  simp [makeVariant, variantPayloadAt, h]

/-- Construction maintains tag/index agreement: a
    `make_<Variant>` value is well-formed at the tagged
    union whenever its payload tuple is well-formed at
    that variant's payload types. -/
theorem makeVariant_wf {vs : List CppVariant} {tag : Nat}
    {payload : List CppVal} {ptys : List CppTy}
    (htag : (vs[tag]?).map CppVariant.payload = some ptys)
    (hpay : PayloadWF CppValWF ptys payload) :
    CppValWF (.taggedUnion vs) (makeVariant tag payload) :=
  CppValWF.variantWF htag hpay

/-- Conversely, every well-formed tagged-union value's tag
    is in range and its payload arity is that variant's
    arity: no well-formed value carries a tag the payload
    does not agree with. -/
theorem variant_wf_tag_in_range {vs : List CppVariant}
    {tag : Nat} {payload : List CppVal}
    (h : CppValWF (.taggedUnion vs) (.variantVal tag payload)) :
    tag < vs.length ∧
      ∃ ptys, (vs[tag]?).map CppVariant.payload = some ptys ∧
        payload.length = ptys.length := by
  cases h with
  | variantWF htag hpay =>
    constructor
    · rcases Nat.lt_or_ge tag vs.length with hlt | hge
      · exact hlt
      · rw [List.getElem?_eq_none_iff.mpr hge] at htag
        simp at htag
    · exact ⟨_, htag, hpay.length_eq⟩

/-- One probe arm: a variant tag to match (`none` is the
    wildcard `_`), and the arm body as a function of the
    bound payload tuple. -/
structure ProbeArm where
  tag : Option Nat
  body : List CppVal → Int

/-- The emitted if/else chain: arms in written order,
    first match wins, a wildcard matches everything (and
    arms after it are unreachable, as emitted).  `none` is
    falling off the end of the chain. -/
def probeVariant (arms : List ProbeArm) (v : CppVal) :
    Option Int :=
  match arms with
  | [] => none
  | arm :: rest =>
    match arm.tag with
    | none =>
      match v with
      | .variantVal _ payload => some (arm.body payload)
      | _ => none
    | some idx =>
      match variantPayloadAt idx v with
      | some payload => some (arm.body payload)
      | none => probeVariant rest v

/-- First match wins: a matching arm at the head runs its
    body on the constructed payload, whatever follows. -/
theorem probeVariant_head_match (tag : Nat)
    (payload : List CppVal) (body : List CppVal → Int)
    (rest : List ProbeArm) :
    probeVariant (⟨some tag, body⟩ :: rest)
        (makeVariant tag payload) = some (body payload) := by
  simp [probeVariant, variantPayloadAt_makeVariant_self]

/-- A non-matching arm is skipped, not taken: the chain
    continues to the later arms. -/
theorem probeVariant_head_skip {tag idx : Nat}
    (h : tag ≠ idx) (payload : List CppVal)
    (body : List CppVal → Int) (rest : List ProbeArm) :
    probeVariant (⟨some idx, body⟩ :: rest)
        (makeVariant tag payload) =
      probeVariant rest (makeVariant tag payload) := by
  simp [probeVariant, variantPayloadAt_makeVariant_other h]

/-- A wildcard arm matches every variant and stops the
    chain: later arms are unreachable, exactly as the
    emitter stops emitting after `_`. -/
theorem probeVariant_wildcard (tag : Nat)
    (payload : List CppVal) (body : List CppVal → Int)
    (rest : List ProbeArm) :
    probeVariant (⟨none, body⟩ :: rest)
        (makeVariant tag payload) = some (body payload) := by
  simp [probeVariant, makeVariant]

/-- A duplicated tag takes the first arm (Maranget's
    first-match rule for the decision chain). -/
theorem probeVariant_duplicate_tag_first (tag : Nat)
    (payload : List CppVal) (b₁ b₂ : List CppVal → Int)
    (rest : List ProbeArm) :
    probeVariant
        (⟨some tag, b₁⟩ :: ⟨some tag, b₂⟩ :: rest)
        (makeVariant tag payload) = some (b₁ payload) :=
  probeVariant_head_match tag payload b₁ _

/-- If no arm matches and there is no wildcard, the chain
    falls through: `none`, for every arm list whose tags
    all differ from the value's tag. -/
theorem probeVariant_no_match (arms : List ProbeArm)
    (tag : Nat) (payload : List CppVal)
    (h : ∀ arm ∈ arms, arm.tag ≠ some tag ∧ arm.tag ≠ none) :
    probeVariant arms (makeVariant tag payload) = none := by
  induction arms with
  | nil => rfl
  | cons arm rest ih =>
    have harm := h arm (by simp)
    have hrest : ∀ a ∈ rest, a.tag ≠ some tag ∧ a.tag ≠ none :=
      fun a ha => h a (List.mem_cons_of_mem arm ha)
    obtain ⟨htag, hwild⟩ := harm
    cases htag' : arm.tag with
    | none => exact absurd htag' hwild
    | some idx =>
      have hne : tag ≠ idx := by
        intro heq
        apply htag
        rw [htag', heq]
      have : probeVariant (arm :: rest)
            (makeVariant tag payload) =
          probeVariant rest (makeVariant tag payload) := by
        cases arm with
        | mk t body =>
          simp only [] at htag'
          subst htag'
          exact probeVariant_head_skip hne payload body rest
      rw [this, ih hrest]

/- ── Structural equality, as emitted ──

   `operator==` on a struct is fieldwise `&&` in
   declaration order; on a tagged union it is
   `xp_tag == o.xp_tag && payload == o.payload`, and
   `std::variant` equality is index-then-value.  Both are
   value equality, never padding or identity. -/

/- The emitted `operator==`, as a function: scalars by
   value, vectors elementwise, structs fieldwise in
   declaration order, tagged unions by tag then payload
   (the `std::variant` index-then-value rule). -/
mutual

def cppValEq : CppVal → CppVal → Bool
  | .intVal a, .intVal b => a == b
  | .boolVal a, .boolVal b => a == b
  | .strVal a, .strVal b => a == b
  | .vecVal a, .vecVal b => cppValEqList a b
  | .structVal a, .structVal b => cppFieldEqList a b
  | .variantVal t p, .variantVal t' p' =>
    t == t' && cppValEqList p p'
  | _, _ => false

def cppValEqList : List CppVal → List CppVal → Bool
  | [], [] => true
  | a :: as, b :: bs => cppValEq a b && cppValEqList as bs
  | _, _ => false

def cppFieldEqList :
    List (String × CppVal) → List (String × CppVal) → Bool
  | [], [] => true
  | (n, a) :: as, (m, b) :: bs =>
    n == m && cppValEq a b && cppFieldEqList as bs
  | _, _ => false

end

mutual

theorem cppValEq_refl : ∀ v : CppVal, cppValEq v v = true
  | .intVal n => by simp [cppValEq]
  | .boolVal b => by simp [cppValEq]
  | .strVal s => by simp [cppValEq]
  | .vecVal vs => by simp [cppValEq, cppValEqList_refl vs]
  | .structVal fs => by simp [cppValEq, cppFieldEqList_refl fs]
  | .variantVal t p => by simp [cppValEq, cppValEqList_refl p]

theorem cppValEqList_refl :
    ∀ vs : List CppVal, cppValEqList vs vs = true
  | [] => rfl
  | v :: vs => by
    simp [cppValEqList, cppValEq_refl v, cppValEqList_refl vs]

theorem cppFieldEqList_refl :
    ∀ fs : List (String × CppVal), cppFieldEqList fs fs = true
  | [] => rfl
  | (n, v) :: fs => by
    simp [cppFieldEqList, cppValEq_refl v,
      cppFieldEqList_refl fs]

end

mutual

theorem cppValEq_sound :
    ∀ {a b : CppVal}, cppValEq a b = true → a = b
  | .intVal x, .intVal y, h => by
    simp [cppValEq] at h
    rw [h]
  | .boolVal x, .boolVal y, h => by
    simp [cppValEq] at h
    rw [h]
  | .strVal x, .strVal y, h => by
    simp [cppValEq] at h
    rw [h]
  | .vecVal xs, .vecVal ys, h => by
    simp only [cppValEq] at h
    rw [cppValEqList_sound h]
  | .structVal xs, .structVal ys, h => by
    simp only [cppValEq] at h
    rw [cppFieldEqList_sound h]
  | .variantVal t p, .variantVal t' p', h => by
    simp only [cppValEq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, cppValEqList_sound h.2]
  | .intVal _, .boolVal _, h => by simp [cppValEq] at h
  | .intVal _, .strVal _, h => by simp [cppValEq] at h
  | .intVal _, .vecVal _, h => by simp [cppValEq] at h
  | .intVal _, .structVal _, h => by simp [cppValEq] at h
  | .intVal _, .variantVal _ _, h => by simp [cppValEq] at h
  | .boolVal _, .intVal _, h => by simp [cppValEq] at h
  | .boolVal _, .strVal _, h => by simp [cppValEq] at h
  | .boolVal _, .vecVal _, h => by simp [cppValEq] at h
  | .boolVal _, .structVal _, h => by simp [cppValEq] at h
  | .boolVal _, .variantVal _ _, h => by simp [cppValEq] at h
  | .strVal _, .intVal _, h => by simp [cppValEq] at h
  | .strVal _, .boolVal _, h => by simp [cppValEq] at h
  | .strVal _, .vecVal _, h => by simp [cppValEq] at h
  | .strVal _, .structVal _, h => by simp [cppValEq] at h
  | .strVal _, .variantVal _ _, h => by simp [cppValEq] at h
  | .vecVal _, .intVal _, h => by simp [cppValEq] at h
  | .vecVal _, .boolVal _, h => by simp [cppValEq] at h
  | .vecVal _, .strVal _, h => by simp [cppValEq] at h
  | .vecVal _, .structVal _, h => by simp [cppValEq] at h
  | .vecVal _, .variantVal _ _, h => by simp [cppValEq] at h
  | .structVal _, .intVal _, h => by simp [cppValEq] at h
  | .structVal _, .boolVal _, h => by simp [cppValEq] at h
  | .structVal _, .strVal _, h => by simp [cppValEq] at h
  | .structVal _, .vecVal _, h => by simp [cppValEq] at h
  | .structVal _, .variantVal _ _, h => by simp [cppValEq] at h
  | .variantVal _ _, .intVal _, h => by simp [cppValEq] at h
  | .variantVal _ _, .boolVal _, h => by simp [cppValEq] at h
  | .variantVal _ _, .strVal _, h => by simp [cppValEq] at h
  | .variantVal _ _, .vecVal _, h => by simp [cppValEq] at h
  | .variantVal _ _, .structVal _, h => by simp [cppValEq] at h

theorem cppValEqList_sound :
    ∀ {xs ys : List CppVal}, cppValEqList xs ys = true →
      xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [cppValEqList, Bool.and_eq_true] at h
    rw [cppValEq_sound h.1, cppValEqList_sound h.2]
  | [], _ :: _, h => by simp [cppValEqList] at h
  | _ :: _, [], h => by simp [cppValEqList] at h

theorem cppFieldEqList_sound :
    ∀ {xs ys : List (String × CppVal)},
      cppFieldEqList xs ys = true → xs = ys
  | [], [], _ => rfl
  | (n, x) :: xs, (m, y) :: ys, h => by
    simp only [cppFieldEqList, Bool.and_eq_true,
      beq_iff_eq] at h
    rw [h.1.1, cppValEq_sound h.1.2,
      cppFieldEqList_sound h.2]
  | [], _ :: _, h => by simp [cppFieldEqList] at h
  | _ :: _, [], h => by simp [cppFieldEqList] at h

end

def structEq (a b : List (String × CppVal)) : Bool :=
  cppFieldEqList a b

def variantEq (a b : CppVal) : Bool :=
  cppValEq a b

theorem variantEq_makeVariant_self (tag : Nat)
    (payload : List CppVal) :
    variantEq (makeVariant tag payload)
      (makeVariant tag payload) = true :=
  cppValEq_refl _

/-- Different tags are never equal, whatever the payloads:
    the discriminant decides first. -/
theorem variantEq_tag_ne {t₁ t₂ : Nat} (h : t₁ ≠ t₂)
    (p₁ p₂ : List CppVal) :
    variantEq (makeVariant t₁ p₁) (makeVariant t₂ p₂) =
      false := by
  simp [variantEq, makeVariant, cppValEq, h]

theorem structEq_self (vs : List (String × CppVal)) :
    structEq vs vs = true :=
  cppFieldEqList_refl vs

/-- Struct equality is exactly field-list equality: one
    differing field value makes the structs unequal. -/
theorem structEq_setField_ne {vs : List (String × CppVal)}
    {name : String} {v w : CppVal}
    (hget : getField vs name = some v) (hne : v ≠ w) :
    structEq (assignField vs name w) vs = false := by
  cases heq : structEq (assignField vs name w) vs with
  | false => rfl
  | true =>
    exfalso
    have hlist : assignField vs name w = vs :=
      cppFieldEqList_sound heq
    have := congrArg (fun fs => getField fs name) hlist
    rw [getField_setField_self, hget] at this
    exact hne (Option.some.inj this.symm)

/- ── Vec lowering: _xp_vec value semantics ──

   The element list is the value; `push` appends
   (`push_back`), `len` is the length (`size()`), and
   `get`/`set`/`pop` are the bounds-checked forms whose
   failure is the contract panic, modelled as `none`.
   The index is an `Int` because the emitted check casts
   to `long long` first, so a negative index panics
   instead of wrapping to a huge `size_t`. -/

def vecPush (vs : List CppVal) (v : CppVal) : List CppVal :=
  vs ++ [v]

def vecLen (vs : List CppVal) : Int :=
  vs.length

def vecGet (vs : List CppVal) (i : Int) : Option CppVal :=
  if 0 ≤ i ∧ i < vs.length then vs[i.toNat]? else none

def vecSet (vs : List CppVal) (i : Int) (v : CppVal) :
    Option (List CppVal) :=
  if 0 ≤ i ∧ i < vs.length then some (vs.set i.toNat v)
  else none

def vecPop (vs : List CppVal) :
    Option (List CppVal × CppVal) :=
  match vs.reverse with
  | [] => none
  | v :: rest => some (rest.reverse, v)

theorem vecLen_push (vs : List CppVal) (v : CppVal) :
    vecLen (vecPush vs v) = vecLen vs + 1 := by
  simp [vecLen, vecPush]

/-- Reading the just-pushed element: `get` at the old
    length after `push` is the pushed value. -/
theorem vecGet_push_last (vs : List CppVal) (v : CppVal) :
    vecGet (vecPush vs v) vs.length = some v := by
  unfold vecGet vecPush
  rw [ite_eq_left]
  · simp
  · constructor
    · exact Int.natCast_nonneg _
    · simp only [List.length_append, List.length_singleton]
      omega

/-- Push does not disturb earlier elements. -/
theorem vecGet_push_old {vs : List CppVal} {i : Int}
    (hi : 0 ≤ i) (hlt : i < vs.length) (v : CppVal) :
    vecGet (vecPush vs v) i = vecGet vs i := by
  unfold vecGet vecPush
  rw [ite_eq_left ⟨hi, by
        have : (vs ++ [v]).length = vs.length + 1 := by simp
        omega⟩, if_pos ⟨hi, hlt⟩]
  have hlt' : i.toNat < vs.length := by omega
  simp [List.getElem?_append_left hlt']

/-- Out of range is exactly the panic: `get` fails iff
    the index is negative or at/past the length — never a
    silent default, never an unchecked read. -/
theorem vecGet_eq_none_iff (vs : List CppVal) (i : Int) :
    vecGet vs i = none ↔ i < 0 ∨ vs.length ≤ i := by
  unfold vecGet
  by_cases h : 0 ≤ i ∧ i < vs.length
  · rw [ite_eq_left h]
    constructor
    · intro hnone
      have hlt : i.toNat < vs.length := by omega
      rw [List.getElem?_eq_none_iff] at hnone
      omega
    · rintro (hneg | hge)
      · omega
      · omega
  · rw [ite_eq_right h]
    constructor
    · intro _
      omega
    · intro _
      rfl

/-- Read-over-write, same index (McCarthy's array axiom,
    in the emitter's bounds-checked form). -/
theorem vecGet_set_self {vs : List CppVal} {i : Int}
    (hi : 0 ≤ i) (hlt : i < vs.length) (v : CppVal) :
    (vecSet vs i v).map (fun ws => vecGet ws i) =
      some (some v) := by
  unfold vecSet vecGet
  rw [ite_eq_left ⟨hi, hlt⟩]
  simp only [Option.map_some]
  rw [ite_eq_left]
  · have hlt' : i.toNat < vs.length := by omega
    simp [hlt']
  · constructor
    · exact hi
    · simp [hlt]

/-- Read-over-write, other index: `set` touches exactly
    one element. -/
theorem vecGet_set_other {vs : List CppVal} {i j : Int}
    (hi : 0 ≤ i) (hlt : i < vs.length)
    (hj : 0 ≤ j) (hjlt : j < vs.length) (hne : j ≠ i)
    (v : CppVal) :
    (vecSet vs i v).map (fun ws => vecGet ws j) =
      some (vecGet vs j) := by
  unfold vecSet vecGet
  rw [ite_eq_left ⟨hi, hlt⟩, if_pos ⟨hj, hjlt⟩]
  simp only [Option.map_some]
  rw [ite_eq_left]
  · have hne' : j.toNat ≠ i.toNat := by
      intro heq
      apply hne
      have h1 : (j.toNat : Int) = j := Int.toNat_of_nonneg hj
      have h2 : (i.toNat : Int) = i := Int.toNat_of_nonneg hi
      omega
    simp [Ne.symm hne']
  · constructor
    · exact hj
    · simp [hjlt]

theorem vecSet_length {vs : List CppVal} {i : Int}
    {v : CppVal} {ws : List CppVal}
    (h : vecSet vs i v = some ws) :
    ws.length = vs.length := by
  unfold vecSet at h
  by_cases hc : 0 ≤ i ∧ i < vs.length
  · rw [ite_eq_left hc] at h
    have : ws = vs.set i.toNat v := (Option.some.inj h).symm
    rw [this]
    simp
  · rw [ite_eq_right hc] at h
    cases h

/-- `set` out of range is the panic, exactly. -/
theorem vecSet_eq_none_iff (vs : List CppVal) (i : Int)
    (v : CppVal) :
    vecSet vs i v = none ↔ i < 0 ∨ vs.length ≤ i := by
  unfold vecSet
  by_cases h : 0 ≤ i ∧ i < vs.length
  · rw [ite_eq_left h]
    constructor
    · intro hnone
      cases hnone
    · rintro (hneg | hge) <;> omega
  · rw [ite_eq_right h]
    constructor
    · intro _
      omega
    · intro _
      rfl

/-- Pop after push returns the pushed value and the
    original vector. -/
theorem vecPop_push (vs : List CppVal) (v : CppVal) :
    vecPop (vecPush vs v) = some (vs, v) := by
  simp [vecPop, vecPush, List.reverse_append]

theorem vecPop_empty : vecPop [] = none := rfl

/-- Push preserves element well-formedness. -/
theorem vecPush_wf {t : CppTy} {vs : List CppVal}
    (h : ∀ v ∈ vs, CppValWF t v) {v : CppVal}
    (hv : CppValWF t v) :
    ∀ w ∈ vecPush vs v, CppValWF t w := by
  intro w hw
  simp [vecPush] at hw
  cases hw with
  | inl hmem => exact h w hmem
  | inr heq => rw [heq]; exact hv

/-- A successful `get` returns a well-formed element. -/
theorem vecGet_wf {t : CppTy} {vs : List CppVal}
    (h : ∀ v ∈ vs, CppValWF t v) {i : Int} {v : CppVal}
    (hget : vecGet vs i = some v) : CppValWF t v := by
  unfold vecGet at hget
  by_cases hc : 0 ≤ i ∧ i < vs.length
  · rw [ite_eq_left hc] at hget
    exact h v (List.mem_of_getElem? hget)
  · rw [ite_eq_right hc] at hget
    cases hget

/-- Nested vectors: a `Vec<Vec<T>>` value is well-formed
    exactly when every inner vector's elements are — the
    emitted `_xp_vec<_xp_vec<…>>` needs no extra
    invariant. -/
theorem vecVec_wf_iff {t : CppTy}
    {rows : List (List CppVal)} :
    CppValWF (.xpVec (.xpVec t))
        (.vecVal (rows.map CppVal.vecVal)) ↔
      ∀ row ∈ rows, ∀ v ∈ row, CppValWF t v := by
  constructor
  · intro h row hrow v hv
    cases h with
    | vecWF hall =>
      have hmem : CppVal.vecVal row ∈
          rows.map CppVal.vecVal :=
        List.mem_map_of_mem hrow
      cases hall _ hmem with
      | vecWF hrow' => exact hrow' v hv
  · intro h
    apply CppValWF.vecWF
    intro w hw
    simp at hw
    obtain ⟨row, hrow, rfl⟩ := hw
    exact CppValWF.vecWF (h row hrow)

/- ── The linkage table ──

   One row per modelled lowering decision: key → the exact
   emitted-C++ fragment that decision produces.
   `tests/formal/check_emitter_linkage.py` emits C++ for a
   corpus program exercising every row, requires each
   fragment present verbatim, builds and runs the program
   against its pinned output, and self-tests that a flipped
   fragment is caught.  The corpus shapes: forge `Point`
   (two int fields), forge `Bag` (a `Vec<int>` field),
   forge `Outer` (a nested forge field), enum `Shape`
   (`Circle(int)`, `Rect(int, int)`, `Quit`), enum `Nest`
   (a `Vec<int>` payload), `Vec<int>` and `Vec<Vec<int>>`
   operations. -/

def emitterLinkageTable : List (String × String) := [
  ("forge:struct", "struct Point {"),
  ("forge:field", "    long long x;"),
  ("forge:eq", "bool operator==(const Point& o) const { return x == o.x && y == o.y; }"),
  ("forge:spawn-assign", "_xp_s_.x="),
  ("forge:vec-field", "_xp_vec<long long> items;"),
  ("forge:nested-field", "    Point inner;"),
  ("enum:tag", "enum class XpTag {Circle, Rect, Quit};"),
  ("enum:payload", "std::variant<long long, std::tuple<long long, long long>, std::monostate> payload;"),
  ("enum:make-tag", "r.xp_tag = XpTag::Rect;"),
  ("enum:make-payload", "r.payload = Shape::payload_t(std::in_place_index<1>, std::make_tuple(a0, a1));"),
  ("enum:make-unit", "r.payload = Shape::payload_t(std::in_place_index<2>);"),
  ("enum:idx", "static constexpr size_t idx_Rect = 1;"),
  ("enum:eq", "bool operator==(const Shape& o) const { return xp_tag == o.xp_tag && payload == o.payload; }"),
  ("enum:vec-payload", "std::variant<_xp_vec<long long>, std::monostate> payload;"),
  ("probe:guard", ".xp_tag == Shape::XpTag::Rect"),
  ("probe:get-tuple", "std::get<0>(std::get<1>(_probe_"),
  ("probe:get-single", "std::get<0>(_probe_"),
  ("vec:type", "_xp_vec<long long>"),
  ("vec:nested-type", "_xp_vec<_xp_vec<long long>>"),
  ("vec:push", ".push_back("),
  ("vec:get-panic", "panic(\"Vec.get: index out of range\")"),
  ("vec:set-panic", "panic(\"Vec.set: index out of range\")"),
  ("vec:pop-panic", "panic(\"Vec.pop: empty Vec\")"),
  ("vec:len", ".size())")
]

theorem emitterLinkageTable_length :
    emitterLinkageTable.length = 24 := by decide

theorem emitterLinkageTable_keys_nodup :
    (emitterLinkageTable.map Prod.fst).Nodup := by decide

/-- Every family of the lowering — forge, enum, probe,
    Vec — is represented in the table. -/
theorem emitterLinkageTable_families :
    ∀ key ∈ ["forge:struct", "enum:tag", "probe:guard",
        "vec:push"],
      ∃ row ∈ emitterLinkageTable, row.1 = key := by decide

end EmitterLink

end XPhageCore
