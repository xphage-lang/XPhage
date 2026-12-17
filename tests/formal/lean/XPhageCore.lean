/-
XPhage formal core — mechanized subset (Lean 4, no Mathlib).

This file machine-checks progress, preservation and capsule
region safety for a small fragment of the formal core in
docs/formal-core.md: int/bool/unit scalars, Vec<int>, str
and a two-field rec forge, aggregates tagged with the
capsule depth that allocated them, let/sequence/if,
push/len/concat, field reads, probe on int (first-match
arms plus wildcard), while with fuel, and capsule blocks.
While is progress-or-fuel-exhausted: soundness is a
disjunction with `FuelOut`, never a termination claim.  The
typing judgment carries a region bound — the deepest capsule
region the result may live in — which is the mechanized form
of the compiler's inferred region signatures: a fresh
aggregate has bound = current depth, a forwarded binding
keeps its region, scalars have bound 0, and a capsule block
may only return a value whose bound is no deeper than the
capsule's outside.  That last rule is XP3009.

Scope, honestly: this is a mechanized proof for this
fragment only.  It is not a proof of the whole language, of
the compiler, or of Rust-level safety (RustBelt, POPL 2018,
remains the standard not met).  No `sorry` is used; check
with `lean XPhageCore.lean`.
-/

namespace XPhageCore

inductive Ty where
  | int | bool | vec | str | forge | unit
  deriving DecidableEq, Repr

inductive Val where
  | int (n : Int)
  | bool (b : Bool)
  | vec (region : Nat) (xs : List Int)
  | str (region : Nat) (s : String)
  | forge (region : Nat) (a : Int) (b : Bool)
  | unit
  deriving Repr

def Val.ty : Val → Ty
  | .int _ => .int
  | .bool _ => .bool
  | .vec _ _ => .vec
  | .str _ _ => .str
  | .forge _ _ _ => .forge
  | .unit => .unit

/-- Capsule depth that allocated the value; scalars live in
    region 0 and cross every capsule boundary by copy. -/
def Val.region : Val → Nat
  | .vec r _ => r
  | .str r _ => r
  | .forge r _ _ => r
  | _ => 0

inductive Expr where
  | litInt (n : Int)
  | litBool (b : Bool)
  | unit
  | vecLit (xs : List Int)
  | strLit (s : String)
  | concat (a b : Expr)
  | recLit (a b : Expr)
  | fieldA (a : Expr)
  | fieldB (a : Expr)
  | var (x : String)
  | add (a b : Expr)
  | len (a : Expr)
  | push (a b : Expr)
  | ifE (c t e : Expr)
  | letIn (x : String) (a b : Expr)
  | seq (a b : Expr)
  | capsule (a : Expr)
  | probe (s : Expr) (l1 : Int) (e1 : Expr) (l2 : Int)
      (e2 w : Expr)
  | whileFuel (fuel : Nat) (c b : Expr)
  deriving Repr

abbrev Env := List (String × Val)
/-- name, type, region bound of the bound value -/
abbrev Ctx := List (String × Ty × Nat)

def lookupVal : Env → String → Option Val
  | [], _ => none
  | (y, v) :: rest, x => if y = x then some v else lookupVal rest x

def lookupCtx : Ctx → String → Option (Ty × Nat)
  | [], _ => none
  | (y, t, r) :: rest, x => if y = x then some (t, r) else lookupCtx rest x

/-- Big-step evaluation at capsule depth `d`.  `vecLit`
    allocates in the current region; `capsule` evaluates its
    body one region deeper.  Failure (`none`) is getting
    stuck: unbound variable or a type mismatch. -/
def eval : Nat → Env → Expr → Option Val
  | _, _, .litInt n => some (.int n)
  | _, _, .litBool b => some (.bool b)
  | _, _, .unit => some .unit
  | d, _, .vecLit xs => some (.vec d xs)
  | d, _, .strLit s => some (.str d s)
  | d, env, .concat a b =>
      match eval d env a, eval d env b with
      | some (.str r x), some (.str q y) =>
          some (.str (max r q) (x ++ y))
      | _, _ => none
  | d, env, .recLit a b =>
      match eval d env a, eval d env b with
      | some (.int n), some (.bool b) => some (.forge d n b)
      | _, _ => none
  | d, env, .fieldA a =>
      match eval d env a with
      | some (.forge _ n _) => some (.int n)
      | _ => none
  | d, env, .fieldB a =>
      match eval d env a with
      | some (.forge _ _ b) => some (.bool b)
      | _ => none
  | _, env, .var x => lookupVal env x
  | d, env, .add a b =>
      match eval d env a, eval d env b with
      | some (.int m), some (.int n) => some (.int (m + n))
      | _, _ => none
  | d, env, .len a =>
      match eval d env a with
      | some (.vec _ xs) => some (.int xs.length)
      | some (.str _ s) => some (.int s.length)
      | _ => none
  | d, env, .push a b =>
      match eval d env a, eval d env b with
      | some (.vec r xs), some (.int n) => some (.vec r (xs ++ [n]))
      | _, _ => none
  | d, env, .ifE c t e =>
      match eval d env c with
      | some (.bool true) => eval d env t
      | some (.bool false) => eval d env e
      | _ => none
  | d, env, .letIn x a b =>
      match eval d env a with
      | some v => eval d ((x, v) :: env) b
      | none => none
  | d, env, .seq a b =>
      match eval d env a with
      | some _ => eval d env b
      | none => none
  | d, env, .capsule a => eval (d + 1) env a
  | d, env, .probe s l1 e1 l2 e2 w =>
      match eval d env s with
      | some (.int n) =>
          if n = l1 then eval d env e1
          else if n = l2 then eval d env e2
          else eval d env w
      | _ => none
  | d, env, .whileFuel 0 c _ =>
      match eval d env c with
      | some (.bool false) => some .unit
      | _ => none
  | d, env, .whileFuel (f + 1) c b =>
      match eval d env c with
      | some (.bool false) => some .unit
      | some (.bool true) =>
          match eval d env b with
          | some _ => eval d env (.whileFuel f c b)
          | none => none
      | _ => none
termination_by _ _ e => sizeOf e
decreasing_by all_goals (simp_wf; try omega)

/-- No `whileFuel` anywhere inside: progress is then
    unconditional (see `soundness_whileFree`). -/
def whileFree : Expr → Bool
  | .litInt _ => true
  | .litBool _ => true
  | .unit => true
  | .vecLit _ => true
  | .strLit _ => true
  | .concat a b => whileFree a && whileFree b
  | .recLit a b => whileFree a && whileFree b
  | .fieldA a => whileFree a
  | .fieldB a => whileFree a
  | .var _ => true
  | .add a b => whileFree a && whileFree b
  | .len a => whileFree a
  | .push a b => whileFree a && whileFree b
  | .ifE c t e => whileFree c && whileFree t && whileFree e
  | .letIn _ a b => whileFree a && whileFree b
  | .seq a b => whileFree a && whileFree b
  | .capsule a => whileFree a
  | .probe s _ e1 _ e2 w =>
      whileFree s && whileFree e1 && whileFree e2 && whileFree w
  | .whileFuel _ _ _ => false

/-- Evaluation ran out of while fuel on the path actually
    taken.  This is the only way a well-typed program in the
    fragment fails to produce a value; it is not getting
    stuck, and no termination claim is made. -/
inductive FuelOut : Nat → Env → Expr → Prop where
  | concatL {d : Nat} {env : Env} {a b : Expr} : FuelOut d env a →
      FuelOut d env (.concat a b)
  | concatR {a b : Expr} {v : Val} :
      eval d env a = some v → FuelOut d env b →
      FuelOut d env (.concat a b)
  | recLitL {d : Nat} {env : Env} {a b : Expr} : FuelOut d env a →
      FuelOut d env (.recLit a b)
  | recLitR {a b : Expr} {v : Val} :
      eval d env a = some v → FuelOut d env b →
      FuelOut d env (.recLit a b)
  | fieldA {d : Nat} {env : Env} {a : Expr} : FuelOut d env a →
      FuelOut d env (.fieldA a)
  | fieldB {d : Nat} {env : Env} {a : Expr} : FuelOut d env a →
      FuelOut d env (.fieldB a)
  | addL {d : Nat} {env : Env} {a b : Expr} : FuelOut d env a → FuelOut d env (.add a b)
  | addR {a b : Expr} {v : Val} :
      eval d env a = some v → FuelOut d env b →
      FuelOut d env (.add a b)
  | len {d : Nat} {env : Env} {a : Expr} : FuelOut d env a → FuelOut d env (.len a)
  | pushL {d : Nat} {env : Env} {a b : Expr} : FuelOut d env a →
      FuelOut d env (.push a b)
  | pushR {a b : Expr} {v : Val} :
      eval d env a = some v → FuelOut d env b →
      FuelOut d env (.push a b)
  | ifC {d : Nat} {env : Env} {c t e : Expr} : FuelOut d env c →
      FuelOut d env (.ifE c t e)
  | ifT {d : Nat} {env : Env} {c t e : Expr} :
      eval d env c = some (.bool true) → FuelOut d env t →
      FuelOut d env (.ifE c t e)
  | ifE {d : Nat} {env : Env} {c t e : Expr} :
      eval d env c = some (.bool false) → FuelOut d env e →
      FuelOut d env (.ifE c t e)
  | letA {x : String} {a b : Expr} : FuelOut d env a →
      FuelOut d env (.letIn x a b)
  | letB {x : String} {a b : Expr} {v : Val} :
      eval d env a = some v → FuelOut d ((x, v) :: env) b →
      FuelOut d env (.letIn x a b)
  | seqL {d : Nat} {env : Env} {a b : Expr} : FuelOut d env a → FuelOut d env (.seq a b)
  | seqR {a b : Expr} {v : Val} :
      eval d env a = some v → FuelOut d env b →
      FuelOut d env (.seq a b)
  | capsule {d : Nat} {env : Env} {a : Expr} : FuelOut (d + 1) env a →
      FuelOut d env (.capsule a)
  | probeS {s e1 e2 w : Expr} {l1 l2 : Int} :
      FuelOut d env s → FuelOut d env (.probe s l1 e1 l2 e2 w)
  | probe1 {s e1 e2 w : Expr} {l1 l2 : Int} :
      eval d env s = some (.int l1) → FuelOut d env e1 →
      FuelOut d env (.probe s l1 e1 l2 e2 w)
  | probe2 {s e1 e2 w : Expr} {l1 l2 : Int} :
      eval d env s = some (.int l2) → l2 ≠ l1 →
      FuelOut d env e2 → FuelOut d env (.probe s l1 e1 l2 e2 w)
  | probeW {s e1 e2 w : Expr} {l1 l2 n : Int} :
      eval d env s = some (.int n) → n ≠ l1 → n ≠ l2 →
      FuelOut d env w → FuelOut d env (.probe s l1 e1 l2 e2 w)
  | whileCond {f : Nat} {c b : Expr} : FuelOut d env c →
      FuelOut d env (.whileFuel f c b)
  | whileZero {d : Nat} {env : Env} {c b : Expr} :
      eval d env c = some (.bool true) →
      FuelOut d env (.whileFuel 0 c b)
  | whileBody {f : Nat} {c b : Expr} :
      eval d env c = some (.bool true) → FuelOut d env b →
      FuelOut d env (.whileFuel (f + 1) c b)
  | whileSucc {f : Nat} {c b : Expr} {v : Val} :
      eval d env c = some (.bool true) →
      eval d env b = some v →
      FuelOut d env (.whileFuel f c b) →
      FuelOut d env (.whileFuel (f + 1) c b)

/-- Soundness result: a value of the right type within the
    region bound, or fuel exhaustion on the taken path. -/
abbrev SoundRes (d : Nat) (env : Env) (e : Expr) (ty : Ty)
    (bound : Nat) : Prop :=
  (∃ v, eval d env e = some v ∧ v.ty = ty ∧ v.region ≤ bound) ∨
    FuelOut d env e

theorem fuelOut_contains_while {d : Nat} {env : Env} {e : Expr}
    (h : FuelOut d env e) : whileFree e = false := by
  induction h <;> simp [whileFree, *]

/-- `Typed d ctx e ty bound`: at capsule depth `d`, `e` has
    type `ty` and its value lives in a region no deeper than
    `bound`.  This is the region signature of the fragment. -/
inductive Typed : Nat → Ctx → Expr → Ty → Nat → Prop where
  | litInt (d : Nat) (ctx : Ctx) (n : Int) :
      Typed d ctx (.litInt n) .int 0
  | litBool (d : Nat) (ctx : Ctx) (b : Bool) :
      Typed d ctx (.litBool b) .bool 0
  | unit (d : Nat) (ctx : Ctx) :
      Typed d ctx .unit .unit 0
  | vecLit (d : Nat) (ctx : Ctx) (xs : List Int) :
      Typed d ctx (.vecLit xs) .vec d
  | strLit (d : Nat) (ctx : Ctx) (s : String) :
      Typed d ctx (.strLit s) .str d
  | concat {d : Nat} {ctx : Ctx} {a b : Expr} {ba bb : Nat} :
      Typed d ctx a .str ba → Typed d ctx b .str bb →
      Typed d ctx (.concat a b) .str (max ba bb)
  | recLit {d : Nat} {ctx : Ctx} {a b : Expr} {ba bb : Nat} :
      Typed d ctx a .int ba → Typed d ctx b .bool bb →
      Typed d ctx (.recLit a b) .forge d
  | fieldA {d : Nat} {ctx : Ctx} {a : Expr} {ba : Nat} :
      Typed d ctx a .forge ba →
      Typed d ctx (.fieldA a) .int 0
  | fieldB {d : Nat} {ctx : Ctx} {a : Expr} {ba : Nat} :
      Typed d ctx a .forge ba →
      Typed d ctx (.fieldB a) .bool 0
  | var {d : Nat} {ctx : Ctx} {x : String} {ty : Ty} {r : Nat} :
      lookupCtx ctx x = some (ty, r) →
      Typed d ctx (.var x) ty r
  | add {d : Nat} {ctx : Ctx} {a b : Expr} {ba bb : Nat} :
      Typed d ctx a .int ba → Typed d ctx b .int bb →
      Typed d ctx (.add a b) .int 0
  | len {d : Nat} {ctx : Ctx} {a : Expr} {ba : Nat} :
      Typed d ctx a .vec ba →
      Typed d ctx (.len a) .int 0
  | lenStr {d : Nat} {ctx : Ctx} {a : Expr} {ba : Nat} :
      Typed d ctx a .str ba →
      Typed d ctx (.len a) .int 0
  | push {d : Nat} {ctx : Ctx} {a b : Expr} {ba bb : Nat} :
      Typed d ctx a .vec ba → Typed d ctx b .int bb →
      Typed d ctx (.push a b) .vec ba
  | ifE {d : Nat} {ctx : Ctx} {c t e : Expr} {ty : Ty}
        {bc bt be : Nat} :
      Typed d ctx c .bool bc →
      Typed d ctx t ty bt → Typed d ctx e ty be →
      Typed d ctx (.ifE c t e) ty (max bt be)
  | letIn {d : Nat} {ctx : Ctx} {x : String} {a b : Expr}
          {ta tb : Ty} {ba bb : Nat} :
      Typed d ctx a ta ba →
      Typed d ((x, ta, ba) :: ctx) b tb bb →
      Typed d ctx (.letIn x a b) tb bb
  | seq {d : Nat} {ctx : Ctx} {a b : Expr} {ta tb : Ty}
        {ba bb : Nat} :
      Typed d ctx a ta ba → Typed d ctx b tb bb →
      Typed d ctx (.seq a b) tb bb
  | capsule {d : Nat} {ctx : Ctx} {a : Expr} {ty : Ty} {ba : Nat} :
      Typed (d + 1) ctx a ty ba → ba ≤ d →
      Typed d ctx (.capsule a) ty ba
  | probe (d : Nat) (ctx : Ctx) (s : Expr) (l1 : Int)
        (e1 : Expr) (l2 : Int) (e2 w : Expr)
        {ty : Ty} {bs b1 b2 bw : Nat} :
      Typed d ctx s .int bs → Typed d ctx e1 ty b1 →
      Typed d ctx e2 ty b2 → Typed d ctx w ty bw →
      Typed d ctx (.probe s l1 e1 l2 e2 w) ty
        (max (max b1 b2) bw)
  | whileFuel (d : Nat) (ctx : Ctx) (fuel : Nat) (c b : Expr)
        {bc bb : Nat} :
      Typed d ctx c .bool bc → Typed d ctx b .unit bb →
      Typed d ctx (.whileFuel fuel c b) .unit 0

/-- Environment agrees with the context: every binding is
    present, correctly typed, and within its region bound. -/
def EnvWF (ctx : Ctx) (env : Env) : Prop :=
  ∀ x ty r, lookupCtx ctx x = some (ty, r) →
    ∃ v, lookupVal env x = some v ∧ v.ty = ty ∧ v.region ≤ r

theorem envWF_cons {ctx : Ctx} {env : Env} {x : String}
    {ty : Ty} {r : Nat} {v : Val}
    (h : EnvWF ctx env) (hty : v.ty = ty) (hr : v.region ≤ r) :
    EnvWF ((x, ty, r) :: ctx) ((x, v) :: env) := by
  intro y ty' r' hy
  simp only [lookupCtx] at hy
  by_cases hxy : x = y
  · subst hxy
    simp only [ite_true] at hy
    injection hy with h1
    injection h1 with h2 h3
    subst h2; subst h3
    exact ⟨v, by simp [lookupVal], hty, hr⟩
  · have hne : ¬ (x = y) := hxy
    simp only [hne, ite_false] at hy
    obtain ⟨w, hw, hwt, hwr⟩ := h y ty' r' hy
    exact ⟨w, by simp [lookupVal, hne, hw], hwt, hwr⟩

/-- Unary construct: propagate fuel exhaustion, else build
    the result from the sub-value. -/
theorem unary_sound {d : Nat} {env : Env} {a e : Expr}
    {ta ty : Ty} {ba bound : Nat}
    (h : SoundRes d env a ta ba)
    (mk : ∀ v, eval d env a = some v → v.ty = ta →
      v.region ≤ ba → SoundRes d env e ty bound)
    (prop : FuelOut d env a → FuelOut d env e) :
    SoundRes d env e ty bound := by
  cases h with
  | inl h =>
      obtain ⟨v, hv, ht, hr⟩ := h
      exact mk v hv ht hr
  | inr h => exact Or.inr (prop h)

/-- Binary construct, left-to-right like `eval`. -/
theorem binary_sound {d : Nat} {env : Env} {a b e : Expr}
    {ta tb ty : Ty} {ba bb bound : Nat}
    (ha : SoundRes d env a ta ba) (hb : SoundRes d env b tb bb)
    (mk : ∀ va, eval d env a = some va → va.ty = ta →
      va.region ≤ ba → ∀ vb, eval d env b = some vb →
      vb.ty = tb → vb.region ≤ bb → SoundRes d env e ty bound)
    (propL : FuelOut d env a → FuelOut d env e)
    (propR : ∀ va, eval d env a = some va → FuelOut d env b →
      FuelOut d env e) :
    SoundRes d env e ty bound := by
  cases ha with
  | inr h => exact Or.inr (propL h)
  | inl ha =>
      obtain ⟨va, hva, hta, hra⟩ := ha
      cases hb with
      | inr h => exact Or.inr (propR va hva h)
      | inl hb =>
          obtain ⟨vb, hvb, htb, hrb⟩ := hb
          exact mk va hva hta hra vb hvb htb hrb

/-- Soundness: progress-or-fuel-exhausted, preservation
    (result type), and region safety (result region within
    the inferred bound), by induction on the typing
    derivation — Wright–Felleisen syntactic soundness for
    this fragment.  Probe branch joins take the max region
    bound of the arms; while may exhaust its fuel, which is
    reported as `FuelOut`, never as termination. -/
theorem soundness {d : Nat} {ctx : Ctx} {env : Env}
    {e : Expr} {ty : Ty} {bound : Nat}
    (ht : Typed d ctx e ty bound) (hwf : EnvWF ctx env) :
    SoundRes d env e ty bound := by
  revert hwf
  induction ht generalizing env with
  | litInt d ctx n =>
      intro _; exact Or.inl ⟨.int n, by simp [eval], rfl, Nat.zero_le _⟩
  | litBool d ctx b =>
      intro _; exact Or.inl ⟨.bool b, by simp [eval], rfl, Nat.zero_le _⟩
  | unit d ctx =>
      intro _; exact Or.inl ⟨.unit, by simp [eval], rfl, Nat.zero_le _⟩
  | vecLit d ctx xs =>
      intro _
      exact Or.inl ⟨.vec d xs, by simp [eval], rfl, Nat.le_refl _⟩
  | strLit d ctx s =>
      intro _
      exact Or.inl ⟨.str d s, by simp [eval], rfl, Nat.le_refl _⟩
  | concat _ _ iha ihb =>
      intro hwf
      refine binary_sound (iha hwf) (ihb hwf) ?_
        FuelOut.concatL (fun _ hva h => FuelOut.concatR hva h)
      intro va hva hta hra vb hvb htb hrb
      cases va with
      | str r x =>
          cases vb with
          | str q y =>
              refine Or.inl ⟨.str (max r q) (x ++ y),
                by simp [eval, hva, hvb], rfl, ?_⟩
              show max r q ≤ max _ _
              exact Nat.max_le.mpr
                ⟨Nat.le_trans (by simpa [Val.region] using hra)
                   (Nat.le_max_left _ _),
                 Nat.le_trans (by simpa [Val.region] using hrb)
                   (Nat.le_max_right _ _)⟩
          | int n => simp [Val.ty] at htb
          | bool b => simp [Val.ty] at htb
          | vec r' xs => simp [Val.ty] at htb
          | forge r' a b => simp [Val.ty] at htb
          | unit => simp [Val.ty] at htb
      | int n => simp [Val.ty] at hta
      | bool b => simp [Val.ty] at hta
      | vec r xs => simp [Val.ty] at hta
      | forge r a b => simp [Val.ty] at hta
      | unit => simp [Val.ty] at hta
  | recLit _ _ iha ihb =>
      intro hwf
      refine binary_sound (iha hwf) (ihb hwf) ?_
        FuelOut.recLitL (fun _ hva h => FuelOut.recLitR hva h)
      intro va hva hta _ vb hvb htb _
      cases va with
      | int n =>
          cases vb with
          | bool b =>
              exact Or.inl ⟨.forge _ n b,
                by simp [eval, hva, hvb], rfl, Nat.le_refl _⟩
          | int m => simp [Val.ty] at htb
          | vec r xs => simp [Val.ty] at htb
          | str r s => simp [Val.ty] at htb
          | forge r a b' => simp [Val.ty] at htb
          | unit => simp [Val.ty] at htb
      | bool b => simp [Val.ty] at hta
      | vec r xs => simp [Val.ty] at hta
      | str r s => simp [Val.ty] at hta
      | forge r a b => simp [Val.ty] at hta
      | unit => simp [Val.ty] at hta
  | fieldA _ iha =>
      intro hwf
      refine unary_sound (iha hwf) ?_ FuelOut.fieldA
      intro va hva hta _
      cases va with
      | forge r n b =>
          exact Or.inl ⟨.int n, by simp [eval, hva], rfl,
                        Nat.zero_le _⟩
      | int n => simp [Val.ty] at hta
      | bool b => simp [Val.ty] at hta
      | vec r xs => simp [Val.ty] at hta
      | str r s => simp [Val.ty] at hta
      | unit => simp [Val.ty] at hta
  | fieldB _ iha =>
      intro hwf
      refine unary_sound (iha hwf) ?_ FuelOut.fieldB
      intro va hva hta _
      cases va with
      | forge r n b =>
          exact Or.inl ⟨.bool b, by simp [eval, hva], rfl,
                        Nat.zero_le _⟩
      | int n => simp [Val.ty] at hta
      | bool b => simp [Val.ty] at hta
      | vec r xs => simp [Val.ty] at hta
      | str r s => simp [Val.ty] at hta
      | unit => simp [Val.ty] at hta
  | var hlook =>
      intro hwf
      obtain ⟨v, hv, hty, hr⟩ := hwf _ _ _ hlook
      exact Or.inl ⟨v, by simpa [eval] using hv, hty, hr⟩
  | add _ _ iha ihb =>
      intro hwf
      refine binary_sound (iha hwf) (ihb hwf) ?_
        FuelOut.addL (fun _ hva h => FuelOut.addR hva h)
      intro va hva hta _ vb hvb htb _
      cases va with
      | int m =>
          cases vb with
          | int n =>
              exact Or.inl ⟨.int (m + n),
                by simp [eval, hva, hvb], rfl, Nat.zero_le _⟩
          | bool b => simp [Val.ty] at htb
          | vec r xs => simp [Val.ty] at htb
          | str r s => simp [Val.ty] at htb
          | forge r a b => simp [Val.ty] at htb
          | unit => simp [Val.ty] at htb
      | bool b => simp [Val.ty] at hta
      | vec r xs => simp [Val.ty] at hta
      | str r s => simp [Val.ty] at hta
      | forge r a b => simp [Val.ty] at hta
      | unit => simp [Val.ty] at hta
  | len _ iha =>
      intro hwf
      refine unary_sound (iha hwf) ?_ FuelOut.len
      intro va hva hta _
      cases va with
      | vec r xs =>
          exact Or.inl ⟨.int xs.length, by simp [eval, hva],
                        rfl, Nat.zero_le _⟩
      | int n => simp [Val.ty] at hta
      | bool b => simp [Val.ty] at hta
      | str r s => simp [Val.ty] at hta
      | forge r a b => simp [Val.ty] at hta
      | unit => simp [Val.ty] at hta
  | lenStr _ iha =>
      intro hwf
      refine unary_sound (iha hwf) ?_ FuelOut.len
      intro va hva hta _
      cases va with
      | str r s =>
          exact Or.inl ⟨.int s.length, by simp [eval, hva],
                        rfl, Nat.zero_le _⟩
      | int n => simp [Val.ty] at hta
      | bool b => simp [Val.ty] at hta
      | vec r xs => simp [Val.ty] at hta
      | forge r a b => simp [Val.ty] at hta
      | unit => simp [Val.ty] at hta
  | push _ _ iha ihb =>
      intro hwf
      refine binary_sound (iha hwf) (ihb hwf) ?_
        FuelOut.pushL (fun _ hva h => FuelOut.pushR hva h)
      intro va hva hta hra vb hvb htb _
      cases va with
      | vec r xs =>
          cases vb with
          | int n =>
              refine Or.inl ⟨.vec r (xs ++ [n]),
                by simp [eval, hva, hvb], rfl, ?_⟩
              simpa [Val.region] using hra
          | bool b => simp [Val.ty] at htb
          | vec r' ys => simp [Val.ty] at htb
          | str r' s => simp [Val.ty] at htb
          | forge r' a b => simp [Val.ty] at htb
          | unit => simp [Val.ty] at htb
      | int n => simp [Val.ty] at hta
      | bool b => simp [Val.ty] at hta
      | str r s => simp [Val.ty] at hta
      | forge r a b => simp [Val.ty] at hta
      | unit => simp [Val.ty] at hta
  | ifE _ _ _ ihc iht ihe =>
      intro hwf
      cases ihc hwf with
      | inr h => exact Or.inr (FuelOut.ifC h)
      | inl hc =>
          obtain ⟨vc, hvc, htc, _⟩ := hc
          cases vc with
          | bool b =>
              cases b with
              | true =>
                  cases iht hwf with
                  | inr h => exact Or.inr (FuelOut.ifT hvc h)
                  | inl ht =>
                      obtain ⟨v, hv, hty, hr⟩ := ht
                      exact Or.inl ⟨v, by simp [eval, hvc, hv],
                        hty, Nat.le_trans hr
                          (Nat.le_max_left _ _)⟩
              | false =>
                  cases ihe hwf with
                  | inr h => exact Or.inr (FuelOut.ifE hvc h)
                  | inl he =>
                      obtain ⟨v, hv, hty, hr⟩ := he
                      exact Or.inl ⟨v, by simp [eval, hvc, hv],
                        hty, Nat.le_trans hr
                          (Nat.le_max_right _ _)⟩
          | int n => simp [Val.ty] at htc
          | vec r xs => simp [Val.ty] at htc
          | str r s => simp [Val.ty] at htc
          | forge r a b => simp [Val.ty] at htc
          | unit => simp [Val.ty] at htc
  | letIn _ _ iha ihb =>
      intro hwf
      cases iha hwf with
      | inr h => exact Or.inr (FuelOut.letA h)
      | inl ha =>
          obtain ⟨va, hva, hta, hra⟩ := ha
          cases ihb (envWF_cons hwf hta hra) with
          | inr h => exact Or.inr (FuelOut.letB hva h)
          | inl hb =>
              obtain ⟨v, hv, hty, hr⟩ := hb
              exact Or.inl ⟨v, by simp [eval, hva, hv], hty, hr⟩
  | seq _ _ iha ihb =>
      intro hwf
      cases iha hwf with
      | inr h => exact Or.inr (FuelOut.seqL h)
      | inl ha =>
          obtain ⟨va, hva, _, _⟩ := ha
          cases ihb hwf with
          | inr h => exact Or.inr (FuelOut.seqR hva h)
          | inl hb =>
              obtain ⟨v, hv, hty, hr⟩ := hb
              exact Or.inl ⟨v, by simp [eval, hva, hv], hty, hr⟩
  | capsule _ hle iha =>
      intro hwf
      cases iha hwf with
      | inr h => exact Or.inr (FuelOut.capsule h)
      | inl ha =>
          obtain ⟨v, hv, hty, hr⟩ := ha
          exact Or.inl ⟨v, by simpa [eval] using hv, hty, hr⟩
  | probe d ctx s l1 e1 l2 e2 w _ _ _ _ ihs ih1 ih2 ihw =>
      intro hwf
      cases ihs hwf with
      | inr h => exact Or.inr (FuelOut.probeS h)
      | inl hs =>
          obtain ⟨vs, hvs, hts, _⟩ := hs
          cases vs with
          | int n =>
              by_cases h1 : n = l1
              · subst h1
                cases ih1 hwf with
                | inr h => exact Or.inr (FuelOut.probe1 hvs h)
                | inl h1' =>
                    obtain ⟨v, hv, hty, hr⟩ := h1'
                    exact Or.inl ⟨v, by simp [eval, hvs, hv],
                      hty, Nat.le_trans hr (Nat.le_trans
                        (Nat.le_max_left _ _)
                        (Nat.le_max_left _ _))⟩
              · by_cases h2 : n = l2
                · subst h2
                  cases ih2 hwf with
                  | inr h =>
                      exact Or.inr (FuelOut.probe2 hvs h1 h)
                  | inl h2' =>
                      obtain ⟨v, hv, hty, hr⟩ := h2'
                      exact Or.inl ⟨v,
                        by simp [eval, hvs, h1, hv], hty,
                        Nat.le_trans hr (Nat.le_trans
                          (Nat.le_max_right _ _)
                          (Nat.le_max_left _ _))⟩
                · cases ihw hwf with
                  | inr h =>
                      exact Or.inr (FuelOut.probeW hvs h1 h2 h)
                  | inl hw =>
                      obtain ⟨v, hv, hty, hr⟩ := hw
                      exact Or.inl ⟨v,
                        by simp [eval, hvs, h1, h2, hv], hty,
                        Nat.le_trans hr (Nat.le_max_right _ _)⟩
          | bool b => simp [Val.ty] at hts
          | vec r xs => simp [Val.ty] at hts
          | str r s => simp [Val.ty] at hts
          | forge r a b => simp [Val.ty] at hts
          | unit => simp [Val.ty] at hts
  | whileFuel d ctx fuel c b _ _ ihc ihb =>
      intro hwf
      have aux : ∀ f : Nat,
          SoundRes d env (.whileFuel f c b) .unit 0 := by
        intro f
        induction f with
        | zero =>
            cases ihc hwf with
            | inr h => exact Or.inr (FuelOut.whileCond h)
            | inl hc =>
                obtain ⟨vc, hvc, htc, _⟩ := hc
                cases vc with
                | bool bb =>
                    cases bb with
                    | false =>
                        exact Or.inl ⟨.unit,
                          by simp [eval, hvc], rfl,
                          Nat.zero_le _⟩
                    | true =>
                        exact Or.inr (FuelOut.whileZero hvc)
                | int n => simp [Val.ty] at htc
                | vec r xs => simp [Val.ty] at htc
                | str r s => simp [Val.ty] at htc
                | forge r a b => simp [Val.ty] at htc
                | unit => simp [Val.ty] at htc
        | succ f ihf =>
            cases ihc hwf with
            | inr h => exact Or.inr (FuelOut.whileCond h)
            | inl hc =>
                obtain ⟨vc, hvc, htc, _⟩ := hc
                cases vc with
                | bool bb =>
                    cases bb with
                    | false =>
                        exact Or.inl ⟨.unit,
                          by simp [eval, hvc], rfl,
                          Nat.zero_le _⟩
                    | true =>
                        cases ihb hwf with
                        | inr h =>
                            exact Or.inr
                              (FuelOut.whileBody hvc h)
                        | inl hb =>
                            obtain ⟨vb, hvb, _, _⟩ := hb
                            cases ihf with
                            | inr h =>
                                exact Or.inr
                                  (FuelOut.whileSucc hvc hvb h)
                            | inl hf =>
                                obtain ⟨v, hv, hty, hr⟩ := hf
                                exact Or.inl ⟨v,
                                  by simp [eval, hvc, hvb, hv],
                                  hty, hr⟩
                | int n => simp [Val.ty] at htc
                | vec r xs => simp [Val.ty] at htc
                | str r s => simp [Val.ty] at htc
                | forge r a b => simp [Val.ty] at htc
                | unit => simp [Val.ty] at htc
      exact aux fuel

/-- Unconditional progress for the while-free fragment
    (everything except `whileFuel`): fuel exhaustion is the
    only failure mode, and it cannot occur here. -/
theorem soundness_whileFree {d : Nat} {ctx : Ctx} {env : Env}
    {e : Expr} {ty : Ty} {bound : Nat}
    (ht : Typed d ctx e ty bound) (hwf : EnvWF ctx env)
    (hfree : whileFree e = true) :
    ∃ v, eval d env e = some v ∧ v.ty = ty ∧
      v.region ≤ bound := by
  cases soundness ht hwf with
  | inl h => exact h
  | inr h =>
      have := fuelOut_contains_while h
      rw [hfree] at this
      cases this

/-- Probe is first-match: when the scrutinee equals the
    first literal, later arms are not taken, even if the
    second literal is the same. -/
theorem probe_first_match {d : Nat} {env : Env}
    {s e1 e2 w : Expr} {l1 l2 : Int}
    (hs : eval d env s = some (.int l1)) :
    eval d env (.probe s l1 e1 l2 e2 w) = eval d env e1 := by
  simp [eval, hs]

/-- Probe wildcard: a scrutinee matching no literal arm
    takes the wildcard arm. -/
theorem probe_wildcard {d : Nat} {env : Env}
    {s e1 e2 w : Expr} {l1 l2 n : Int}
    (hs : eval d env s = some (.int n))
    (h1 : n ≠ l1) (h2 : n ≠ l2) :
    eval d env (.probe s l1 e1 l2 e2 w) = eval d env w := by
  simp [eval, hs, h1, h2]

/-- A while whose condition stays true exhausts any fuel:
    evaluation is `none` (fuel out), which is exactly why
    soundness makes no termination claim. -/
theorem while_true_exhausts {d : Nat} {env : Env}
    {c b : Expr} {v : Val}
    (hc : eval d env c = some (.bool true))
    (hb : eval d env b = some v) (f : Nat) :
    eval d env (.whileFuel f c b) = none := by
  induction f with
  | zero => simp [eval, hc]
  | succ f ih => simp [eval, hc, hb, ih]

/-- Capsule escape (XP3009), mechanized: a well-typed capsule
    block at depth `d` never returns an aggregate allocated
    inside it (region `d + 1`); the result region is at most
    `d`, or evaluation exhausts while fuel inside.  Scalars
    (region 0) and outer aggregates cross. -/
theorem capsule_no_escape {d : Nat} {ctx : Ctx} {env : Env}
    {a : Expr} {ty : Ty} {bound : Nat}
    (ht : Typed d ctx (.capsule a) ty bound)
    (hwf : EnvWF ctx env) :
    (∃ v, eval d env (.capsule a) = some v ∧ v.region ≤ d) ∨
      FuelOut d env (.capsule a) := by
  cases ht with
  | capsule hbody hle =>
      cases soundness (Typed.capsule hbody hle) hwf with
      | inr h => exact Or.inr h
      | inl h =>
          obtain ⟨v, hv, _, hr⟩ := h
          exact Or.inl ⟨v, hv, Nat.le_trans hr hle⟩

/-- A fresh aggregate inside a capsule cannot be the capsule's
    result: the typing rule rejects it, because its bound
    `d + 1` is not `≤ d`. -/
theorem capsule_fresh_rejected (d : Nat) (ctx : Ctx) (xs : List Int)
    (bound : Nat) :
    ¬ Typed d ctx (.capsule (.vecLit xs)) .vec bound := by
  intro ht
  cases ht with
  | capsule hbody hle =>
      cases hbody
      exact Nat.not_succ_le_self d hle

theorem capsule_fresh_str_rejected (d : Nat) (ctx : Ctx)
    (s : String) (bound : Nat) :
    ¬ Typed d ctx (.capsule (.strLit s)) .str bound := by
  intro ht
  cases ht with
  | capsule hbody hle =>
      cases hbody
      exact Nat.not_succ_le_self d hle

theorem capsule_fresh_rec_rejected (d : Nat) (ctx : Ctx)
    (a b : Expr) (bound : Nat) :
    ¬ Typed d ctx (.capsule (.recLit a b)) .forge bound := by
  intro ht
  cases ht with
  | capsule hbody hle =>
      cases hbody
      exact Nat.not_succ_le_self d hle

/- ── Loan liveness (XP3020), mechanized core ──────────────
   Events on one loan along a path: the loan is used, its
   origin is mutated, or the loan is killed (reassigned).
   `liveAfter` is backward liveness on a straight-line path;
   `invalidated` is the checker's error condition.  Branch
   joins take the union, which is the location-sensitive
   part: mutation on a branch where the loan is not used
   afterwards is not an invalidation. -/

inductive Event where
  | use | mutate | kill | other
  deriving DecidableEq, Repr

/-- Loan is live at the head of the path: used before killed. -/
def liveAfter : List Event → Bool
  | [] => false
  | .use :: _ => true
  | .kill :: _ => false
  | _ :: rest => liveAfter rest

/-- Some mutation happens while the loan is live afterwards. -/
def invalidated : List Event → Bool
  | [] => false
  | .mutate :: rest => liveAfter rest || invalidated rest
  | .kill :: _ => false
  | _ :: rest => invalidated rest

theorem liveAfter_spec {evs : List Event} :
    liveAfter evs = true ↔
    ∃ pre post, evs = pre ++ .use :: post ∧ .kill ∉ pre := by
  induction evs with
  | nil => simp [liveAfter]
  | cons e rest ih =>
      cases e with
      | use =>
          constructor
          · intro _
            exact ⟨[], rest, rfl, by simp⟩
          · intro _
            rfl
      | kill =>
          constructor
          · intro h
            simp [liveAfter] at h
          · rintro ⟨pre, post, hpre, hkill⟩
            cases pre with
            | nil => simp at hpre
            | cons p ps =>
                simp only [List.cons_append, List.cons.injEq] at hpre
                obtain ⟨rfl, -⟩ := hpre
                simp at hkill
      | mutate =>
          simp only [liveAfter]
          rw [ih]
          constructor
          · rintro ⟨pre, post, rfl, hkill⟩
            exact ⟨.mutate :: pre, post, rfl, by
              simp only [List.mem_cons, not_or]
              exact ⟨by decide, hkill⟩⟩
          · rintro ⟨pre, post, hpre, hkill⟩
            cases pre with
            | nil => simp at hpre
            | cons p ps =>
                simp only [List.cons_append, List.cons.injEq] at hpre
                obtain ⟨rfl, rfl⟩ := hpre
                exact ⟨ps, post, rfl, by
                  intro hmem
                  exact hkill (List.mem_cons_of_mem _ hmem)⟩
      | other =>
          simp only [liveAfter]
          rw [ih]
          constructor
          · rintro ⟨pre, post, rfl, hkill⟩
            exact ⟨.other :: pre, post, rfl, by
              simp only [List.mem_cons, not_or]
              exact ⟨by decide, hkill⟩⟩
          · rintro ⟨pre, post, hpre, hkill⟩
            cases pre with
            | nil => simp at hpre
            | cons p ps =>
                simp only [List.cons_append, List.cons.injEq] at hpre
                obtain ⟨rfl, rfl⟩ := hpre
                exact ⟨ps, post, rfl, by
                  intro hmem
                  exact hkill (List.mem_cons_of_mem _ hmem)⟩

/-- Soundness of the invalidation check: if it fires, there
    really is a mutation with a use of the loan after it and
    no kill in between. -/
theorem invalidated_sound {evs : List Event}
    (h : invalidated evs = true) :
    ∃ pre mid post, evs = pre ++ .mutate :: mid ++ .use :: post ∧
      .kill ∉ pre ∧ .kill ∉ mid := by
  induction evs with
  | nil => simp [invalidated] at h
  | cons e rest ih =>
      cases e with
      | use =>
          simp only [invalidated] at h
          obtain ⟨pre, mid, post, rfl, hk1, hk2⟩ := ih h
          exact ⟨.use :: pre, mid, post, rfl, by
            simp only [List.mem_cons, not_or]
            exact ⟨by decide, hk1⟩, hk2⟩
      | kill => simp [invalidated] at h
      | other =>
          simp only [invalidated] at h
          obtain ⟨pre, mid, post, rfl, hk1, hk2⟩ := ih h
          exact ⟨.other :: pre, mid, post, rfl, by
            simp only [List.mem_cons, not_or]
            exact ⟨by decide, hk1⟩, hk2⟩
      | mutate =>
          simp only [invalidated, Bool.or_eq_true] at h
          cases h with
          | inl hla =>
              obtain ⟨mid, post, hrest, hk⟩ :=
                liveAfter_spec.mp hla
              exact ⟨[], mid, post, by simp [hrest], by simp, hk⟩
          | inr hinv =>
              obtain ⟨pre, mid, post, rfl, hk1, hk2⟩ := ih hinv
              exact ⟨.mutate :: pre, mid, post, rfl, by
                simp only [List.mem_cons, not_or]
                exact ⟨by decide, hk1⟩, hk2⟩

/-- Completeness on a path: a mutation followed by a use
    with no kill in between is always caught. -/
theorem invalidated_complete {pre mid post : List Event}
    (hk1 : .kill ∉ pre) (hk2 : .kill ∉ mid) :
    invalidated (pre ++ .mutate :: mid ++ .use :: post) = true := by
  induction pre with
  | nil =>
      have hla : liveAfter (mid ++ .use :: post) = true :=
        liveAfter_spec.mpr ⟨mid, post, rfl, hk2⟩
      show invalidated (.mutate :: (mid ++ .use :: post)) = true
      simp [invalidated, hla]
  | cons e rest ih =>
      have hk1' : .kill ∉ rest := fun h =>
        hk1 (List.mem_cons_of_mem _ h)
      have hne : e ≠ .kill := fun h => hk1 (by simp [h])
      cases e with
      | kill => exact absurd rfl hne
      | use =>
          simp only [List.cons_append, invalidated]
          exact ih hk1'
      | other =>
          simp only [List.cons_append, invalidated]
          exact ih hk1'
      | mutate =>
          simp only [List.cons_append, invalidated, Bool.or_eq_true]
          right
          exact ih hk1'

/-- Branch join is union: a loan live after either branch is
    live before the join, and dead after both means dead. -/
theorem liveAfter_branch_join (a b : List Event) :
    (liveAfter a || liveAfter b) = true ↔
    liveAfter a = true ∨ liveAfter b = true := by
  simp [Bool.or_eq_true]

end XPhageCore
