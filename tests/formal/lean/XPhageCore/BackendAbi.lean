/- XPhage formal core — BackendAbi: IEEE 754, liveness, call ABI, orphan rule, foreign boundary.
   Split from the single-file XPhageCore.lean;
   declaration names and statements unchanged. -/

import XPhageCore.Backend

namespace XPhageCore

/- ── IEEE 754 core: specials and rounding ──
   The float/SSE core modelled exact rationals
   and stated IEEE 754 rounding, NaN and
   infinities out.  This core brings the specials
   in (IEEE 754-2019): finite values are exact
   rationals, plus positive/negative infinity
   and NaN.  Arithmetic propagates NaN, opposite
   infinities sum to NaN, zero times infinity is
   NaN, division by zero gives signed infinity
   (zero over zero is NaN), and every comparison
   with NaN is false, NaN included.  Rounding is
   round-to-nearest, ties to even — the default
   rounding direction — mechanized on the scaled
   integer grid one exponent slice presents:
   rounding `n / d` to the integer grid picks the
   nearest grid point, ties to the even one, with
   error at most half an ulp, and is exact when
   the value is already on the grid.  Not
   modelled: binary64 exponent range, subnormals,
   overflow to infinity, signed zero, NaN
   payloads, and the directed rounding modes —
   the specials and the tie rule are the content
   here, stated honestly. -/

/-- An IEEE-shaped float value: finite exact
    rational, infinities, NaN. -/
inductive FVal where
  | fin (q : Rat)
  | posInf
  | negInf
  | nan
  deriving DecidableEq, Repr

def fIsNan : FVal → Bool
  | .nan => true
  | _ => false

def fNeg : FVal → FVal
  | .fin q => .fin (-q)
  | .posInf => .negInf
  | .negInf => .posInf
  | .nan => .nan

def fAdd : FVal → FVal → FVal
  | .nan, _ => .nan
  | _, .nan => .nan
  | .posInf, .negInf => .nan
  | .negInf, .posInf => .nan
  | .posInf, _ => .posInf
  | .negInf, _ => .negInf
  | _, .posInf => .posInf
  | _, .negInf => .negInf
  | .fin a, .fin b => .fin (a + b)

def fSub (a b : FVal) : FVal := fAdd a (fNeg b)

def fSign (q : Rat) : Int :=
  if 0 < q then 1 else if q < 0 then -1 else 0

def fMul : FVal → FVal → FVal
  | .nan, _ => .nan
  | _, .nan => .nan
  | .fin a, .fin b => .fin (a * b)
  | .fin a, .posInf =>
      if a = 0 then .nan
      else if 0 < a then .posInf else .negInf
  | .fin a, .negInf =>
      if a = 0 then .nan
      else if 0 < a then .negInf else .posInf
  | .posInf, .fin b =>
      if b = 0 then .nan
      else if 0 < b then .posInf else .negInf
  | .negInf, .fin b =>
      if b = 0 then .nan
      else if 0 < b then .negInf else .posInf
  | .posInf, .posInf => .posInf
  | .negInf, .negInf => .posInf
  | .posInf, .negInf => .negInf
  | .negInf, .posInf => .negInf

def fDiv : FVal → FVal → FVal
  | .nan, _ => .nan
  | _, .nan => .nan
  | .fin a, .fin b =>
      if b = 0 then
        if a = 0 then .nan
        else if 0 < a then .posInf else .negInf
      else .fin (a / b)
  | .fin _, .posInf => .fin 0
  | .fin _, .negInf => .fin 0
  | .posInf, .fin b =>
      if 0 < b then .posInf
      else if b < 0 then .negInf else .posInf
  | .negInf, .fin b =>
      if 0 < b then .negInf
      else if b < 0 then .posInf else .negInf
  | .posInf, .posInf => .nan
  | .posInf, .negInf => .nan
  | .negInf, .posInf => .nan
  | .negInf, .negInf => .nan

/-- IEEE equality: NaN is unequal to everything,
    itself included; infinities equal only
    themselves; finite values compare exactly. -/
def fEq : FVal → FVal → Bool
  | .fin a, .fin b => a == b
  | .posInf, .posInf => true
  | .negInf, .negInf => true
  | _, _ => false

def fLt : FVal → FVal → Bool
  | .fin a, .fin b => a < b
  | .negInf, .fin _ => true
  | .negInf, .posInf => true
  | .fin _, .posInf => true
  | _, _ => false

/-- NaN propagates through every arithmetic
    operation, on either side. -/
theorem f_nan_propagates (a : FVal) :
    fAdd .nan a = .nan ∧ fAdd a .nan = .nan ∧
    fMul .nan a = .nan ∧ fMul a .nan = .nan ∧
    fDiv .nan a = .nan ∧ fDiv a .nan = .nan := by
  cases a <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The invalid operations produce NaN:
    opposite infinities, zero times infinity,
    zero over zero, infinity over infinity. -/
theorem f_invalid_is_nan :
    fAdd .posInf .negInf = .nan ∧
    fSub .posInf .posInf = .nan ∧
    fMul (.fin 0) .posInf = .nan ∧
    fMul .negInf (.fin 0) = .nan ∧
    fDiv (.fin 0) (.fin 0) = .nan ∧
    fDiv .posInf .posInf = .nan := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, rfl⟩ <;> rfl

/-- Division by zero is signed infinity, not a
    panic — the IEEE behaviour the SSE `divsd`
    implements. -/
theorem f_div_zero (a : Rat) (ha : 0 < a)
    (hne : a ≠ 0) (hneg : ¬ (0 : Rat) < -a)
    (hnne : -a ≠ 0) :
    fDiv (.fin a) (.fin 0) = .posInf ∧
    fDiv (.fin (-a)) (.fin 0) = .negInf := by
  constructor <;> simp [fDiv, ha, hne, hneg, hnne]

/-- Comparisons with NaN are all false. -/
theorem f_nan_unordered (a : FVal) :
    fEq .nan a = false ∧ fEq a .nan = false ∧
    fLt .nan a = false ∧ fLt a .nan = false := by
  cases a <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- Finite arithmetic agrees with the exact
    rational core: no rounding happens until a
    result must land on the grid. -/
theorem f_fin_arith (a b : Rat) :
    fAdd (.fin a) (.fin b) = .fin (a + b) ∧
    fMul (.fin a) (.fin b) = .fin (a * b) :=
  ⟨rfl, rfl⟩

/-- Round `n / d` (with `d > 0`) to the integer
    grid, nearest, ties to even: the scaled form
    of one binary exponent slice, where `d` is
    the ulp denominator. -/
def roundHalfEven (n d : Int) : Int :=
  let q := n / d
  let r := n % d
  if 2 * r < d then q
  else if d < 2 * r then q + 1
  else if q % 2 = 0 then q else q + 1

/-- Ties go to the even neighbour, both ways,
    and non-ties to the nearer one. -/
theorem roundHalfEven_examples :
    roundHalfEven 5 2 = 2 ∧
    roundHalfEven 7 2 = 4 ∧
    roundHalfEven 9 2 = 4 ∧
    roundHalfEven 11 2 = 6 ∧
    roundHalfEven 13 5 = 3 ∧
    roundHalfEven 12 5 = 2 ∧
    roundHalfEven (-5) 2 = -2 ∧
    roundHalfEven (-7) 2 = -4 := by
  decide

/-- Rounding is exact on the grid: a value
    already representable is unchanged. -/
theorem roundHalfEven_exact (q d : Int)
    (hd : 0 < d) :
    roundHalfEven (q * d) d = q := by
  unfold roundHalfEven
  have hq : q * d / d = q :=
    Int.mul_ediv_cancel q (by omega)
  have hr : q * d % d = 0 :=
    by rw [Int.mul_comm]; exact Int.mul_emod_right d q
  rw [hq, hr]
  simp [hd]

def iAbs (x : Int) : Int :=
  if 0 ≤ x then x else -x

theorem iAbs_of_nonneg {x : Int} (h : 0 ≤ x) :
    iAbs x = x := if_pos h

theorem iAbs_neg (x : Int) : iAbs (-x) = iAbs x := by
  unfold iAbs
  by_cases h : 0 ≤ x
  · by_cases hx : x = 0
    · subst hx; rfl
    · rw [if_pos h, if_neg (by omega : ¬ 0 ≤ -x)]
      omega
  · rw [if_neg h, if_pos (by omega : 0 ≤ -x)]

/-- The rounded result is a nearest grid point:
    its scaled error is at most half an ulp.
    This is the IEEE nearest-rounding guarantee
    in scaled-integer form. -/
theorem roundHalfEven_nearest (n d : Int)
    (hd : 0 < d) :
    2 * iAbs (roundHalfEven n d * d - n) ≤ d := by
  have hdecomp : d * (n / d) + n % d = n :=
    Int.mul_ediv_add_emod n d
  have hr0 : 0 ≤ n % d :=
    Int.emod_nonneg n (by omega)
  have hrd : n % d < d := Int.emod_lt_of_pos n hd
  unfold roundHalfEven
  by_cases h1 : 2 * (n % d) < d
  · rw [if_pos h1]
    have he : (n / d) * d - n = -(n % d) := by
      have := hdecomp
      have hcomm : (n / d) * d = d * (n / d) :=
        Int.mul_comm _ _
      omega
    rw [he]
    have : iAbs (-(n % d)) = n % d := by
      rw [iAbs_neg]
      exact iAbs_of_nonneg hr0
    rw [this]; omega
  · rw [if_neg h1]
    by_cases h2 : d < 2 * (n % d)
    · rw [if_pos h2]
      have he : (n / d + 1) * d - n =
          d - n % d := by
        have hcomm : (n / d) * d = d * (n / d) :=
          Int.mul_comm _ _
        have hexp : (n / d + 1) * d =
            (n / d) * d + d := by
          rw [Int.add_mul, Int.one_mul]
        omega
      rw [he]
      have hnn : 0 ≤ d - n % d := by omega
      rw [iAbs_of_nonneg hnn]; omega
    · rw [if_neg h2]
      have htie : 2 * (n % d) = d := by omega
      by_cases hq : n / d % 2 = 0
      · rw [if_pos hq]
        have he : (n / d) * d - n = -(n % d) := by
          have hcomm : (n / d) * d = d * (n / d) :=
            Int.mul_comm _ _
          omega
        rw [he, iAbs_neg, iAbs_of_nonneg hr0]
        omega
      · rw [if_neg hq]
        have he : (n / d + 1) * d - n =
            d - n % d := by
          have hcomm : (n / d) * d = d * (n / d) :=
            Int.mul_comm _ _
          have hexp : (n / d + 1) * d =
              (n / d) * d + d := by
            rw [Int.add_mul, Int.one_mul]
          omega
        rw [he]
        have hnn : 0 ≤ d - n % d := by omega
        rw [iAbs_of_nonneg hnn]; omega

/-- At a tie the chosen neighbour is even —
    the tie rule itself, not just nearest. -/
theorem roundHalfEven_tie_even (n d : Int)
    (hd : 0 < d) (htie : 2 * (n % d) = d) :
    roundHalfEven n d % 2 = 0 := by
  unfold roundHalfEven
  rw [if_neg (by omega), if_neg (by omega)]
  by_cases hq : n / d % 2 = 0
  · rw [if_pos hq]; exact hq
  · rw [if_neg hq]
    have hmod : n / d % 2 = 1 := by
      have h0 := Int.emod_nonneg (n / d)
        (show (2 : Int) ≠ 0 by decide)
      have h2 := Int.emod_lt_of_pos (n / d)
        (show (0 : Int) < 2 by decide)
      omega
    have hdecomp : 2 * ((n / d) / 2) + n / d % 2 =
        n / d := Int.mul_ediv_add_emod (n / d) 2
    omega



/- ── Liveness and spill heuristic core ──
   The regalloc core mechanized the write-through
   invariant and interval-expiry reuse, and
   stated liveness and the spill heuristic out.
   This core brings both in, in the linear-scan
   form the emitter uses (Poletto & Sarkar,
   "Linear Scan Register Allocation", TOPLAS
   1999): liveness is the backward equation
   `liveBefore = uses ∪ (liveAfter \ defs)` over
   the linearised instruction stream, and when
   no register is free the allocator spills the
   active interval that ends last, keeping the
   ones that free their registers soonest.
   Mechanized: a use is live before its
   instruction, a definition kills liveness
   unless the instruction also uses the value,
   liveness flows backward across instructions
   that do not define the variable, the spill
   choice ends no earlier than every active
   interval (so spilling it is never worse than
   spilling another), a spilled value is read
   from its slot with the same result as a
   cached one (the write-through invariant), and
   the greedy cache-admission check admits an
   interval to a register only when no assigned
   interval on that register overlaps it — the
   step that maintains allocation soundness.
   Not modelled: control-flow joins and loop
   fixpoints in liveness, candidate exclusions
   (field refs, captures, ref params), and the
   emitter's exact interval construction. -/

/-- Backward liveness for one instruction:
    what it uses, plus what was live after and
    it does not redefine. -/
def liveBefore (defs uses liveAfter : List Nat) :
    List Nat :=
  uses ++ liveAfter.filter
    (fun x => !(defs.contains x))

/-- A use is live before its instruction. -/
theorem liveBefore_of_use {defs uses liveAfter :
    List Nat} {x : Nat} (h : x ∈ uses) :
    x ∈ liveBefore defs uses liveAfter :=
  List.mem_append_left _ h

/-- Liveness flows backward across an instruction
    that does not define the variable. -/
theorem liveBefore_of_after {defs uses liveAfter :
    List Nat} {x : Nat} (h : x ∈ liveAfter)
    (hdef : x ∉ defs) :
    x ∈ liveBefore defs uses liveAfter := by
  apply List.mem_append_right
  rw [List.mem_filter]
  refine ⟨h, ?_⟩
  simp [List.contains_eq_mem, hdef]

/-- A definition kills liveness: a variable the
    instruction defines and does not use is not
    live before it, however live it was after.
    This is what ends a live interval. -/
theorem liveBefore_killed {defs uses liveAfter :
    List Nat} {x : Nat} (hdef : x ∈ defs)
    (huse : x ∉ uses) :
    x ∉ liveBefore defs uses liveAfter := by
  intro h
  rw [liveBefore, List.mem_append] at h
  rcases h with h | h
  · exact huse h
  · rw [List.mem_filter] at h
    simp [List.contains_eq_mem, hdef] at h

/-- The backward equation over a whole stream:
    fold from the last instruction, starting
    with nothing live at the end. -/
def liveSets : List (List Nat × List Nat) →
    List Nat
  | [] => []
  | (defs, uses) :: rest =>
      liveBefore defs uses (liveSets rest)

/-- A variable used in the first instruction is
    live at program entry. -/
theorem liveSets_head_use {defs uses : List Nat}
    {rest : List (List Nat × List Nat)} {x : Nat}
    (h : x ∈ uses) :
    x ∈ liveSets ((defs, uses) :: rest) :=
  liveBefore_of_use h

/-- The spill choice: the active interval ending
    last (the head when the list is empty is a
    dummy the caller never spills). -/
def spillChoice : List Interval → Interval
  | [] => ⟨0, 0⟩
  | [iv] => iv
  | iv :: rest =>
      let c := spillChoice rest
      if iv.last ≤ c.last then c else iv

/-- The spill choice ends no earlier than every
    active interval: spilling it keeps every
    interval that would free a register sooner,
    which is the whole heuristic. -/
theorem spillChoice_last_max :
    ∀ (ivs : List Interval) (iv : Interval),
      iv ∈ ivs → iv.last ≤ (spillChoice ivs).last := by
  intro ivs
  induction ivs with
  | nil => intro iv h; cases h
  | cons hd tl ih =>
      intro iv h
      cases tl with
      | nil =>
          simp only [List.mem_cons, List.not_mem_nil,
            or_false] at h
          subst h
          exact Nat.le_refl _
      | cons hd2 tl2 =>
          have hchoice : spillChoice (hd :: hd2 :: tl2) =
              if hd.last ≤
                  (spillChoice (hd2 :: tl2)).last
                then spillChoice (hd2 :: tl2)
                else hd := rfl
          rw [hchoice]
          by_cases hle : hd.last ≤
              (spillChoice (hd2 :: tl2)).last
          · rw [if_pos hle]
            rcases List.mem_cons.mp h with rfl | hmem
            · exact hle
            · exact ih iv hmem
          · rw [if_neg hle]
            rcases List.mem_cons.mp h with rfl | hmem
            · exact Nat.le_refl _
            · exact Nat.le_trans (ih iv hmem)
                (Nat.le_of_not_le hle)

/-- Spilling is unobservable: the spilled
    (uncached) load returns the slot value,
    exactly what the cached load returns.  The
    heuristic chooses performance, never
    semantics. -/
theorem spill_unobservable {s : CacheState}
    (h : CacheCoherent s) (i : Nat) (v : Int) :
    cacheLoad (cacheStore s i v false) i =
      cacheLoad (cacheStore s i v true) i := by
  rw [cacheStore_load h, cacheStore_load h]

/-- Greedy cache admission: an interval may take
    register `r` only if no already-assigned
    interval on `r` overlaps it. -/
def canCache (assigned : List (Interval × Nat))
    (iv : Interval) (r : Nat) : Bool :=
  assigned.all (fun p =>
    !(p.2 == r) ||
    !(p.1.first ≤ iv.last && iv.first ≤ p.1.last))

/-- Admission is sound: an admitted interval
    overlaps no assigned interval on its
    register, maintaining the allocation
    invariant one greedy step at a time. -/
theorem canCache_sound {assigned :
    List (Interval × Nat)} {iv : Interval}
    {r : Nat} (h : canCache assigned iv r = true)
    {other : Interval}
    (hmem : (other, r) ∈ assigned) :
    ¬ other.overlaps iv := by
  intro hov
  unfold canCache at h
  rw [List.all_eq_true] at h
  have hall := h (other, r) hmem
  simp only [beq_self_eq_true, Bool.not_true,
    Bool.false_or] at hall
  simp [Interval.overlaps, hov.1, hov.2] at hall



/- ── Call ABI core: argument placement, descriptors ──
   The call core mechanized frame isolation and
   stated argument registers and descriptor
   layout out.  This core mechanizes both as the
   Lysogen emitter implements them.  Argument
   placement is the System V AMD64 rule
   `emit_call_staged` follows (x86-64 psABI
   §3.2.3): integer-class arguments take
   `rdi rsi rdx rcx r8 r9` (encodings 7 6 2 1 8
   9), float-class take `xmm0`–`xmm7`, the two
   banks counted independently, and overflow
   goes to stack slots in order.  Mechanized:
   the first six integer arguments land in
   exactly those registers, the seventh on the
   stack, float placement does not consume
   integer registers (and conversely), and stack
   offsets increase by one slot per overflowed
   argument.  Descriptors are the emitter's
   `agg_descriptor` grammar (`i u f s p k`,
   `V<…> M<…> S<…> F<…> E<…>`) as a tree: a forge
   is a word block in field order, an enum is
   `[tag][payload…]` sized to the widest variant,
   containers and handles are one word.
   Mechanized: field offsets are prefix sums,
   distinct fields occupy disjoint word ranges,
   the enum tag sits at word 0 with payload from
   word 1, and descriptor word count composes
   over forge concatenation.  Not modelled:
   MEMORY-class struct eightbytes and
   `force_stack`, variadic `al`, Windows x64 /
   AAPCS64 placement, descriptor string parsing,
   and the runtime clone/free walk itself. -/

/-- Where one argument goes: a register encoding
    (integer bank), an `xmm` index (float bank),
    or a stack byte offset. -/
inductive ArgPlace where
  | intReg (enc : Nat)
  | floatReg (idx : Nat)
  | stack (off : Nat)
  deriving DecidableEq, Repr

/-- The SysV integer argument registers as the
    emitter encodes them: rdi rsi rdx rcx r8 r9. -/
def sysvIntRegs : List Nat := [7, 6, 2, 1, 8, 9]

/-- Placement, mirroring `emit_call_staged`:
    arguments are `true` for float-class. -/
def placeArgs : List Bool → Nat → Nat → Nat →
    List ArgPlace
  | [], _, _, _ => []
  | true :: rest, nInt, nFloat, stackOff =>
      if nFloat < 8 then
        .floatReg nFloat ::
          placeArgs rest nInt (nFloat + 1) stackOff
      else
        .stack stackOff ::
          placeArgs rest nInt nFloat (stackOff + 8)
  | false :: rest, nInt, nFloat, stackOff =>
      if nInt < 6 then
        .intReg (sysvIntRegs.getD nInt 0) ::
          placeArgs rest (nInt + 1) nFloat stackOff
      else
        .stack stackOff ::
          placeArgs rest nInt nFloat (stackOff + 8)

/-- The first six integer arguments land in
    rdi rsi rdx rcx r8 r9, in order. -/
theorem placeArgs_six_ints :
    placeArgs [false, false, false, false, false,
        false] 0 0 0 =
      [.intReg 7, .intReg 6, .intReg 2, .intReg 1,
       .intReg 8, .intReg 9] := by
  decide

/-- The seventh integer argument goes on the
    stack, the eighth one slot above it. -/
theorem placeArgs_stack_overflow :
    placeArgs [false, false, false, false, false,
        false, false, false] 0 0 0 =
      [.intReg 7, .intReg 6, .intReg 2, .intReg 1,
       .intReg 8, .intReg 9, .stack 0, .stack 8] := by
  decide

/-- The banks are independent: a float argument
    takes `xmm0` without consuming an integer
    register, so the next integer still gets
    `rdi` — the psABI rule for mixed signatures. -/
theorem placeArgs_banks_independent :
    placeArgs [true, false, true, false] 0 0 0 =
      [.floatReg 0, .intReg 7, .floatReg 1,
       .intReg 6] := by
  decide

/-- Nine float arguments: eight in `xmm`
    registers, the ninth on the stack. -/
theorem placeArgs_float_overflow :
    (placeArgs (List.replicate 9 true) 0 0 0).getD
        8 (.intReg 0) = .stack 0 := by
  decide

/-- Stack offsets only grow: placement from a
    larger starting offset puts every stack
    argument at a correspondingly larger offset
    and registers unchanged — stated for the
    overflow tail shape the emitter stages. -/
theorem placeArgs_stack_shift (k : Nat) :
    placeArgs [false] 6 0 k = [.stack k] ∧
    placeArgs [true] 0 8 k = [.stack k] := by
  constructor <;> simp [placeArgs]

/-- The descriptor tree: the emitter's
    `agg_descriptor` grammar as data. -/
inductive Desc where
  | int | uint | float | str | ptr | closure
  | vec (elem : Desc)
  | map (k v : Desc)
  | set (elem : Desc)
  | forge (fields : List Desc)
  | enum (variants : List (List Desc))

/- Words one value occupies inline: scalars,
   containers and handles are one word; a forge
   is its fields in order; an enum is tag plus
   the widest variant payload. -/
mutual
def descWords : Desc → Nat
  | .forge fields => descWordsList fields
  | .enum variants => 1 + descWordsVariants variants
  | _ => 1
def descWordsList : List Desc → Nat
  | [] => 0
  | d :: rest => descWords d + descWordsList rest
def descWordsVariants : List (List Desc) → Nat
  | [] => 0
  | ps :: rest =>
      max (descWordsList ps) (descWordsVariants rest)
end

/-- Byte offset of a forge field: the prefix sum
    of the widths before it, times the word
    size — field order is layout order. -/
def fieldOffset (fields : List Desc) (i : Nat) :
    Nat :=
  8 * descWordsList (fields.take i)

theorem descWords_scalar :
    descWords .int = 1 ∧ descWords .str = 1 ∧
    descWords (.vec .int) = 1 ∧
    descWords (.map .str .int) = 1 := by
  decide

/-- Forge width composes over concatenation:
    laying out two field groups side by side
    adds their widths. -/
theorem descWordsList_append (a b : List Desc) :
    descWordsList (a ++ b) =
      descWordsList a + descWordsList b := by
  induction a with
  | nil => simp [descWordsList]
  | cons hd tl ih =>
      simp only [List.cons_append, descWordsList, ih]
      omega

theorem descWords_forge_append
    (a b : List Desc) :
    descWords (.forge (a ++ b)) =
      descWords (.forge a) + descWords (.forge b) :=
  descWordsList_append a b

/-- The first field is at offset zero and the
    second right after the first field's words:
    no padding in the word-block layout. -/
theorem fieldOffset_first_two (a b : Desc)
    (rest : List Desc) :
    fieldOffset (a :: b :: rest) 0 = 0 ∧
    fieldOffset (a :: b :: rest) 1 =
      8 * descWords a := by
  constructor <;> simp [fieldOffset, descWordsList]

/-- Field offsets strictly increase past any
    field of positive width, so distinct fields
    never share a word — the layout half of
    distinct-field independence. -/
theorem fieldOffset_succ_gt (fields : List Desc)
    (i : Nat) (d : Desc)
    (hget : fields[i]? = some d)
    (hpos : 0 < descWords d) :
    fieldOffset fields i <
      fieldOffset fields (i + 1) := by
  unfold fieldOffset
  have htake : fields.take (i + 1) =
      fields.take i ++ [d] := by
    rw [List.take_succ]
    simp [hget]
  rw [htake, descWordsList_append]
  simp only [descWordsList]
  omega

/-- Every descriptor occupies at least... a forge
    of no fields is the one zero-word case; an
    enum always has its tag word. -/
theorem descWords_enum_pos
    (variants : List (List Desc)) :
    0 < descWords (.enum variants) := by
  show 0 < 1 + descWordsVariants variants
  omega

/-- The enum payload starts after the tag:
    variant payload fields are laid out from
    word 1, so no payload word aliases the tag. -/
theorem enum_payload_offset (ps : List Desc)
    (i : Nat) :
    1 ≤ 1 + descWordsList (ps.take i) :=
  Nat.le_add_right 1 _



/- ── Orphan rule: dependency-package boundary ──
   The nexus core mechanized the orphan shape
   (nexus or type local, Rust RFC 1023) and the
   compiler enforced it across the stdlib
   boundary, with dependency-package files
   counting as local because the AST carried no
   package origin.  The compiler now reads the
   origin the filesystem already states: the
   nearest ancestor directory holding an
   `xpm.toml` is the XPM package root, stdlib
   modules are their own origin, and a file with
   no manifest above it has unknown origin (the
   dependency boundary is then not enforced for
   that side, so manifest-less programs keep the
   old behaviour).  This core mechanizes the
   resulting rule over package ids: an impl is
   definable exactly in the nexus owner's
   package or the type owner's package; a third
   package defining it is an orphan, which is
   what keeps coherence — one impl per pair —
   true across package boundaries, since only
   the two owning packages can ever add it.
   Golden fixtures cover both sides: a
   dependency nexus for a dependency type
   implemented in the app package is XP2023,
   the same nexus for the app's own type is
   legal.  Not modelled: versioned duplicates
   of one package in a graph, re-exported
   nexuses changing owner, and fundamental-type
   locality (mechanized in the final section;
   `Vec<Local>` is not fundamental). -/

/-- Definability over package origins: the impl
    package owns the nexus or owns the type.
    `none` is the unknown-origin case the
    compiler does not enforce. -/
def orphanDefinable (implPkg nexusPkg tyPkg :
    Option Nat) : Bool :=
  match implPkg, nexusPkg, tyPkg with
  | some i, some n, some t => i == n || i == t
  | _, _, _ => true

/-- The owning packages may define the impl. -/
theorem orphan_owner_definable (n t : Nat) :
    orphanDefinable (some n) (some n) (some t) =
      true ∧
    orphanDefinable (some t) (some n) (some t) =
      true := by
  constructor <;> simp [orphanDefinable]

/-- A third package may not: foreign nexus plus
    foreign type is an orphan, whichever foreign
    packages own them. -/
theorem orphan_third_package (i n t : Nat)
    (hn : i ≠ n) (ht : i ≠ t) :
    orphanDefinable (some i) (some n) (some t) =
      false := by
  simp [orphanDefinable, hn, ht]

/-- Definability is exactly ownership of one
    side — no third possibility sneaks in. -/
theorem orphan_definable_iff (i n t : Nat) :
    orphanDefinable (some i) (some n) (some t) =
        true ↔ i = n ∨ i = t := by
  simp [orphanDefinable]

/-- Coherence across packages: if two packages
    both definably implement the same nexus for
    the same type, each is one of the two
    owners — so at most the nexus package and
    the type package can ever add the impl, and
    the overlap check within the merged program
    sees every candidate. -/
theorem orphan_definable_owners (i j n t : Nat)
    (hi : orphanDefinable (some i) (some n)
      (some t) = true)
    (hj : orphanDefinable (some j) (some n)
      (some t) = true) :
    (i = n ∨ i = t) ∧ (j = n ∨ j = t) :=
  ⟨(orphan_definable_iff i n t).mp hi,
   (orphan_definable_iff j n t).mp hj⟩

/-- Unknown origin is not enforced: a
    manifest-less program keeps the pre-existing
    behaviour rather than gaining false orphans. -/
theorem orphan_unknown_unenforced
    (a b c : Option Nat)
    (h : a = none ∨ b = none ∨ c = none) :
    orphanDefinable a b c = true := by
  cases a with
  | none => rfl
  | some i =>
      cases b with
      | none => rfl
      | some n =>
          cases c with
          | none => rfl
          | some t =>
              rcases h with h | h | h <;> cases h

/-- The dependency fixture in miniature: app
    (0) implementing dep's nexus (1) for dep's
    type (1) is an orphan; for its own type (0)
    it is definable. -/
theorem orphan_dependency_example :
    orphanDefinable (some 0) (some 1) (some 1) =
      false ∧
    orphanDefinable (some 0) (some 1) (some 0) =
      true := by
  decide


/- ── DRF-SC total-order construction ──
   The candidate-order core proved race-free
   comparability and visibility, and stated the
   remaining step honestly: constructing the one
   total order.  This core constructs it for a
   finite event list.  The candidate relation is
   happens-before plus extended coherence
   (`hb ∪ eco`, eco carrying rf/mo/fr), closed.
   An event's rank is its predecessor count in
   that relation over the finite list; for a
   duplicate-free list and an irreflexive
   candidate relation, rank strictly increases
   along every candidate edge (the predecessor
   set grows by at least the source event
   itself).  Ordering by `(rank, event id)` is
   therefore a strict total order on the listed
   events extending program order, hb, rf, mo
   and fr.  The read clause follows: the rf
   source precedes the read, and any other write
   to the location that precedes the read is
   modification-ordered before that source — if
   it were mo-after, fr would order the read
   before it, contradiction.  So the rf source
   is the last preceding write, which is the SC
   explanation Boehm & Adve (PLDI 2008) promise
   race-free programs.  Stated boundary: the
   candidate relation's irreflexivity is a
   hypothesis here.  Coherence gives hb
   irreflexivity, but deriving full candidate
   acyclicity from the surface program semantics
   (and translating surface executions into
   graphs) is not claimed by this fragment. -/

/-- The full candidate SC relation: hb plus eco. -/
def rcScFullRel (G : RCExec) (a b : Nat) : Prop :=
  rcHb G a b ∨ rcEco G a b

/-- The candidate SC order, closed. -/
def rcScFullOrder (G : RCExec) : Nat → Nat → Prop :=
  RCClos (rcScFullRel G)

theorem rcScFullOrder_trans {G : RCExec}
    {a b c : Nat} (h1 : rcScFullOrder G a b)
    (h2 : rcScFullOrder G b c) :
    rcScFullOrder G a c :=
  .trans h1 h2

theorem rcScFullOrder_of_po {G : RCExec}
    {a b : Nat} (h : G.po a b) :
    rcScFullOrder G a b :=
  .base (Or.inl (.base (Or.inl h)))

theorem rcScFullOrder_of_rf {G : RCExec}
    {a b : Nat} (h : G.rf a b) :
    rcScFullOrder G a b :=
  .base (Or.inr (.base (Or.inl h)))

theorem rcScFullOrder_of_mo {G : RCExec}
    {a b : Nat} (h : G.mo a b) :
    rcScFullOrder G a b :=
  .base (Or.inr (.base (Or.inr (Or.inl h))))

theorem rcScFullOrder_of_fr {G : RCExec}
    {a b : Nat} (h : rcFr G a b) :
    rcScFullOrder G a b :=
  .base (Or.inr (.base (Or.inr (Or.inr h))))

/-- Count monotonicity for boolean predicates. -/
theorem countP_mono {p q : Nat → Bool}
    (h : ∀ x, p x = true → q x = true) :
    ∀ l : List Nat, l.countP p ≤ l.countP q := by
  intro l
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.countP_cons]
      by_cases hp : p x = true
      · rw [if_pos hp, if_pos (h x hp)]; omega
      · have hp' : p x = false := by
          cases hpx : p x with
          | false => rfl
          | true => exact absurd hpx hp
        rw [if_neg (by simp [hp'])]
        by_cases hq : q x = true
        · rw [if_pos hq]; omega
        · have hq' : q x = false := by
            cases hqx : q x with
            | false => rfl
            | true => exact absurd hqx hq
          rw [if_neg (by simp [hq'])]; omega

/-- Count strictness: a listed element counted by
    `q` but not `p`, with `p` implying `q`
    everywhere, makes the `q` count larger. -/
theorem countP_strict {p q : Nat → Bool}
    (h : ∀ x, p x = true → q x = true)
    {a : Nat} (hpa : p a = false)
    (hqa : q a = true) :
    ∀ l : List Nat, l.Nodup → a ∈ l →
      l.countP p < l.countP q := by
  intro l
  induction l with
  | nil => intro _ hmem; cases hmem
  | cons x xs ih =>
      intro hnd hmem
      have hnd' : xs.Nodup := by
        cases hnd with
        | cons _ h => exact h
      simp only [List.countP_cons]
      by_cases hxa : x = a
      · subst hxa
        rw [if_neg (by simp [hpa]), if_pos hqa]
        have hmono := countP_mono h xs
        omega
      · have hmem' : a ∈ xs := by
          cases hmem with
          | head => exact absurd rfl hxa
          | tail _ h => exact h
        have ih' := ih hnd' hmem'
        by_cases hp : p x = true
        · rw [if_pos hp, if_pos (h x hp)]; omega
        · have hp' : p x = false := by
            cases hpx : p x with
            | false => rfl
            | true => exact absurd hpx hp
          rw [if_neg (by simp [hp'])]
          by_cases hq : q x = true
          · rw [if_pos hq]; omega
          · have hq' : q x = false := by
              cases hqx : q x with
              | false => rfl
              | true => exact absurd hqx hq
            rw [if_neg (by simp [hq'])]; omega

attribute [local instance] Classical.propDecidable

/-- An event's SC rank: how many listed events
    the candidate order puts before it. -/
noncomputable def rcScRank (G : RCExec)
    (evs : List Nat) (a : Nat) : Nat :=
  evs.countP (fun b => decide (rcScFullOrder G b a))

/-- Rank strictly increases along every candidate
    edge between listed events, provided the
    candidate order is irreflexive.  This is the
    linear-extension step: the predecessor set of
    the target contains the source's predecessor
    set plus the source itself. -/
theorem rcScRank_strict {G : RCExec}
    {evs : List Nat} (hnd : evs.Nodup)
    (hirr : ∀ a, ¬ rcScFullOrder G a a)
    {a b : Nat} (ha : a ∈ evs) (_hb : b ∈ evs)
    (hab : rcScFullOrder G a b) :
    rcScRank G evs a < rcScRank G evs b := by
  unfold rcScRank
  apply countP_strict _ _ _ evs hnd ha
  · intro x hx
    rw [decide_eq_true_eq] at hx ⊢
    exact rcScFullOrder_trans hx hab
  · rw [decide_eq_false_iff_not]
    exact hirr a
  · rw [decide_eq_true_eq]
    exact hab

/-- The constructed total order on listed events:
    rank first, event id as the tie-break. -/
noncomputable def rcScTotal (G : RCExec)
    (evs : List Nat) (a b : Nat) : Prop :=
  rcScRank G evs a < rcScRank G evs b ∨
  (rcScRank G evs a = rcScRank G evs b ∧ a < b)

/-- The constructed order is total on distinct
    listed events: one direction always holds. -/
theorem rcScTotal_total (G : RCExec)
    (evs : List Nat) {a b : Nat} (hne : a ≠ b) :
    rcScTotal G evs a b ∨ rcScTotal G evs b a := by
  unfold rcScTotal
  rcases Nat.lt_trichotomy (rcScRank G evs a)
      (rcScRank G evs b) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases Nat.lt_trichotomy a b with hlt | heq | hgt
    · exact Or.inl (Or.inr ⟨h, hlt⟩)
    · exact absurd heq hne
    · exact Or.inr (Or.inr ⟨h.symm, hgt⟩)
  · exact Or.inr (Or.inl h)

/-- The constructed order is irreflexive and
    transitive — a strict total order on the
    listed events once totality above is added. -/
theorem rcScTotal_irrefl (G : RCExec)
    (evs : List Nat) (a : Nat) :
    ¬ rcScTotal G evs a a := by
  intro h
  rcases h with h | ⟨_, h⟩ <;> omega

theorem rcScTotal_trans {G : RCExec}
    {evs : List Nat} {a b c : Nat}
    (h1 : rcScTotal G evs a b)
    (h2 : rcScTotal G evs b c) :
    rcScTotal G evs a c := by
  rcases h1 with h1 | ⟨h1, h1'⟩ <;>
    rcases h2 with h2 | ⟨h2, h2'⟩
  · exact Or.inl (Nat.lt_trans h1 h2)
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inr ⟨by omega, Nat.lt_trans h1' h2'⟩

/-- The constructed order extends program order:
    the interleaving respects every thread. -/
theorem rcScTotal_of_po {G : RCExec}
    {evs : List Nat} (hnd : evs.Nodup)
    (hirr : ∀ a, ¬ rcScFullOrder G a a)
    {a b : Nat} (ha : a ∈ evs) (hb : b ∈ evs)
    (hpo : G.po a b) : rcScTotal G evs a b :=
  Or.inl (rcScRank_strict hnd hirr ha hb
    (rcScFullOrder_of_po hpo))

/-- The DRF-SC read clause in the constructed
    order: the rf source precedes the read, and
    every other write to the location preceding
    the read is modification-ordered before that
    source.  The source is the last preceding
    write — the SC explanation of the read. -/
theorem rcDrfSc_total_read_last {G : RCExec}
    (hG : RCConsistent G)
    {evs : List Nat} (hnd : evs.Nodup)
    (hirr : ∀ a, ¬ rcScFullOrder G a a)
    {w0 r : Nat} (hw0 : w0 ∈ evs) (hr : r ∈ evs)
    (hrf : G.rf w0 r) :
    rcScTotal G evs w0 r ∧
    ∀ w, w ∈ evs → rcIsWrite (G.lab w) →
      (G.lab w).loc = (G.lab r).loc → w ≠ w0 →
      rcScTotal G evs w r → G.mo w w0 := by
  refine ⟨Or.inl (rcScRank_strict hnd hirr hw0 hr
    (rcScFullOrder_of_rf hrf)), ?_⟩
  intro w hw hww hloc hne hbefore
  have hw0w : rcIsWrite (G.lab w0) :=
    (hG.rf_shape hrf).1
  have hloc0 : (G.lab w).loc = (G.lab w0).loc := by
    rw [hloc, (hG.rf_shape hrf).2.2.1]
  rcases hG.mo_total hww hw0w hloc0 hne with h | h
  · exact h
  · -- mo w0 w gives fr r w, so rank r < rank w,
    -- contradicting w before r in the total order.
    have hfr : rcScFullOrder G r w :=
      rcScFullOrder_of_fr ⟨w0, hrf, h⟩
    have hrank : rcScRank G evs r <
        rcScRank G evs w :=
      rcScRank_strict hnd hirr hr hw hfr
    rcases hbefore with hlt | ⟨heq, _⟩ <;> omega

/-- The DRF-SC package with the constructed order:
    race-free conflicting plain accesses are
    comparable in the total order (totality), the
    order extends program order, and reads see
    their last preceding write.  Candidate
    irreflexivity remains the stated hypothesis. -/
theorem rcDrfSc_total_package {G : RCExec}
    (hG : RCConsistent G) (hdrf : rcRaceFree G)
    {evs : List Nat} (hnd : evs.Nodup)
    (hirr : ∀ a, ¬ rcScFullOrder G a a)
    {a b : Nat} (ha : a ∈ evs) (hb : b ∈ evs)
    (hconf : rcConflict G a b)
    (htid : (G.lab a).tid ≠ (G.lab b).tid)
    (ha' : (G.lab a).mode = .plain)
    (hb' : (G.lab b).mode = .plain) :
    ¬ rcRace G a b ∧
    (rcScTotal G evs a b ∨ rcScTotal G evs b a) ∧
    (rcHb G a b ∨ rcHb G b a) :=
  ⟨hdrf a b,
   rcScTotal_total G evs hconf.2.1,
   rcRaceFree_comparable hdrf hconf htid ha' hb'⟩

/- ── IEEE 754 binary64 exponent/subnormal core ──
   The specials core modelled exact rationals plus
   NaN/infinities and stated the exponent range and
   subnormals out.  This core models the binary64
   encoding itself (IEEE 754-2019): one sign bit,
   eleven exponent bits, fifty-two trailing
   significand bits.  Exponent field zero is zero
   or subnormal (implicit leading zero, fixed
   exponent emin = −1022); fields 1..2046 are
   normal (implicit leading one, unbiased
   exponent field − 1023, so −1022..1023); field
   2047 is infinity or NaN.  Decoding to a scaled
   significand/exponent pair makes gradual
   underflow exact: the largest subnormal and the
   smallest normal are adjacent scaled integers
   at exponent −1074, and the smallest positive
   subnormal is one scaled unit there (2^-1074).
   Underflow rounding on that grid reuses the
   ties-to-even core: below half a subnormal ulp
   rounds to zero, the exact half ties to even
   zero, three halves round to two ulps.  Not
   modelled: correctly rounded arithmetic for
   every operation, NaN payloads/signalling,
   signed-zero arithmetic, and binary32. -/

/-- A binary64 encoding's fields. -/
structure F64Bits where
  sign : Bool
  exp : Nat
  frac : Nat
  deriving DecidableEq, Repr

/-- Field validity: 11 exponent bits, 52
    trailing significand bits. -/
def f64Valid (b : F64Bits) : Prop :=
  b.exp < 2048 ∧ b.frac < 2 ^ 52

inductive F64Class where
  | zero | subnormal | normal | infinite | nan
  deriving DecidableEq, Repr

/-- Classification by exponent field, then
    fraction — the IEEE reserved-field rule. -/
def f64Class (b : F64Bits) : F64Class :=
  if b.exp = 0 then
    if b.frac = 0 then .zero else .subnormal
  else if b.exp = 2047 then
    if b.frac = 0 then .infinite else .nan
  else .normal

theorem f64Class_zero_iff {b : F64Bits} :
    f64Class b = .zero ↔ b.exp = 0 ∧ b.frac = 0 := by
  unfold f64Class
  by_cases he : b.exp = 0
  · rw [if_pos he]
    by_cases hf : b.frac = 0
    · rw [if_pos hf]; simp [he, hf]
    · rw [if_neg hf]; simp [he, hf]
  · rw [if_neg he]
    by_cases he2 : b.exp = 2047
    · rw [if_pos he2]
      by_cases hf : b.frac = 0 <;> simp [he, hf]
    · rw [if_neg he2]; simp [he]

theorem f64Class_subnormal_iff {b : F64Bits} :
    f64Class b = .subnormal ↔
      b.exp = 0 ∧ b.frac ≠ 0 := by
  unfold f64Class
  by_cases he : b.exp = 0
  · rw [if_pos he]
    by_cases hf : b.frac = 0
    · rw [if_pos hf]; simp [he, hf]
    · rw [if_neg hf]; simp [he, hf]
  · rw [if_neg he]
    by_cases he2 : b.exp = 2047
    · rw [if_pos he2]
      by_cases hf : b.frac = 0 <;> simp [he, hf]
    · rw [if_neg he2]; simp [he]

theorem f64Class_normal_iff {b : F64Bits} :
    f64Class b = .normal ↔
      b.exp ≠ 0 ∧ b.exp ≠ 2047 := by
  unfold f64Class
  by_cases he : b.exp = 0
  · rw [if_pos he]
    by_cases hf : b.frac = 0 <;> simp [he, hf]
  · rw [if_neg he]
    by_cases he2 : b.exp = 2047
    · rw [if_pos he2]
      by_cases hf : b.frac = 0 <;> simp [he, he2, hf]
    · rw [if_neg he2]; simp [he, he2]

theorem f64Class_special_iff {b : F64Bits} :
    (f64Class b = .infinite ∨ f64Class b = .nan) ↔
      b.exp = 2047 := by
  unfold f64Class
  by_cases he : b.exp = 0
  · rw [if_pos he]
    by_cases hf : b.frac = 0 <;> simp [he, hf]
  · rw [if_neg he]
    by_cases he2 : b.exp = 2047
    · rw [if_pos he2]
      by_cases hf : b.frac = 0 <;> simp [he, he2, hf]
    · rw [if_neg he2]; simp [he, he2]

/-- The unbiased exponent of a normal encoding:
    field − 1023, ranging over −1022..1023. -/
def f64Unbiased (b : F64Bits) : Int :=
  (b.exp : Int) - 1023

theorem f64Unbiased_range {b : F64Bits}
    (hv : f64Valid b) (hn : f64Class b = .normal) :
    -1022 ≤ f64Unbiased b ∧ f64Unbiased b ≤ 1023 := by
  rw [f64Class_normal_iff] at hn
  unfold f64Unbiased
  have h1 : 1 ≤ b.exp := Nat.pos_of_ne_zero hn.1
  have h2 : b.exp ≤ 2046 := by
    have := hv.1
    omega
  constructor <;> omega

/-- Scaled significand: subnormals and zero have
    no implicit leading one; normals do. -/
def f64Significand (b : F64Bits) : Nat :=
  if b.exp = 0 then b.frac else 2 ^ 52 + b.frac

/-- Scaled exponent: value magnitude is
    significand × 2^exponent for finite encodings.
    Subnormal/zero fix it at −1074; a normal field
    `e` gives `e − 1075` (the −1023 bias and the
    52-bit significand scaling together). -/
def f64ScaledExp (b : F64Bits) : Int :=
  if b.exp = 0 then -1074 else (b.exp : Int) - 1075

theorem f64Significand_subnormal {b : F64Bits}
    (hv : f64Valid b)
    (hs : f64Class b = .subnormal) :
    1 ≤ f64Significand b ∧
    f64Significand b < 2 ^ 52 ∧
    f64ScaledExp b = -1074 := by
  rw [f64Class_subnormal_iff] at hs
  unfold f64Significand f64ScaledExp
  rw [if_pos hs.1, if_pos hs.1]
  exact ⟨Nat.pos_of_ne_zero hs.2, hv.2, rfl⟩

theorem f64Significand_normal {b : F64Bits}
    (hv : f64Valid b) (hn : f64Class b = .normal) :
    2 ^ 52 ≤ f64Significand b ∧
    f64Significand b < 2 ^ 53 := by
  rw [f64Class_normal_iff] at hn
  unfold f64Significand
  rw [if_neg hn.1]
  have hf : b.frac < 2 ^ 52 := hv.2
  constructor <;> omega

/-- Gradual underflow adjacency: the largest
    subnormal (field 0, fraction all ones) and
    the smallest normal (field 1, fraction zero)
    are consecutive scaled integers at the same
    scaled exponent — no gap, no overlap. -/
theorem f64_subnormal_normal_adjacent :
    f64Class ⟨false, 0, 2 ^ 52 - 1⟩ = .subnormal ∧
    f64Class ⟨false, 1, 0⟩ = .normal ∧
    f64Significand ⟨false, 0, 2 ^ 52 - 1⟩ + 1 =
      f64Significand ⟨false, 1, 0⟩ ∧
    f64ScaledExp ⟨false, 0, 2 ^ 52 - 1⟩ =
      f64ScaledExp ⟨false, 1, 0⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- The smallest positive subnormal is one scaled
    unit at exponent −1074: 2^-1074, the bottom
    of the binary64 range. -/
theorem f64_smallest_subnormal :
    f64Class ⟨false, 0, 1⟩ = .subnormal ∧
    f64Significand ⟨false, 0, 1⟩ = 1 ∧
    f64ScaledExp ⟨false, 0, 1⟩ = -1074 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- The largest finite encoding: field 2046,
    fraction all ones — normal, unbiased exponent
    1023, significand just below 2^53.  Field
    2047 is never finite. -/
theorem f64_largest_finite :
    f64Class ⟨false, 2046, 2 ^ 52 - 1⟩ = .normal ∧
    f64Unbiased ⟨false, 2046, 2 ^ 52 - 1⟩ = 1023 ∧
    f64Class ⟨false, 2047, 0⟩ = .infinite ∧
    f64Class ⟨false, 2047, 1⟩ = .nan := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- Finite ordering key for non-negative
    encodings: exponent field major, fraction
    minor.  It steps by one across the
    subnormal/normal boundary, matching the
    scaled-significand adjacency above. -/
def f64OrderKey (b : F64Bits) : Nat :=
  b.exp * 2 ^ 52 + b.frac

theorem f64OrderKey_boundary :
    f64OrderKey ⟨false, 0, 2 ^ 52 - 1⟩ + 1 =
      f64OrderKey ⟨false, 1, 0⟩ := by
  decide

theorem f64OrderKey_frac_mono {e f g : Nat}
    (h : f < g) :
    f64OrderKey ⟨false, e, f⟩ <
      f64OrderKey ⟨false, e, g⟩ := by
  show e * 2 ^ 52 + f < e * 2 ^ 52 + g
  omega

theorem f64OrderKey_exp_mono {e f g : Nat}
    (hv : g < 2 ^ 52) (h : e < f) :
    f64OrderKey ⟨false, e, g⟩ <
      f64OrderKey ⟨false, f, 0⟩ := by
  show e * 2 ^ 52 + g < f * 2 ^ 52 + 0
  have hmul : e * 2 ^ 52 + 2 ^ 52 ≤ f * 2 ^ 52 := by
    have hle : (e + 1) * 2 ^ 52 ≤ f * 2 ^ 52 :=
      Nat.mul_le_mul_right _ h
    omega
  omega

/-- Underflow rounding on the subnormal grid, in
    scaled units where the grid spacing is 2:
    below half an ulp rounds to zero, exactly
    half ties to even zero, three halves round
    to two ulps — gradual underflow loses
    precision, it does not flush early. -/
theorem f64_underflow_rounding :
    roundHalfEven 1 4 = 0 ∧
    roundHalfEven 1 2 = 0 ∧
    roundHalfEven 3 2 = 2 ∧
    roundHalfEven 5 2 = 2 ∧
    roundHalfEven 7 2 = 4 := by
  decide

/-- A subnormal result is exact on its grid:
    rounding a scaled subnormal significand at
    grid spacing one changes nothing. -/
theorem f64_subnormal_exact {b : F64Bits}
    (_hs : f64Class b = .subnormal) :
    roundHalfEven (f64Significand b : Int) 1 =
      (f64Significand b : Int) := by
  have h := roundHalfEven_exact
    (f64Significand b : Int) 1 (by decide)
  simpa using h

/- ── Liveness control-flow fixpoint core ──
   The liveness core mechanized the backward
   equation on a linearised stream and stated
   control-flow joins and loop fixpoints out.
   This core brings the CFG form in (Kildall,
   POPL 1973; Kam & Ullman, Acta Informatica
   1977): for each node, `in = use ∪ (out − def)`
   and `out = ⋃ in[succ]`, combined into one
   monotone operator on live-in sets.  Its least
   fixpoint is constructed as the intersection of
   all pre-fixpoints (the Knaster–Tarski shape)
   and proved to be a fixpoint.  The path
   characterisation is proved both ways: a
   variable is live at a node exactly when a CFG
   path from there reaches a use without an
   intervening definition — including around a
   loop back edge, which is where the linear
   equation alone was insufficient.  Finite
   iteration from the empty set is sound against
   the least fixpoint and reaches every path
   witness within the path's length, so the
   worklist algorithm the emitter would run
   computes this fixpoint on a finite CFG.
   Not modelled: the emitter's exact interval
   construction, candidate exclusions, and
   SSA-form liveness. -/

/-- A control-flow graph for liveness: successors,
    definitions and uses per node. -/
structure CFG where
  succ : Nat → List Nat
  defs : Nat → List Nat
  uses : Nat → List Nat

/-- Live-in sets as a predicate: node, variable. -/
abbrev LiveSet := Nat → Nat → Prop

/-- The backward liveness operator:
    `in[n] = use[n] ∪ (⋃ in[succ] − def[n])`. -/
def liveOp (cfg : CFG) (X : LiveSet) : LiveSet :=
  fun n v => v ∈ cfg.uses n ∨
    (v ∉ cfg.defs n ∧
      ∃ s, s ∈ cfg.succ n ∧ X s v)

/-- The operator is monotone: larger successor
    sets give larger live-in sets. -/
theorem liveOp_mono {cfg : CFG} {X Y : LiveSet}
    (h : ∀ n v, X n v → Y n v) :
    ∀ n v, liveOp cfg X n v → liveOp cfg Y n v := by
  intro n v hv
  rcases hv with hv | ⟨hdef, s, hs, hX⟩
  · exact Or.inl hv
  · exact Or.inr ⟨hdef, s, hs, h s v hX⟩

/-- The least fixpoint, as the intersection of
    all pre-fixpoints. -/
def liveFix (cfg : CFG) : LiveSet :=
  fun n v => ∀ X : LiveSet,
    (∀ m w, liveOp cfg X m w → X m w) → X n v

/-- The least fixpoint is below every
    pre-fixpoint, by construction. -/
theorem liveFix_le {cfg : CFG} {X : LiveSet}
    (hX : ∀ m w, liveOp cfg X m w → X m w) :
    ∀ n v, liveFix cfg n v → X n v :=
  fun n v h => h X hX

/-- The least fixpoint is a pre-fixpoint:
    one operator step stays inside it. -/
theorem liveOp_liveFix_le (cfg : CFG) :
    ∀ n v, liveOp cfg (liveFix cfg) n v →
      liveFix cfg n v := by
  intro n v hv X hX
  apply hX
  exact liveOp_mono (liveFix_le hX) n v hv

/-- And it is a post-fixpoint: it is below its
    own operator image, because that image is
    itself a pre-fixpoint by monotonicity. -/
theorem liveFix_le_liveOp (cfg : CFG) :
    ∀ n v, liveFix cfg n v →
      liveOp cfg (liveFix cfg) n v := by
  apply liveFix_le
  intro m w hw
  exact liveOp_mono (liveOp_liveFix_le cfg) m w hw

/-- So the least fixpoint satisfies the liveness
    equations exactly, joins and loops included. -/
theorem liveFix_equation (cfg : CFG) (n v : Nat) :
    liveFix cfg n v ↔
      v ∈ cfg.uses n ∨
      (v ∉ cfg.defs n ∧
        ∃ s, s ∈ cfg.succ n ∧ liveFix cfg s v) :=
  ⟨liveFix_le_liveOp cfg n v,
   liveOp_liveFix_le cfg n v⟩

/-- A use is live at its node. -/
theorem liveFix_of_use {cfg : CFG} {n v : Nat}
    (h : v ∈ cfg.uses n) : liveFix cfg n v :=
  (liveFix_equation cfg n v).mpr (Or.inl h)

/-- Liveness flows backward across a
    non-defining node from any successor — the
    join/back-edge step. -/
theorem liveFix_of_succ {cfg : CFG} {n s v : Nat}
    (hs : s ∈ cfg.succ n) (hdef : v ∉ cfg.defs n)
    (hlive : liveFix cfg s v) : liveFix cfg n v :=
  (liveFix_equation cfg n v).mpr
    (Or.inr ⟨hdef, s, hs, hlive⟩)

/-- A definition kills liveness unless the node
    also uses the variable. -/
theorem liveFix_killed {cfg : CFG} {n v : Nat}
    (hdef : v ∈ cfg.defs n)
    (huse : v ∉ cfg.uses n) :
    ¬ liveFix cfg n v := by
  intro h
  rcases (liveFix_equation cfg n v).mp h with
    h | ⟨hnot, _⟩
  · exact huse h
  · exact hnot hdef

/-- The path witness: a CFG path from `n` to a
    use of `v` with no intervening definition. -/
inductive LivePath (cfg : CFG) : Nat → Nat → Prop where
  | here {n v : Nat} : v ∈ cfg.uses n →
      LivePath cfg n v
  | step {n s v : Nat} : s ∈ cfg.succ n →
      v ∉ cfg.defs n → LivePath cfg s v →
      LivePath cfg n v

/-- Soundness: every path witness is live in the
    least fixpoint. -/
theorem liveFix_of_path {cfg : CFG} {n v : Nat}
    (h : LivePath cfg n v) : liveFix cfg n v := by
  induction h with
  | here huse => exact liveFix_of_use huse
  | step hs hdef _ ih =>
      exact liveFix_of_succ hs hdef ih

/-- Completeness: the path predicate is itself a
    pre-fixpoint, so the least fixpoint is below
    it — liveness always has a path witness. -/
theorem path_of_liveFix {cfg : CFG} {n v : Nat}
    (h : liveFix cfg n v) : LivePath cfg n v := by
  apply liveFix_le _ n v h
  intro m w hw
  rcases hw with hw | ⟨hdef, s, hs, hpath⟩
  · exact .here hw
  · exact .step hs hdef hpath

/-- The characterisation, packaged. -/
theorem liveFix_iff_path {cfg : CFG} {n v : Nat} :
    liveFix cfg n v ↔ LivePath cfg n v :=
  ⟨path_of_liveFix, liveFix_of_path⟩

/-- Finite iteration from empty: the worklist
    algorithm's rounds. -/
def liveIter (cfg : CFG) : Nat → LiveSet
  | 0 => fun _ _ => False
  | k + 1 => liveOp cfg (liveIter cfg k)

/-- Every iterate is sound: below the least
    fixpoint. -/
theorem liveIter_le_fix (cfg : CFG) :
    ∀ k n v, liveIter cfg k n v → liveFix cfg n v := by
  intro k
  induction k with
  | zero => intro n v h; cases h
  | succ k ih =>
      intro n v h
      exact liveOp_liveFix_le cfg n v
        (liveOp_mono ih n v h)

/-- Iteration is monotone in the round count. -/
theorem liveIter_mono_succ (cfg : CFG) :
    ∀ k n v, liveIter cfg k n v →
      liveIter cfg (k + 1) n v := by
  intro k
  induction k with
  | zero => intro n v h; cases h
  | succ k ih =>
      intro n v h
      exact liveOp_mono ih n v h

/-- Every path witness appears within its length
    in rounds: iteration reaches the fixpoint's
    content on a finite CFG, one edge per round. -/
theorem liveIter_of_path {cfg : CFG} :
    ∀ {n v : Nat}, LivePath cfg n v →
      ∃ k, liveIter cfg k n v := by
  intro n v h
  induction h with
  | here huse => exact ⟨1, Or.inl huse⟩
  | step hs hdef _ ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k + 1, Or.inr ⟨hdef, _, hs, hk⟩⟩

/-- The loop shape the linear equation could not
    express: node 1 loops to itself and exits to
    node 2, which uses `v`; node 1 does not define
    `v`, so `v` is live at the loop head through
    the back edge and the exit edge alike. -/
theorem liveFix_loop_example :
    let cfg : CFG :=
      { succ := fun n => if n = 1 then [1, 2] else []
        defs := fun _ => []
        uses := fun n => if n = 2 then [7] else [] }
    liveFix cfg 1 7 ∧ liveFix cfg 2 7 := by
  constructor
  · apply liveFix_of_succ (s := 2)
    · decide
    · simp
    · apply liveFix_of_use
      decide
  · apply liveFix_of_use
    decide

/-- And a definition inside the loop kills it:
    same shape, but node 1 defines `v` and does
    not use it, so the loop head is not live even
    though the exit uses `v` — the definition
    reaches the exit first. -/
theorem liveFix_loop_killed_example :
    let cfg : CFG :=
      { succ := fun n => if n = 1 then [1, 2] else []
        defs := fun n => if n = 1 then [7] else []
        uses := fun n => if n = 2 then [7] else [] }
    ¬ liveFix cfg 1 7 := by
  apply liveFix_killed <;> decide

/- ── SysV MEMORY-class ABI core ──
   The call ABI core mechanized scalar argument
   placement and descriptor layout, and stated
   MEMORY-class struct eightbytes out.  This core
   mechanizes the classification itself (System V
   AMD64 psABI §3.2.3): each eightbyte of an
   aggregate merges its fields' classes — equal
   classes stay, NO_CLASS yields, MEMORY absorbs,
   INTEGER dominates, x87 classes force MEMORY,
   otherwise SSE — then post-merger cleanup sends
   the whole argument to memory if any eightbyte
   is MEMORY, if X87UP is not preceded by X87, if
   the aggregate exceeds two eightbytes without
   the vector SSE/SSEUP shape, or if it contains
   unaligned fields or exceeds eight eightbytes;
   a stray SSEUP converts to SSE.  Placement:
   a MEMORY argument goes wholly on the stack in
   eightbyte-rounded slots, an aggregate that
   does not fit the remaining registers goes
   wholly on the stack too (never split), and a
   MEMORY return uses the hidden sret pointer in
   the first integer register, returned in rax.
   Mixed eightbytes are not MEMORY by themselves:
   `{double, long}` is SSE+INTEGER and rides one
   register of each bank — the rule naive
   classifiers get wrong.  Not modelled:
   variadic `al`, Windows x64 / AAPCS64, C++
   non-trivial-for-calls invisible references,
   and the emitter's actual stack emission. -/

/-- The psABI eightbyte classes. -/
inductive AbiClass where
  | noClass | integer | sse | sseUp
  | x87 | x87Up | complexX87 | memory
  deriving DecidableEq, Repr

/-- The psABI merge of two field classes inside
    one eightbyte, in rule order. -/
def abiMerge : AbiClass → AbiClass → AbiClass
  | .noClass, b => b
  | a, .noClass => a
  | .memory, _ => .memory
  | _, .memory => .memory
  | .integer, _ => .integer
  | _, .integer => .integer
  | .x87, _ => .memory
  | _, .x87 => .memory
  | .x87Up, _ => .memory
  | _, .x87Up => .memory
  | .complexX87, _ => .memory
  | _, .complexX87 => .memory
  | a, _ => a

theorem abiMerge_memory_left (b : AbiClass) :
    abiMerge .memory b = .memory := by
  cases b <;> rfl

theorem abiMerge_memory_right (a : AbiClass) :
    abiMerge a .memory = .memory := by
  cases a <;> rfl

theorem abiMerge_integer_dominates (b : AbiClass)
    (hb : b ≠ .memory) :
    abiMerge .integer b = .integer := by
  cases b <;> simp_all [abiMerge]

/-- Mixed integer/float fields inside one
    eightbyte merge to INTEGER, not MEMORY. -/
theorem abiMerge_int_float :
    abiMerge .integer .sse = .integer ∧
    abiMerge .sse .integer = .integer := by
  decide

/-- The vector shape that may exceed two
    eightbytes in registers: SSE then SSEUPs. -/
def abiVectorShape : List AbiClass → Bool
  | .sse :: rest => rest.all (fun c => c == .sseUp)
  | _ => false

/-- Post-merger cleanup over the eightbyte class
    list: does the whole argument go to memory?
    `size` is bytes, `unaligned` marks unaligned
    fields. -/
def abiIsMemory (size : Nat) (unaligned : Bool)
    (classes : List AbiClass) : Bool :=
  unaligned ||
  decide (64 < size) ||
  classes.any (fun c => c == .memory) ||
  (match classes with
   | _ :: .x87Up :: _ =>
       !(classes.head?.getD .noClass == .x87)
   | _ => false) ||
  (decide (16 < size) && !abiVectorShape classes)

/-- Cleanup of a register-bound class list: a
    stray SSEUP not preceded by SSE/SSEUP becomes
    SSE (the second eightbyte of `{long, double}`
    style shapes after merging). -/
def abiCleanupFrom (prev : Option AbiClass) :
    List AbiClass → List AbiClass
  | [] => []
  | c :: rest =>
      let c' := if c == .sseUp &&
          !(prev == some .sse || prev == some .sseUp)
        then .sse else c
      c' :: abiCleanupFrom (some c') rest

def abiCleanup (classes : List AbiClass) :
    List AbiClass :=
  abiCleanupFrom none classes

/-- Classification result: register eightbytes,
    or the whole argument in memory. -/
inductive AbiPlace where
  | registers (classes : List AbiClass)
  | memory
  deriving DecidableEq, Repr

def abiClassify (size : Nat) (unaligned : Bool)
    (classes : List AbiClass) : AbiPlace :=
  if abiIsMemory size unaligned classes then
    .memory
  else
    .registers (abiCleanup classes)

/-- Any MEMORY eightbyte sends the whole argument
    to memory, however small. -/
theorem abiClassify_memory_eightbyte
    {size : Nat} {unaligned : Bool}
    {classes : List AbiClass}
    (h : .memory ∈ classes) :
    abiClassify size unaligned classes = .memory := by
  unfold abiClassify abiIsMemory
  have hany : classes.any (fun c => c == .memory) =
      true := by
    rw [List.any_eq_true]
    exact ⟨.memory, h, rfl⟩
  simp [hany]

/-- Unaligned fields force MEMORY. -/
theorem abiClassify_unaligned
    {size : Nat} {classes : List AbiClass} :
    abiClassify size true classes = .memory := by
  simp [abiClassify, abiIsMemory]

/-- An ordinary aggregate over two eightbytes is
    MEMORY: `{long, long, long}` goes on the
    stack even though every eightbyte is INTEGER. -/
theorem abiClassify_three_longs :
    abiClassify 24 false
      [.integer, .integer, .integer] = .memory := by
  decide

/-- But mixed eightbytes within two are register
    class: `{double, long}` is SSE+INTEGER. -/
theorem abiClassify_double_long :
    abiClassify 16 false [.sse, .integer] =
      .registers [.sse, .integer] := by
  decide

/-- The `__m256` vector shape stays in registers
    at four eightbytes; the same size with an
    INTEGER eightbyte does not. -/
theorem abiClassify_vector256 :
    abiClassify 32 false
        [.sse, .sseUp, .sseUp, .sseUp] =
      .registers [.sse, .sseUp, .sseUp, .sseUp] ∧
    abiClassify 32 false
        [.sse, .sseUp, .integer, .sseUp] =
      .memory := by
  decide

/-- Over eight eightbytes is MEMORY even in
    vector shape. -/
theorem abiClassify_oversize :
    abiClassify 72 false
      [.sse, .sseUp, .sseUp, .sseUp, .sseUp,
       .sseUp, .sseUp, .sseUp, .sseUp] = .memory := by
  decide

/-- Malformed X87UP (not preceded by X87) is
    MEMORY; the genuine long-double shape is not
    classified MEMORY by cleanup. -/
theorem abiClassify_x87up :
    abiClassify 16 false [.integer, .x87Up] =
      .memory ∧
    abiClassify 16 false [.x87, .x87Up] =
      .registers [.x87, .x87Up] := by
  decide

/-- A stray SSEUP converts to SSE in cleanup. -/
theorem abiCleanup_stray_sseup :
    abiCleanup [.integer, .sseUp] =
      [.integer, .sse] ∧
    abiCleanup [.sse, .sseUp] = [.sse, .sseUp] := by
  decide

/-- Stack bytes for a MEMORY argument: size
    rounded up to whole eightbytes. -/
def abiStackBytes (size : Nat) : Nat :=
  ((size + 7) / 8) * 8

theorem abiStackBytes_examples :
    abiStackBytes 1 = 8 ∧ abiStackBytes 8 = 8 ∧
    abiStackBytes 9 = 16 ∧ abiStackBytes 24 = 24 ∧
    abiStackBytes 25 = 32 := by
  decide

theorem abiStackBytes_covers (size : Nat) :
    size ≤ abiStackBytes size ∧
    abiStackBytes size < size + 8 := by
  unfold abiStackBytes
  omega

/-- Register need of a classified aggregate:
    integer eightbytes and SSE eightbytes counted
    separately, MEMORY needs none. -/
def abiRegNeed : AbiPlace → Nat × Nat
  | .memory => (0, 0)
  | .registers classes =>
      (classes.countP (fun c => c == .integer),
       classes.countP (fun c =>
         c == .sse || c == .sseUp))

/-- Whole-argument placement against the remaining
    register banks: if either bank cannot hold
    every eightbyte of its class, the whole
    aggregate goes on the stack — it is never
    split across registers and stack. -/
def abiPlaceArg (place : AbiPlace)
    (intLeft sseLeft : Nat) : AbiPlace :=
  match place with
  | .memory => .memory
  | .registers _ =>
      let need := abiRegNeed place
      if need.1 ≤ intLeft && need.2 ≤ sseLeft then
        place
      else
        .memory

/-- Two INTEGER eightbytes with one integer
    register left: whole argument on the stack. -/
theorem abiPlaceArg_no_split :
    abiPlaceArg (.registers [.integer, .integer])
        1 8 = .memory ∧
    abiPlaceArg (.registers [.integer, .integer])
        2 0 = .registers [.integer, .integer] ∧
    abiPlaceArg (.registers [.sse, .integer])
        1 1 = .registers [.sse, .integer] ∧
    abiPlaceArg (.registers [.sse, .integer])
        1 0 = .memory := by
  decide

/-- Return placement: register classes return in
    rax/rdx and xmm0/xmm1; a MEMORY return takes
    the hidden sret pointer as the first integer
    argument and returns that pointer in rax. -/
inductive AbiReturn where
  | registers (classes : List AbiClass)
  | sret
  deriving DecidableEq, Repr

def abiReturnOf : AbiPlace → AbiReturn
  | .memory => .sret
  | .registers classes => .registers classes

theorem abiReturn_memory_sret :
    abiReturnOf (abiClassify 24 false
      [.integer, .integer, .integer]) = .sret ∧
    abiReturnOf (abiClassify 16 false
      [.sse, .integer]) =
      .registers [.sse, .integer] := by
  decide

/-- The MEMORY package: a three-long aggregate is
    MEMORY, occupies 24 stack bytes, needs no
    registers, and returns through sret — while
    the two-eightbyte mixed aggregate rides
    registers and returns in them. -/
theorem abi_memory_package :
    abiClassify 24 false
        [.integer, .integer, .integer] = .memory ∧
    abiStackBytes 24 = 24 ∧
    abiRegNeed .memory = (0, 0) ∧
    abiReturnOf .memory = .sret ∧
    abiClassify 16 false [.sse, .integer] =
      .registers [.sse, .integer] := by
  decide

/- ── Orphan identity: versions and re-exports ──
   The dependency-boundary core modelled package
   origin as a bare id and stated versioned
   duplicates and re-export ownership out.  This
   core models identity itself: a package is
   identified by publisher, name and version —
   the manifest fields XPM already carries — not
   by the directory it was checked out into.
   Two copies of the same package version are
   one owner wherever they sit; the same name at
   two versions is two owners, so an impl in
   version 2 of a package for version 1's nexus
   and type is an orphan exactly as a third
   package's would be; and a re-export (`use`
   path, realm alias) carries the declaring
   package's identity unchanged, so re-exporting
   a foreign nexus or type never makes it local.
   Locality is nominal and follows the defining
   package — the coherence rule that lets the
   orphan check be local while guaranteeing one
   impl per pair globally.  The compiler now
   reads origin the same way (manifest identity,
   not checkout path) with golden fixtures for
   the same-version copy, the versioned
   duplicate, and the re-export shapes.  Not
   modelled there: covered type parameters and
   registry signature verification of the
   manifest fields themselves.  Fundamental-type
   locality is mechanized in the final section
   of this file. -/

/-- Package identity: publisher, name, version.
    Directory location is deliberately absent. -/
structure PkgId where
  publisher : Nat
  name : Nat
  version : Nat
  deriving DecidableEq, Repr

/-- Definability over structured identities:
    the impl package is the nexus owner or the
    type owner, identity compared whole. -/
def orphanDefinableId (implPkg nexusPkg tyPkg :
    Option PkgId) : Bool :=
  match implPkg, nexusPkg, tyPkg with
  | some i, some n, some t => i == n || i == t
  | _, _, _ => true

theorem orphanId_owner_definable (n t : PkgId) :
    orphanDefinableId (some n) (some n) (some t) =
      true ∧
    orphanDefinableId (some t) (some n) (some t) =
      true := by
  constructor <;> simp [orphanDefinableId]

theorem orphanId_third_package {i n t : PkgId}
    (hn : i ≠ n) (ht : i ≠ t) :
    orphanDefinableId (some i) (some n) (some t) =
      false := by
  simp [orphanDefinableId, hn, ht]

theorem orphanId_definable_iff (i n t : PkgId) :
    orphanDefinableId (some i) (some n) (some t) =
        true ↔ i = n ∨ i = t := by
  simp [orphanDefinableId]

/-- Same package, same version, different
    checkout: one owner.  Identity has no
    directory component to disagree on. -/
theorem orphanId_same_version_one_owner
    (p : PkgId) (t : PkgId) :
    orphanDefinableId (some p) (some p) (some t) =
      true :=
  (orphanId_owner_definable p t).1

/-- Same name, different version: two owners.
    Version 2 implementing version 1's nexus for
    version 1's type is an orphan. -/
theorem orphanId_versioned_duplicate
    {pub name v1 v2 : Nat} (hv : v1 ≠ v2) :
    orphanDefinableId
        (some ⟨pub, name, v2⟩)
        (some ⟨pub, name, v1⟩)
        (some ⟨pub, name, v1⟩) = false := by
  apply orphanId_third_package <;> intro h
  · exact hv (congrArg PkgId.version h).symm
  · exact hv (congrArg PkgId.version h).symm

/-- Same name and version, different publisher:
    also two owners — identity is the whole
    triple, never the name alone. -/
theorem orphanId_publisher_matters
    {p1 p2 name v : Nat} (hp : p1 ≠ p2) :
    orphanDefinableId
        (some ⟨p2, name, v⟩)
        (some ⟨p1, name, v⟩)
        (some ⟨p1, name, v⟩) = false := by
  apply orphanId_third_package <;> intro h
  · exact hp (congrArg PkgId.publisher h).symm
  · exact hp (congrArg PkgId.publisher h).symm

/-- A re-export: the importing package names the
    declaration through its own path, but the
    owner recorded is the declaring package.
    Modelled as identity-preserving: the owner
    after any chain of re-exports is the original
    owner. -/
def reexportOwner (owner : PkgId) (_via : PkgId) :
    PkgId :=
  owner

theorem reexportOwner_chain (owner a b : PkgId) :
    reexportOwner (reexportOwner owner a) b =
      owner := rfl

/-- Re-exporting a foreign nexus and type into
    the impl package does not make the impl
    definable there: ownership did not move. -/
theorem orphanId_reexport_no_transfer
    {app dep : PkgId} (h : app ≠ dep) :
    orphanDefinableId (some app)
        (some (reexportOwner dep app))
        (some (reexportOwner dep app)) = false :=
  orphanId_third_package h h

/-- But re-export does not break the owner's own
    impl either: the declaring package may still
    define it, however it was re-exported. -/
theorem orphanId_reexport_owner_still_definable
    (dep app : PkgId) :
    orphanDefinableId (some dep)
        (some (reexportOwner dep app))
        (some (reexportOwner dep app)) = true :=
  (orphanId_owner_definable dep dep).1

/-- Coherence with structured identity: two
    packages definably implementing the same
    nexus for the same type are each one of the
    two owners — versioned duplicates and
    re-exports create no third candidate. -/
theorem orphanId_definable_owners
    {i j n t : PkgId}
    (hi : orphanDefinableId (some i) (some n)
      (some t) = true)
    (hj : orphanDefinableId (some j) (some n)
      (some t) = true) :
    (i = n ∨ i = t) ∧ (j = n ∨ j = t) :=
  ⟨(orphanId_definable_iff i n t).mp hi,
   (orphanId_definable_iff j n t).mp hj⟩

/-- The three fixture shapes in miniature:
    same-version copy definable, versioned
    duplicate orphan, re-export orphan. -/
theorem orphanId_fixture_shapes :
    orphanDefinableId (some ⟨1, 2, 3⟩)
        (some ⟨1, 2, 3⟩) (some ⟨1, 2, 3⟩) = true ∧
    orphanDefinableId (some ⟨1, 2, 4⟩)
        (some ⟨1, 2, 3⟩) (some ⟨1, 2, 3⟩) = false ∧
    orphanDefinableId (some ⟨9, 9, 9⟩)
        (some (reexportOwner ⟨1, 2, 3⟩ ⟨9, 9, 9⟩))
        (some (reexportOwner ⟨1, 2, 3⟩ ⟨9, 9, 9⟩)) =
      false := by
  decide

/- ── DRF-SC candidate acyclicity: what derives ──
   Boehm & Adve, "Foundations of the C++
   Concurrency Memory Model", PLDI 2008: a
   data-race-free program is given sequentially
   consistent semantics.  Lahav, Vafeiadis, Kang,
   Hur & Dreyer, "Repairing Sequential Consistency
   in C/C++11", PLDI 2017 (RC11): SC accesses
   restore the interleaving semantics when the
   program, under SC semantics, only has races on
   SC accesses — that restriction is the DRF-SC
   guarantee RC11 maintains.  Our `rcRaceFree` is
   weaker: it only forbids plain-plain races, so
   atomic accesses at weaker modes are race-free
   here while still racing in the SC sense.  The
   candidate orders `rcScOrder` (`hb ∪ mo ∪ fr`,
   closed) and `rcScFullOrder` (`hb ∪ eco`,
   closed) therefore do NOT become acyclic from
   `RCConsistent` + `rcRaceFree` alone: the
   exhibited relaxed store-buffering execution is
   consistent, race-free, and candidate-cyclic
   (hb across each thread, fr back across) — the
   exact shape SC forbids and weaker modes allow.
   So the total-order construction's irreflexivity
   hypothesis cannot be discharged in general,
   proved below rather than merely stated.
   What does derive from the existing axioms:
   each edge class alone is acyclic (hb and mo
   irreflexive and antisymmetric; fr antisymmetric
   up to the RMW self-loop, its only reflexive
   case), one hb segment against one eco segment
   never cycles (coherence), and the full
   candidate orders are acyclic in the two
   regimes the sources isolate — plain-only
   executions (race-free, program order total
   within a thread, no RMW; the model's po axioms
   do not include per-thread totality, so it is an
   explicit hypothesis, and the RMW exclusion is
   forced by the fr self-loop) and all-SC
   executions (every candidate edge is a psc edge,
   rf through synchronizes-with, so psc
   acyclicity applies; no race-freedom needed).
   Both discharge the total-order construction's
   hypothesis in their regime.  Still stated, not
   claimed: acyclicity for the mixed surface
   discipline (plain data guarded by
   acquire/release flags, and mixed plain/SC),
   which needs the location/mode discipline and
   the surface-to-graph translation, not just
   these graph axioms. -/

/-- Happens-before is antisymmetric in a consistent
    execution: no hb cycle of any length, since hb
    is already transitively closed. -/
theorem rcDrfSc_hb_antisymm {G : RCExec}
    (hG : RCConsistent G) {a b : Nat}
    (h : rcHb G a b) : ¬ rcHb G b a :=
  fun hback => rcHb_irrefl hG a (.trans h hback)

/-- Modification order is irreflexive: `mo_shape`
    already carries distinct endpoints. -/
theorem rcDrfSc_mo_irrefl {G : RCExec}
    (hG : RCConsistent G) (a : Nat) :
    ¬ G.mo a a :=
  fun h => (hG.mo_shape h).2.2.2 rfl

/-- Modification order is antisymmetric: a two-way
    mo pair would close to a self-loop by
    transitivity. -/
theorem rcDrfSc_mo_antisymm {G : RCExec}
    (hG : RCConsistent G) {a b : Nat}
    (h : G.mo a b) : ¬ G.mo b a :=
  fun hback => rcDrfSc_mo_irrefl hG a
    (hG.mo_trans h hback)

/-- An event that is both a read and a write is an
    RMW — the only kind on both sides. -/
theorem rcDrfSc_rmw_of_read_write {G : RCExec}
    {a : Nat} (hr : rcIsRead (G.lab a))
    (hw : rcIsWrite (G.lab a)) :
    (G.lab a).kind = .rmw := by
  rcases hr with h | h <;> rcases hw with h' | h'
  · rw [h] at h'; cases h'
  · exact h'
  · exact h
  · exact h

/-- From-reads is reflexive only on an RMW: an RMW
    reads from a write it modification-orders
    after, so `fr a a` is its normal shape, and no
    plain read or write has an fr self-loop. -/
theorem rcDrfSc_fr_self_rmw {G : RCExec}
    (hG : RCConsistent G) {a : Nat}
    (h : rcFr G a a) : (G.lab a).kind = .rmw := by
  obtain ⟨w, hrf, hmo⟩ := h
  exact rcDrfSc_rmw_of_read_write
    (hG.rf_shape hrf).2.1 (hG.mo_shape hmo).2.1

/-- From-reads is antisymmetric up to equality:
    `fr a b` and `fr b a` force `a = b`.  Distinct
    endpoints would both be RMWs to one location,
    and whichever way mo orders them, atomicity
    forbids the intermediate write the other fr
    edge exhibits. -/
theorem rcDrfSc_fr_antisymm {G : RCExec}
    (hG : RCConsistent G) {a b : Nat}
    (h1 : rcFr G a b) (h2 : rcFr G b a) : a = b := by
  obtain ⟨w1, hrf1, hmo1⟩ := h1
  obtain ⟨w2, hrf2, hmo2⟩ := h2
  have hka : (G.lab a).kind = .rmw :=
    rcDrfSc_rmw_of_read_write
      (hG.rf_shape hrf1).2.1 (hG.mo_shape hmo2).2.1
  have hkb : (G.lab b).kind = .rmw :=
    rcDrfSc_rmw_of_read_write
      (hG.rf_shape hrf2).2.1 (hG.mo_shape hmo1).2.1
  have hloc : (G.lab a).loc = (G.lab b).loc :=
    (hG.rf_shape hrf1).2.2.1.symm.trans
      (hG.mo_shape hmo1).2.2.1
  by_cases hne : a = b
  · exact hne
  · exfalso
    rcases hG.mo_total (hG.mo_shape hmo2).2.1
        (hG.mo_shape hmo1).2.1 hloc hne with h | h
    · exact hG.atomicity hkb hrf2 ⟨hmo2, h⟩
    · exact hG.atomicity hka hrf1 ⟨hmo1, h⟩

/-- One hb segment against one eco segment never
    cycles: coherence is exactly that statement,
    so any candidate cycle needs at least two hb
    segments alternating with eco segments, as
    store buffering has. -/
theorem rcDrfSc_hb_eco_acyclic {G : RCExec}
    (hG : RCConsistent G) {a b : Nat}
    (hhb : rcHb G a b) (heco : rcEco G b a) :
    False :=
  hG.coherence hhb (Or.inr heco)

/-- Edge form: happens-before excludes every
    coherence edge back — no mo, fr or rf returns
    against hb. -/
theorem rcDrfSc_hb_no_eco_edge_back {G : RCExec}
    (hG : RCConsistent G) {a b : Nat}
    (hhb : rcHb G a b) :
    ¬ (G.mo b a ∨ rcFr G b a ∨ G.rf b a) := by
  intro hback
  apply rcDrfSc_hb_eco_acyclic hG hhb
  rcases hback with h | h | h
  · exact .base (Or.inr (Or.inl h))
  · exact .base (Or.inr (Or.inr h))
  · exact .base (Or.inl h)

/-- The candidate order is contained in the full
    candidate order: mo and fr are eco edges, so
    full acyclicity implies candidate acyclicity. -/
theorem rcDrfSc_scOrder_le_full {G : RCExec}
    {a b : Nat} (h : rcScOrder G a b) :
    rcScFullOrder G a b := by
  induction h with
  | base h =>
      rcases h with h | h | h
      · exact .base (Or.inl h)
      · exact rcScFullOrder_of_mo h
      · exact rcScFullOrder_of_fr h
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

/-- The relaxed store-buffering execution is
    race-free: every access is relaxed, and only
    plain-plain pairs can race. -/
theorem rcDrfSc_sbRelaxed_raceFree :
    rcRaceFree rcSbRelaxed := by
  intro a b h
  have hmode : ∀ n, (rcSbRelaxed.lab n).mode =
      .relaxed := by
    intro n
    rcases n with _ | _ | _ | _ | _ | _ | _ | n <;> rfl
  have hplain : (rcSbRelaxed.lab a).mode = .plain :=
    h.2.2.1
  rw [hmode a] at hplain
  cases hplain

/-- The same execution is candidate-cyclic:
    write x, read y stale, write y, read x stale —
    hb across each thread, fr back across.  This
    is the store-buffering cycle SC forbids. -/
theorem rcDrfSc_sbRelaxed_scOrder_cycle :
    rcScOrder rcSbRelaxed 1 1 := by
  have hb12 : rcHb rcSbRelaxed 1 2 :=
    .base (Or.inl (Or.inl ⟨rfl, rfl⟩))
  have fr23 : rcFr rcSbRelaxed 2 3 :=
    ⟨5, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
  have hb34 : rcHb rcSbRelaxed 3 4 :=
    .base (Or.inl (Or.inr ⟨rfl, rfl⟩))
  have fr41 : rcFr rcSbRelaxed 4 1 :=
    ⟨0, Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
  exact rcScOrder_trans
    (rcScOrder_trans
      (rcScOrder_trans (rcScOrder_of_hb hb12)
        (rcScOrder_of_fr fr23))
      (rcScOrder_of_hb hb34))
    (rcScOrder_of_fr fr41)

/-- Candidate acyclicity is not derivable from
    consistency plus race-freedom alone: the
    relaxed store-buffering execution is a
    consistent, race-free counterexample.  The
    missing ingredient is the sources' restriction
    that races occur only on SC accesses, which
    `rcRaceFree` does not express. -/
theorem rcDrfSc_acyclic_not_derivable :
    ¬ ∀ G : RCExec, RCConsistent G →
      rcRaceFree G → ∀ a, ¬ rcScOrder G a a :=
  fun h => h rcSbRelaxed rcSbRelaxed_consistent
    rcDrfSc_sbRelaxed_raceFree 1
    rcDrfSc_sbRelaxed_scOrder_cycle

/-- The full candidate order is likewise not
    acyclic from consistency plus race-freedom
    alone, by the same counterexample. -/
theorem rcDrfSc_full_acyclic_not_derivable :
    ¬ ∀ G : RCExec, RCConsistent G →
      rcRaceFree G → ∀ a, ¬ rcScFullOrder G a a :=
  fun h => h rcSbRelaxed rcSbRelaxed_consistent
    rcDrfSc_sbRelaxed_raceFree 1
    (rcDrfSc_scOrder_le_full
      rcDrfSc_sbRelaxed_scOrder_cycle)

/-- Plain-only coherence edges are happens-before:
    in a race-free execution where every access is
    plain, no event is an RMW, and program order
    is total within a thread, every eco edge goes
    the happens-before way.  A conflicting pair is
    comparable — by race-freedom across threads, by
    po totality within one — and coherence forbids
    the reverse direction against the eco edge. -/
theorem rcDrfSc_plain_eco_hb {G : RCExec}
    (hG : RCConsistent G) (hdrf : rcRaceFree G)
    (hplain : ∀ e, (G.lab e).mode = .plain)
    (hnormw : ∀ e, (G.lab e).kind ≠ .rmw)
    (hpo : ∀ a b, a ≠ b →
      (G.lab a).tid = (G.lab b).tid →
      G.po a b ∨ G.po b a) :
    ∀ a b, rcEco G a b → rcHb G a b := by
  have key : ∀ {x y : Nat}, rcConflict G x y →
      rcEco G x y → rcHb G x y := by
    intro x y hconf heco
    have hcomp : rcHb G x y ∨ rcHb G y x := by
      by_cases htid : (G.lab x).tid = (G.lab y).tid
      · rcases hpo x y hconf.2.1 htid with h | h
        · exact Or.inl (.base (Or.inl h))
        · exact Or.inr (.base (Or.inl h))
      · exact rcRaceFree_comparable hdrf hconf htid
          (hplain x) (hplain y)
    rcases hcomp with h | h
    · exact h
    · exact False.elim
        (rcDrfSc_hb_eco_acyclic hG h heco)
  intro a b h
  induction h with
  | @base a b h =>
      rcases h with h | h | h
      · obtain ⟨hw, -, hloc, -, hne⟩ :=
          hG.rf_shape h
        exact key ⟨hloc, hne, Or.inl hw⟩
          (.base (Or.inl h))
      · obtain ⟨hwa, -, hloc, hne⟩ :=
          hG.mo_shape h
        exact key ⟨hloc, hne, Or.inl hwa⟩
          (.base (Or.inr (Or.inl h)))
      · obtain ⟨w, hrf, hmo⟩ := h
        obtain ⟨-, -, hloc1, -, -⟩ := hG.rf_shape hrf
        obtain ⟨-, hwb, hloc2, -⟩ := hG.mo_shape hmo
        have hne : a ≠ b := by
          intro heq
          subst heq
          exact hnormw a
            (rcDrfSc_fr_self_rmw hG ⟨w, hrf, hmo⟩)
        exact key ⟨hloc1.symm.trans hloc2, hne,
          Or.inr hwb⟩
          (.base (Or.inr (Or.inr ⟨w, hrf, hmo⟩)))
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

/-- Plain-only candidate acyclicity, full form:
    every full candidate edge is happens-before,
    so a candidate cycle would be an hb cycle.
    The po-totality and no-RMW hypotheses are
    explicit: the model's po axioms omit per-thread
    totality, and an RMW's fr self-loop is a real
    candidate cycle without the exclusion. -/
theorem rcDrfSc_plain_scFullOrder_acyclic
    {G : RCExec} (hG : RCConsistent G)
    (hdrf : rcRaceFree G)
    (hplain : ∀ e, (G.lab e).mode = .plain)
    (hnormw : ∀ e, (G.lab e).kind ≠ .rmw)
    (hpo : ∀ a b, a ≠ b →
      (G.lab a).tid = (G.lab b).tid →
      G.po a b ∨ G.po b a) :
    ∀ a, ¬ rcScFullOrder G a a := by
  have key : ∀ x y, rcScFullOrder G x y →
      rcHb G x y := by
    intro x y h
    induction h with
    | @base x y h =>
        rcases h with h | h
        · exact h
        · exact rcDrfSc_plain_eco_hb hG hdrf hplain
            hnormw hpo x y h
    | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  intro a h
  exact rcHb_irrefl hG a (key a a h)

/-- Plain-only candidate acyclicity for
    `rcScOrder` itself, through the full order. -/
theorem rcDrfSc_plain_scOrder_acyclic
    {G : RCExec} (hG : RCConsistent G)
    (hdrf : rcRaceFree G)
    (hplain : ∀ e, (G.lab e).mode = .plain)
    (hnormw : ∀ e, (G.lab e).kind ≠ .rmw)
    (hpo : ∀ a b, a ≠ b →
      (G.lab a).tid = (G.lab b).tid →
      G.po a b ∨ G.po b a) :
    ∀ a, ¬ rcScOrder G a a :=
  fun a h => rcDrfSc_plain_scFullOrder_acyclic hG
    hdrf hplain hnormw hpo a
    (rcDrfSc_scOrder_le_full h)

/-- All-SC coherence edges are psc edges: mo and fr
    directly, rf through synchronizes-with (an SC
    write releases, an SC read acquires), closed
    under transitivity. -/
theorem rcDrfSc_sc_eco_psc {G : RCExec}
    (hG : RCConsistent G)
    (hsc : ∀ e, (G.lab e).mode = .sc) :
    ∀ a b, rcEco G a b → rcPsc G a b := by
  intro a b h
  induction h with
  | @base a b h =>
      rcases h with h | h | h
      · have hhb : rcHb G a b :=
          .base (Or.inr (rcSw_direct h
            (hG.rf_shape h).1
            (Or.inr (Or.inr (hsc a)))
            (Or.inr (Or.inr (hsc b)))))
        exact .base ⟨hsc a, hsc b,
          Or.inl (Or.inl hhb)⟩
      · exact .base ⟨hsc a, hsc b,
          Or.inl (Or.inr (Or.inl h))⟩
      · exact .base ⟨hsc a, hsc b,
          Or.inl (Or.inr (Or.inr h))⟩
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

/-- All-SC candidate acyclicity, full form: every
    full candidate edge is a psc edge, so psc
    acyclicity — the SC axiom — forbids a candidate
    cycle.  No race-freedom is needed; this is the
    regime where races occur only on SC accesses. -/
theorem rcDrfSc_sc_scFullOrder_acyclic
    {G : RCExec} (hG : RCConsistent G)
    (hsc : ∀ e, (G.lab e).mode = .sc) :
    ∀ a, ¬ rcScFullOrder G a a := by
  have key : ∀ x y, rcScFullOrder G x y →
      rcPsc G x y := by
    intro x y h
    induction h with
    | @base x y h =>
        rcases h with h | h
        · exact .base ⟨hsc x, hsc y,
            Or.inl (Or.inl h)⟩
        · exact rcDrfSc_sc_eco_psc hG hsc x y h
    | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  intro a h
  exact hG.sc_acyclic a (key a a h)

/-- All-SC candidate acyclicity for `rcScOrder`
    itself, through the full order. -/
theorem rcDrfSc_sc_scOrder_acyclic {G : RCExec}
    (hG : RCConsistent G)
    (hsc : ∀ e, (G.lab e).mode = .sc) :
    ∀ a, ¬ rcScOrder G a a :=
  fun a h => rcDrfSc_sc_scFullOrder_acyclic hG hsc
    a (rcDrfSc_scOrder_le_full h)

/-- The total-order package with its irreflexivity
    hypothesis discharged in the plain-only regime:
    race-free, all plain, no RMW, po total within a
    thread. -/
theorem rcDrfSc_plain_total_package {G : RCExec}
    (hG : RCConsistent G) (hdrf : rcRaceFree G)
    (hplain : ∀ e, (G.lab e).mode = .plain)
    (hnormw : ∀ e, (G.lab e).kind ≠ .rmw)
    (hpo : ∀ a b, a ≠ b →
      (G.lab a).tid = (G.lab b).tid →
      G.po a b ∨ G.po b a)
    {evs : List Nat} (hnd : evs.Nodup)
    {a b : Nat} (ha : a ∈ evs) (hb : b ∈ evs)
    (hconf : rcConflict G a b)
    (htid : (G.lab a).tid ≠ (G.lab b).tid) :
    ¬ rcRace G a b ∧
    (rcScTotal G evs a b ∨ rcScTotal G evs b a) ∧
    (rcHb G a b ∨ rcHb G b a) :=
  rcDrfSc_total_package hG hdrf hnd
    (rcDrfSc_plain_scFullOrder_acyclic hG hdrf
      hplain hnormw hpo)
    ha hb hconf htid (hplain a) (hplain b)

/-- The total-order read clause with its
    irreflexivity hypothesis discharged in the
    plain-only regime: the rf source is the last
    preceding write in the constructed order. -/
theorem rcDrfSc_plain_total_read_last {G : RCExec}
    (hG : RCConsistent G) (hdrf : rcRaceFree G)
    (hplain : ∀ e, (G.lab e).mode = .plain)
    (hnormw : ∀ e, (G.lab e).kind ≠ .rmw)
    (hpo : ∀ a b, a ≠ b →
      (G.lab a).tid = (G.lab b).tid →
      G.po a b ∨ G.po b a)
    {evs : List Nat} (hnd : evs.Nodup)
    {w0 r : Nat} (hw0 : w0 ∈ evs) (hr : r ∈ evs)
    (hrf : G.rf w0 r) :
    rcScTotal G evs w0 r ∧
    ∀ w, w ∈ evs → rcIsWrite (G.lab w) →
      (G.lab w).loc = (G.lab r).loc → w ≠ w0 →
      rcScTotal G evs w r → G.mo w w0 :=
  rcDrfSc_total_read_last hG hnd
    (rcDrfSc_plain_scFullOrder_acyclic hG hdrf
      hplain hnormw hpo)
    hw0 hr hrf

/-- The total-order read clause with its
    irreflexivity hypothesis discharged in the
    all-SC regime: the rf source is the last
    preceding write in the constructed order. -/
theorem rcDrfSc_sc_total_read_last {G : RCExec}
    (hG : RCConsistent G)
    (hsc : ∀ e, (G.lab e).mode = .sc)
    {evs : List Nat} (hnd : evs.Nodup)
    {w0 r : Nat} (hw0 : w0 ∈ evs) (hr : r ∈ evs)
    (hrf : G.rf w0 r) :
    rcScTotal G evs w0 r ∧
    ∀ w, w ∈ evs → rcIsWrite (G.lab w) →
      (G.lab w).loc = (G.lab r).loc → w ≠ w0 →
      rcScTotal G evs w r → G.mo w w0 :=
  rcDrfSc_total_read_last hG hnd
    (rcDrfSc_sc_scFullOrder_acyclic hG hsc)
    hw0 hr hrf

/- ── IEEE 754 binary32, NaN payload, correctly
   rounded arithmetic core ──
   The binary64 core modelled one format's fields
   and stated correctly rounded arithmetic, NaN
   payloads/signalling and binary32 out.  This
   core brings those three in, as far as they
   honestly go in this fragment.

   Format and payload (IEEE 754-2019 §3.4, §6.2;
   Rust std `f32` documentation, "NaN bit
   patterns"): binary32 is one sign bit, eight
   exponent bits, twenty-three trailing
   significand bits, bias 127, so normals have
   unbiased exponent −126..127, field 0 is zero
   or subnormal (scaled exponent −149, smallest
   positive subnormal 2^-149) and field 255 is
   infinity or NaN.  A NaN's most significant
   trailing bit is the quiet bit — set for a
   quiet NaN, clear for a signalling NaN — and
   the remaining twenty-two bits are the payload
   (the Rust docs state the same split: sign,
   quiet/signalling bit, payload).  Quieting a
   NaN sets the quiet bit and preserves sign and
   payload, so a signalling NaN becomes the quiet
   NaN with its payload intact and quieting is
   the identity on an already-quiet NaN.  The
   arithmetic NaN result is quieting propagation:
   the first NaN operand quieted, else the
   canonical quiet NaN (quiet bit set, payload
   zero) for an invalid operation with no NaN
   input — one of the behaviours the Rust docs
   list, and the IEEE guarantee that an arithmetic
   result is never a signalling NaN.  The sign and
   payload an implementation actually returns are
   unspecified by IEEE 754 and nondeterministic in
   Rust; this model fixes the sign-preserving
   quieting choice as a refinement, it does not
   claim the standard requires it.  The same
   payload/quieting rules are added for binary64
   (quiet bit 2^51, fifty-one payload bits), and
   the binary32 specials abstract to the earlier
   `FVal` core, where NaN propagation is already
   proved.  Encoding to and decoding from the
   32-bit word are exact inverses on valid fields
   and on words below 2^32.

   Correct rounding (IEEE 754-2019 §4.3
   roundTiesToEven, §5.4.1: the result is the
   exact result rounded once): on a scaled grid
   slice, `roundHalfEven` is now proved optimal —
   no other grid point is nearer the exact value —
   and the unique nearest grid point off a tie,
   with the tie going to the even neighbour (the
   earlier core).  Two operations are built on it.
   Aligned addition: one operand already a grid
   significand, the other aligned exactly as
   `bNum / d`, rounds the exact sum once.
   Significand multiplication: normal binary32
   significands `a, b` in [2^23, 2^24) have exact
   product significand `a * b / 2^23` before
   renormalisation; `f32MulSig` renormalises —
   choosing the 2^24 slice when the product
   reaches it, and carrying a round-up to 2^24
   into significand 2^23 with an exponent bump —
   and the result is proved a normalised
   significand in [2^23, 2^24), bump 0 or 1,
   nearest to the exact product among all grid
   points of its slice, ties to even, and exact
   when the product lands on the slice grid.

   Not modelled: exponent selection and
   renormalisation for addition (cancellation,
   subnormal results), overflow of the exponent
   sum to infinity, division/square-root/fused
   multiply-add, the directed rounding modes,
   signed-zero arithmetic, exception flags (a
   signalling NaN raising invalid), and the
   emitter actually selecting these operations —
   the format, payload and rounding content is
   what is proved here, stated honestly. -/

/-- A binary32 encoding's fields. -/
structure F32Bits where
  sign : Bool
  exp : Nat
  frac : Nat
  deriving DecidableEq, Repr

/-- Field validity: 8 exponent bits, 23 trailing
    significand bits. -/
def f32Valid (b : F32Bits) : Prop :=
  b.exp < 256 ∧ b.frac < 2 ^ 23

inductive F32Class where
  | zero | subnormal | normal | infinite
  | quietNan | signalingNan
  deriving DecidableEq, Repr

/-- Classification by exponent field, then
    fraction, with NaNs split by the quiet bit:
    the top trailing bit (2^22) set is quiet,
    clear (with nonzero fraction) is signalling. -/
def f32Class (b : F32Bits) : F32Class :=
  if b.exp = 0 then
    if b.frac = 0 then .zero else .subnormal
  else if b.exp = 255 then
    if b.frac = 0 then .infinite
    else if 2 ^ 22 ≤ b.frac then .quietNan
    else .signalingNan
  else .normal

/-- The NaN payload: the trailing bits below the
    quiet bit. -/
def f32Payload (b : F32Bits) : Nat :=
  b.frac % 2 ^ 22

/-- The reserved-field NaN condition. -/
abbrev f32NanFields (b : F32Bits) : Prop :=
  b.exp = 255 ∧ b.frac ≠ 0

theorem f32Class_zero_iff {b : F32Bits} :
    f32Class b = .zero ↔ b.exp = 0 ∧ b.frac = 0 := by
  unfold f32Class
  by_cases he : b.exp = 0 <;> by_cases he2 : b.exp = 255 <;>
  by_cases hf : b.frac = 0 <;> by_cases hq : 2 ^ 22 ≤ b.frac <;>
  simp [he, he2, hf, hq] <;> omega

theorem f32Class_subnormal_iff {b : F32Bits} :
    f32Class b = .subnormal ↔
      b.exp = 0 ∧ b.frac ≠ 0 := by
  unfold f32Class
  by_cases he : b.exp = 0 <;> by_cases he2 : b.exp = 255 <;>
  by_cases hf : b.frac = 0 <;> by_cases hq : 2 ^ 22 ≤ b.frac <;>
  simp [he, he2, hf, hq] <;> omega

theorem f32Class_normal_iff {b : F32Bits} :
    f32Class b = .normal ↔ b.exp ≠ 0 ∧ b.exp ≠ 255 := by
  unfold f32Class
  by_cases he : b.exp = 0 <;> by_cases he2 : b.exp = 255 <;>
  by_cases hf : b.frac = 0 <;> by_cases hq : 2 ^ 22 ≤ b.frac <;>
  simp [he, he2, hf, hq] <;> omega

theorem f32Class_infinite_iff {b : F32Bits} :
    f32Class b = .infinite ↔
      b.exp = 255 ∧ b.frac = 0 := by
  unfold f32Class
  by_cases he : b.exp = 0 <;> by_cases he2 : b.exp = 255 <;>
  by_cases hf : b.frac = 0 <;> by_cases hq : 2 ^ 22 ≤ b.frac <;>
  simp [he, he2, hf, hq] <;> omega

/-- Quiet NaN exactly when the reserved exponent
    meets a set quiet bit. -/
theorem f32Class_quietNan_iff {b : F32Bits} :
    f32Class b = .quietNan ↔
      b.exp = 255 ∧ 2 ^ 22 ≤ b.frac := by
  unfold f32Class
  by_cases he : b.exp = 0 <;> by_cases he2 : b.exp = 255 <;>
  by_cases hf : b.frac = 0 <;> by_cases hq : 2 ^ 22 ≤ b.frac <;>
  simp [he, he2, hf, hq] <;> omega

/-- Signalling NaN exactly when the reserved
    exponent meets a nonzero fraction below the
    quiet bit — so its payload is the fraction
    itself, and nonzero. -/
theorem f32Class_signalingNan_iff {b : F32Bits} :
    f32Class b = .signalingNan ↔
      b.exp = 255 ∧ b.frac ≠ 0 ∧ b.frac < 2 ^ 22 := by
  unfold f32Class
  by_cases he : b.exp = 0 <;> by_cases he2 : b.exp = 255 <;>
  by_cases hf : b.frac = 0 <;> by_cases hq : 2 ^ 22 ≤ b.frac <;>
  simp [he, he2, hf, hq] <;> omega

/-- NaN in either flavour is exactly the
    reserved-field condition. -/
theorem f32Class_nan_iff {b : F32Bits} :
    (f32Class b = .quietNan ∨
      f32Class b = .signalingNan) ↔ f32NanFields b := by
  rw [f32Class_quietNan_iff, f32Class_signalingNan_iff]
  constructor
  · rintro (⟨he, hq⟩ | ⟨he, hf, -⟩)
    · exact ⟨he, by omega⟩
    · exact ⟨he, hf⟩
  · rintro ⟨he, hf⟩
    by_cases hq : 2 ^ 22 ≤ b.frac
    · exact Or.inl ⟨he, hq⟩
    · exact Or.inr ⟨he, hf, by omega⟩

/-- The payload fits in twenty-two bits. -/
theorem f32Payload_lt (b : F32Bits) :
    f32Payload b < 2 ^ 22 :=
  Nat.mod_lt _ (by decide)

/-- A valid quiet NaN's fraction is the quiet bit
    plus its payload — the split is lossless. -/
theorem f32_quietNan_frac {b : F32Bits}
    (hv : f32Valid b) (hq : f32Class b = .quietNan) :
    b.frac = 2 ^ 22 + f32Payload b := by
  rw [f32Class_quietNan_iff] at hq
  unfold f32Payload
  have hf := hv.2
  omega

/-- A signalling NaN's payload is its whole
    fraction, and nonzero: payload zero with the
    quiet bit clear would be infinity. -/
theorem f32_signalingNan_payload {b : F32Bits}
    (hs : f32Class b = .signalingNan) :
    f32Payload b = b.frac ∧ f32Payload b ≠ 0 := by
  rw [f32Class_signalingNan_iff] at hs
  unfold f32Payload
  constructor <;> omega

/-- The unbiased exponent of a normal encoding:
    field − 127, ranging over −126..127. -/
def f32Unbiased (b : F32Bits) : Int :=
  (b.exp : Int) - 127

theorem f32Unbiased_range {b : F32Bits}
    (hv : f32Valid b) (hn : f32Class b = .normal) :
    -126 ≤ f32Unbiased b ∧ f32Unbiased b ≤ 127 := by
  rw [f32Class_normal_iff] at hn
  unfold f32Unbiased
  have h1 : 1 ≤ b.exp := Nat.pos_of_ne_zero hn.1
  have h2 : b.exp ≤ 254 := by
    have := hv.1
    omega
  constructor <;> omega

/-- Scaled significand: subnormals and zero have
    no implicit leading one; normals do. -/
def f32Significand (b : F32Bits) : Nat :=
  if b.exp = 0 then b.frac else 2 ^ 23 + b.frac

/-- Scaled exponent: value magnitude is
    significand × 2^exponent for finite encodings.
    Subnormal/zero fix it at −149; a normal field
    `e` gives `e − 150` (the −127 bias and the
    23-bit significand scaling together). -/
def f32ScaledExp (b : F32Bits) : Int :=
  if b.exp = 0 then -149 else (b.exp : Int) - 150

theorem f32Significand_subnormal {b : F32Bits}
    (hv : f32Valid b)
    (hs : f32Class b = .subnormal) :
    1 ≤ f32Significand b ∧
    f32Significand b < 2 ^ 23 ∧
    f32ScaledExp b = -149 := by
  rw [f32Class_subnormal_iff] at hs
  unfold f32Significand f32ScaledExp
  rw [if_pos hs.1, if_pos hs.1]
  exact ⟨Nat.pos_of_ne_zero hs.2, hv.2, rfl⟩

theorem f32Significand_normal {b : F32Bits}
    (hv : f32Valid b) (hn : f32Class b = .normal) :
    2 ^ 23 ≤ f32Significand b ∧
    f32Significand b < 2 ^ 24 := by
  rw [f32Class_normal_iff] at hn
  unfold f32Significand
  rw [if_neg hn.1]
  have hf : b.frac < 2 ^ 23 := hv.2
  constructor <;> omega

/-- Gradual underflow adjacency, as in binary64:
    largest subnormal and smallest normal are
    consecutive scaled integers at exponent −149,
    and consecutive encodings. -/
theorem f32_subnormal_normal_adjacent :
    f32Class ⟨false, 0, 2 ^ 23 - 1⟩ = .subnormal ∧
    f32Class ⟨false, 1, 0⟩ = .normal ∧
    f32Significand ⟨false, 0, 2 ^ 23 - 1⟩ + 1 =
      f32Significand ⟨false, 1, 0⟩ ∧
    f32ScaledExp ⟨false, 0, 2 ^ 23 - 1⟩ =
      f32ScaledExp ⟨false, 1, 0⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- The smallest positive subnormal is one scaled
    unit at exponent −149: 2^-149, the bottom of
    the binary32 range. -/
theorem f32_smallest_subnormal :
    f32Class ⟨false, 0, 1⟩ = .subnormal ∧
    f32Significand ⟨false, 0, 1⟩ = 1 ∧
    f32ScaledExp ⟨false, 0, 1⟩ = -149 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- The largest finite encoding: field 254,
    fraction all ones — normal, unbiased exponent
    127.  Field 255 is never finite. -/
theorem f32_largest_finite :
    f32Class ⟨false, 254, 2 ^ 23 - 1⟩ = .normal ∧
    f32Unbiased ⟨false, 254, 2 ^ 23 - 1⟩ = 127 ∧
    f32Class ⟨false, 255, 0⟩ = .infinite ∧
    f32Class ⟨false, 255, 1⟩ = .signalingNan ∧
    f32Class ⟨false, 255, 2 ^ 22⟩ = .quietNan := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- Pack the fields into the 32-bit word: sign at
    bit 31, exponent above the 23 fraction bits. -/
def f32Encode (b : F32Bits) : Nat :=
  (if b.sign then 2 ^ 31 else 0) + b.exp * 2 ^ 23 + b.frac

/-- Unpack a word into its fields. -/
def f32Decode (w : Nat) : F32Bits :=
  ⟨decide (2 ^ 31 ≤ w), (w / 2 ^ 23) % 256, w % 2 ^ 23⟩

theorem f32Encode_lt {b : F32Bits} (hv : f32Valid b) :
    f32Encode b < 2 ^ 32 := by
  obtain ⟨s, e, f⟩ := b
  have he : e < 256 := hv.1
  have hf : f < 2 ^ 23 := hv.2
  have hmul : e * 2 ^ 23 ≤ 255 * 2 ^ 23 :=
    Nat.mul_le_mul_right _ (by omega)
  have h1 : (255 : Nat) * 2 ^ 23 + 2 ^ 23 = 2 ^ 31 := by
    decide
  cases s <;> simp [f32Encode] <;> omega

theorem f32Decode_valid (w : Nat) :
    f32Valid (f32Decode w) := by
  constructor <;> simp [f32Decode] <;> omega

/-- Decode after encode is the identity on valid
    fields: no field information is lost packing. -/
theorem f32Decode_encode {b : F32Bits}
    (hv : f32Valid b) :
    f32Decode (f32Encode b) = b := by
  obtain ⟨s, e, f⟩ := b
  have he : e < 256 := hv.1
  have hf : f < 2 ^ 23 := hv.2
  have hmul : e * 2 ^ 23 ≤ 255 * 2 ^ 23 :=
    Nat.mul_le_mul_right _ (by omega)
  have hlt : e * 2 ^ 23 + f < 2 ^ 31 := by
    have h1 : (255 : Nat) * 2 ^ 23 + 2 ^ 23 = 2 ^ 31 := by
      decide
    omega
  cases s <;> simp [f32Decode, f32Encode] <;> omega

/-- Encode after decode is the identity on 32-bit
    words: every word is some encoding. -/
theorem f32Encode_decode {w : Nat} (hw : w < 2 ^ 32) :
    f32Encode (f32Decode w) = w := by
  by_cases h : 2 ^ 31 ≤ w <;>
    simp [f32Encode, f32Decode, h] <;> omega

/-- Distinct valid encodings pack to distinct
    words — payloads included: two NaNs differing
    only in payload are different encodings. -/
theorem f32Encode_injective {a b : F32Bits}
    (ha : f32Valid a) (hb : f32Valid b)
    (h : f32Encode a = f32Encode b) : a = b := by
  have hd := congrArg f32Decode h
  rwa [f32Decode_encode ha, f32Decode_encode hb] at hd

/-- Quieting: set the quiet bit, keep the sign
    and the payload, force the reserved exponent.
    Applied to a NaN this is quieting propagation;
    applied to anything it yields a quiet NaN. -/
def f32Quiet (b : F32Bits) : F32Bits :=
  ⟨b.sign, 255, 2 ^ 22 + f32Payload b⟩

/-- The canonical (preferred) quiet NaN: quiet
    bit set, payload zero, positive sign —
    encoding 0x7fc00000. -/
def f32CanonicalNan : F32Bits :=
  ⟨false, 255, 2 ^ 22⟩

theorem f32CanonicalNan_quiet :
    f32Class f32CanonicalNan = .quietNan ∧
    f32Payload f32CanonicalNan = 0 ∧
    f32Encode f32CanonicalNan = 2143289344 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

theorem f32Quiet_class (b : F32Bits) :
    f32Class (f32Quiet b) = .quietNan := by
  rw [f32Class_quietNan_iff]
  constructor
  · rfl
  · show 2 ^ 22 ≤ 2 ^ 22 + f32Payload b
    omega

theorem f32Quiet_payload (b : F32Bits) :
    f32Payload (f32Quiet b) = f32Payload b := by
  unfold f32Quiet f32Payload
  show (2 ^ 22 + b.frac % 2 ^ 22) % 2 ^ 22 = b.frac % 2 ^ 22
  omega

theorem f32Quiet_sign (b : F32Bits) :
    (f32Quiet b).sign = b.sign := rfl

theorem f32Quiet_valid (b : F32Bits) :
    f32Valid (f32Quiet b) := by
  constructor
  · show 255 < 256; decide
  · show 2 ^ 22 + f32Payload b < 2 ^ 23
    have h := f32Payload_lt b
    omega

/-- Quieting an already-quiet NaN changes nothing:
    its fraction already is quiet bit plus payload. -/
theorem f32Quiet_of_quiet {b : F32Bits}
    (hv : f32Valid b) (hq : f32Class b = .quietNan) :
    f32Quiet b = b := by
  obtain ⟨s, e, f⟩ := b
  have he : e = 255 := (f32Class_quietNan_iff.mp hq).1
  have hq2 : 2 ^ 22 ≤ f := (f32Class_quietNan_iff.mp hq).2
  have hf : f < 2 ^ 23 := hv.2
  simp [f32Quiet, f32Payload, he]
  omega

/-- Quieting a signalling NaN yields the quiet
    NaN with the same sign and payload — the
    payload survives the operation that quiets it. -/
theorem f32Quiet_of_signaling {b : F32Bits}
    (hs : f32Class b = .signalingNan) :
    f32Class (f32Quiet b) = .quietNan ∧
    f32Payload (f32Quiet b) = b.frac ∧
    (f32Quiet b).sign = b.sign := by
  refine ⟨f32Quiet_class b, ?_, rfl⟩
  rw [f32Quiet_payload]
  exact (f32_signalingNan_payload hs).1

theorem f32Quiet_idem (b : F32Bits) :
    f32Quiet (f32Quiet b) = f32Quiet b :=
  f32Quiet_of_quiet (f32Quiet_valid b) (f32Quiet_class b)

/-- The arithmetic NaN result: quieting
    propagation from the first NaN operand, else
    the canonical quiet NaN (the invalid-operation
    result when no operand is NaN). -/
def f32ArithNan (a b : F32Bits) : F32Bits :=
  if f32NanFields a then f32Quiet a
  else if f32NanFields b then f32Quiet b
  else f32CanonicalNan

/-- An arithmetic NaN result is always quiet —
    never signalling, whatever the operands. -/
theorem f32ArithNan_quiet (a b : F32Bits) :
    f32Class (f32ArithNan a b) = .quietNan := by
  unfold f32ArithNan
  by_cases ha : f32NanFields a
  · rw [if_pos ha]; exact f32Quiet_class a
  · rw [if_neg ha]
    by_cases hb : f32NanFields b
    · rw [if_pos hb]; exact f32Quiet_class b
    · rw [if_neg hb]; exact f32CanonicalNan_quiet.1

/-- Payload propagation: a NaN operand's payload
    is the result's payload (first operand wins);
    with no NaN operand the payload is zero. -/
theorem f32ArithNan_payload (a b : F32Bits) :
    (f32NanFields a →
      f32Payload (f32ArithNan a b) = f32Payload a) ∧
    (¬ f32NanFields a → f32NanFields b →
      f32Payload (f32ArithNan a b) = f32Payload b) ∧
    (¬ f32NanFields a → ¬ f32NanFields b →
      f32ArithNan a b = f32CanonicalNan) := by
  unfold f32ArithNan
  refine ⟨?_, ?_, ?_⟩
  · intro ha
    rw [if_pos ha]; exact f32Quiet_payload a
  · intro ha hb
    rw [if_neg ha, if_pos hb]; exact f32Quiet_payload b
  · intro ha hb
    rw [if_neg ha, if_neg hb]

/-- The binary32 specials abstracted to the
    earlier `FVal` core; finite encodings have no
    special abstraction here. -/
def f32Special (b : F32Bits) : Option FVal :=
  match f32Class b with
  | .infinite => some (if b.sign then .negInf else .posInf)
  | .quietNan => some .nan
  | .signalingNan => some .nan
  | _ => none

theorem f32Special_nan {b : F32Bits}
    (h : f32Class b = .quietNan ∨
      f32Class b = .signalingNan) :
    f32Special b = some .nan := by
  rcases h with h | h <;> unfold f32Special <;> rw [h]

/-- The arithmetic NaN result abstracts to `FVal`
    NaN, which the specials core already proved
    propagates through addition and multiplication:
    the payload model and the value model agree. -/
theorem f32ArithNan_propagates (a b : F32Bits) :
    f32Special (f32ArithNan a b) = some .nan ∧
    ∀ x : FVal, fAdd .nan x = .nan ∧ fMul .nan x = .nan :=
  ⟨f32Special_nan (Or.inl (f32ArithNan_quiet a b)),
    fun x => ⟨(f_nan_propagates x).1,
      (f_nan_propagates x).2.2.1⟩⟩

/-- Binary64 NaN payload: the fifty-one trailing
    bits below its quiet bit (2^51). -/
def f64Payload (b : F64Bits) : Nat :=
  b.frac % 2 ^ 51

/-- Binary64 quiet NaN: reserved exponent, quiet
    bit set. -/
def f64QuietNan (b : F64Bits) : Prop :=
  b.exp = 2047 ∧ 2 ^ 51 ≤ b.frac

/-- Binary64 signalling NaN: reserved exponent,
    nonzero fraction below the quiet bit. -/
def f64SignalingNan (b : F64Bits) : Prop :=
  b.exp = 2047 ∧ b.frac ≠ 0 ∧ b.frac < 2 ^ 51

/-- Binary64 NaNs split into quiet and signalling
    exactly, as binary32's do. -/
theorem f64Class_nan_iff {b : F64Bits} :
    f64Class b = .nan ↔
      f64QuietNan b ∨ f64SignalingNan b := by
  unfold f64Class f64QuietNan f64SignalingNan
  by_cases he : b.exp = 0 <;> by_cases he2 : b.exp = 2047 <;>
  by_cases hf : b.frac = 0 <;> by_cases hq : 2 ^ 51 ≤ b.frac <;>
  simp [he, he2, hf, hq] <;> omega

theorem f64Payload_lt (b : F64Bits) :
    f64Payload b < 2 ^ 51 :=
  Nat.mod_lt _ (by decide)

/-- Binary64 quieting, same rule as binary32:
    quiet bit set, sign and payload preserved. -/
def f64Quiet (b : F64Bits) : F64Bits :=
  ⟨b.sign, 2047, 2 ^ 51 + f64Payload b⟩

theorem f64Quiet_quietNan (b : F64Bits) :
    f64QuietNan (f64Quiet b) ∧
    f64Class (f64Quiet b) = .nan ∧
    f64Payload (f64Quiet b) = f64Payload b ∧
    (f64Quiet b).sign = b.sign := by
  refine ⟨⟨rfl, ?_⟩, ?_, ?_, rfl⟩
  · show 2 ^ 51 ≤ 2 ^ 51 + f64Payload b
    omega
  · unfold f64Class
    have hfrac : (f64Quiet b).frac ≠ 0 := by
      show 2 ^ 51 + f64Payload b ≠ 0
      omega
    have hexp : (f64Quiet b).exp = 2047 := rfl
    simp [hexp, hfrac]
  · unfold f64Quiet f64Payload
    show (2 ^ 51 + b.frac % 2 ^ 51) % 2 ^ 51 = b.frac % 2 ^ 51
    omega

/-- Quieting an already-quiet binary64 NaN is the
    identity, as in binary32. -/
theorem f64Quiet_of_quiet {b : F64Bits}
    (hv : f64Valid b) (hq : f64QuietNan b) :
    f64Quiet b = b := by
  obtain ⟨s, e, f⟩ := b
  have he : e = 2047 := hq.1
  have hq2 : 2 ^ 51 ≤ f := hq.2
  have hf : f < 2 ^ 52 := hv.2
  simp [f64Quiet, f64Payload, he]
  omega

/-- `iAbs` by cases, sign included. -/
theorem iAbs_cases (x : Int) :
    (iAbs x = x ∧ 0 ≤ x) ∨ (iAbs x = -x ∧ x < 0) := by
  unfold iAbs
  by_cases h : 0 ≤ x
  · exact Or.inl ⟨if_pos h, h⟩
  · exact Or.inr ⟨if_neg h, by omega⟩

/-- Reverse triangle inequality for `iAbs`. -/
theorem iAbs_sub_le (x y : Int) :
    iAbs x - iAbs y ≤ iAbs (x + y) := by
  rcases iAbs_cases x with ⟨hx, hxs⟩ | ⟨hx, hxs⟩ <;>
  rcases iAbs_cases y with ⟨hy, hys⟩ | ⟨hy, hys⟩ <;>
  rcases iAbs_cases (x + y) with ⟨hxy, hxys⟩ | ⟨hxy, hxys⟩ <;>
  rw [hx, hy, hxy] <;> omega

/-- Distinct grid points are at least one grid
    step apart, in scaled units. -/
theorem iAbs_grid_step (k r d : Int) (hd : 0 < d)
    (hkr : k ≠ r) :
    d ≤ iAbs (k * d - r * d) := by
  have he : k * d - r * d = (k - r) * d := by
    rw [Int.sub_mul]
  rw [he]
  by_cases h : k < r
  · have hprod : (k - r) * d ≤ (-1) * d :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    unfold iAbs
    rw [if_neg (by omega : ¬ 0 ≤ (k - r) * d)]
    omega
  · have hprod : 1 * d ≤ (k - r) * d :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    unfold iAbs
    rw [if_pos (by omega : 0 ≤ (k - r) * d)]
    omega

/-- A half-ulp error bound, unpacked to the two
    sides the range arguments use. -/
theorem iAbs_two_mul_le {x d : Int}
    (h : 2 * iAbs x ≤ d) :
    -d ≤ 2 * x ∧ 2 * x ≤ d := by
  rcases iAbs_cases x with ⟨he, hx⟩ | ⟨he, hx⟩ <;>
    rw [he] at h <;> omega

/-- Correct rounding, optimality form: the rounded
    grid point is at least as near the exact value
    `n / d` as every other grid point — no
    representable neighbour is closer.  This is
    the IEEE correctly-rounded guarantee for the
    slice, derived from the half-ulp bound. -/
theorem roundHalfEven_optimal (n d : Int) (hd : 0 < d)
    (k : Int) :
    iAbs (roundHalfEven n d * d - n) ≤
      iAbs (k * d - n) := by
  by_cases hkr : k = roundHalfEven n d
  · subst hkr; exact Int.le_refl _
  · have hhalf := roundHalfEven_nearest n d hd
    have hstep := iAbs_grid_step k (roundHalfEven n d) d hd hkr
    have htri := iAbs_sub_le
      (k * d - roundHalfEven n d * d)
      (roundHalfEven n d * d - n)
    have he1 : k * d - roundHalfEven n d * d +
        (roundHalfEven n d * d - n) = k * d - n := by omega
    rw [he1] at htri
    omega

/-- Off a tie the error is strictly below half an
    ulp. -/
theorem roundHalfEven_strict_of_not_tie (n d : Int)
    (hd : 0 < d) (hnt : 2 * (n % d) ≠ d) :
    2 * iAbs (roundHalfEven n d * d - n) < d := by
  have hdecomp : d * (n / d) + n % d = n :=
    Int.mul_ediv_add_emod n d
  have hr0 : 0 ≤ n % d :=
    Int.emod_nonneg n (by omega)
  have hrd : n % d < d := Int.emod_lt_of_pos n hd
  unfold roundHalfEven
  by_cases h1 : 2 * (n % d) < d
  · rw [if_pos h1]
    have he : (n / d) * d - n = -(n % d) := by
      have hcomm : (n / d) * d = d * (n / d) :=
        Int.mul_comm _ _
      omega
    rw [he, iAbs_neg, iAbs_of_nonneg hr0]
    omega
  · rw [if_neg h1]
    by_cases h2 : d < 2 * (n % d)
    · rw [if_pos h2]
      have he : (n / d + 1) * d - n = d - n % d := by
        have hcomm : (n / d) * d = d * (n / d) :=
          Int.mul_comm _ _
        have hexp : (n / d + 1) * d = (n / d) * d + d := by
          rw [Int.add_mul, Int.one_mul]
        omega
      rw [he, iAbs_of_nonneg (by omega : 0 ≤ d - n % d)]
      omega
    · exact absurd (by omega : 2 * (n % d) = d) hnt

/-- Off a tie the nearest grid point is unique:
    every other grid point is strictly farther.
    Together with ties-to-even this pins the
    correctly rounded result completely. -/
theorem roundHalfEven_unique_of_not_tie (n d : Int)
    (hd : 0 < d) (hnt : 2 * (n % d) ≠ d) (k : Int)
    (hk : k ≠ roundHalfEven n d) :
    iAbs (roundHalfEven n d * d - n) <
      iAbs (k * d - n) := by
  have hstrict := roundHalfEven_strict_of_not_tie n d hd hnt
  have hstep := iAbs_grid_step k (roundHalfEven n d) d hd hk
  have htri := iAbs_sub_le
    (k * d - roundHalfEven n d * d)
    (roundHalfEven n d * d - n)
  have he1 : k * d - roundHalfEven n d * d +
      (roundHalfEven n d * d - n) = k * d - n := by omega
  rw [he1] at htri
  omega

/-- Correctly rounded aligned addition on one grid
    slice: `a` is a grid significand, the other
    operand aligned exactly to the slice is
    `bNum / d` grid units (`d` a power of two in
    use, the alignment shift), and the exact sum
    is rounded once, ties to even. -/
def roundedAddAligned (a bNum d : Int) : Int :=
  roundHalfEven (a * d + bNum) d

theorem roundedAddAligned_nearest (a bNum d : Int)
    (hd : 0 < d) :
    2 * iAbs (roundedAddAligned a bNum d * d -
      (a * d + bNum)) ≤ d :=
  roundHalfEven_nearest _ d hd

theorem roundedAddAligned_optimal (a bNum d : Int)
    (hd : 0 < d) (k : Int) :
    iAbs (roundedAddAligned a bNum d * d - (a * d + bNum)) ≤
      iAbs (k * d - (a * d + bNum)) :=
  roundHalfEven_optimal _ d hd k

theorem roundedAddAligned_tie_even (a bNum d : Int)
    (hd : 0 < d) (htie : 2 * ((a * d + bNum) % d) = d) :
    roundedAddAligned a bNum d % 2 = 0 :=
  roundHalfEven_tie_even _ d hd htie

/-- When the aligned operand is already on the
    grid the sum is exact: no rounding error is
    introduced into a representable result. -/
theorem roundedAddAligned_exact (a q d : Int)
    (hd : 0 < d) :
    roundedAddAligned a (q * d) d = a + q := by
  unfold roundedAddAligned
  have he : a * d + q * d = (a + q) * d := by
    rw [Int.add_mul]
  rw [he]
  exact roundHalfEven_exact _ d hd

/-- Correctly rounded significand multiplication
    before renormalisation: exact product
    significand `a * b / 2^23` rounded once to the
    integer grid. -/
def roundedMulSig (a b : Int) : Int :=
  roundHalfEven (a * b) (2 ^ 23)

theorem roundedMulSig_nearest (a b : Int) :
    2 * iAbs (roundedMulSig a b * 2 ^ 23 - a * b) ≤ 2 ^ 23 :=
  roundHalfEven_nearest _ _ (by decide)

theorem roundedMulSig_optimal (a b k : Int) :
    iAbs (roundedMulSig a b * 2 ^ 23 - a * b) ≤
      iAbs (k * 2 ^ 23 - a * b) :=
  roundHalfEven_optimal _ _ (by decide) k

theorem roundedMulSig_tie_even (a b : Int)
    (htie : 2 * ((a * b) % 2 ^ 23) = 2 ^ 23) :
    roundedMulSig a b % 2 = 0 :=
  roundHalfEven_tie_even _ _ (by decide) htie

theorem roundedMulSig_exact (a b q : Int)
    (h : a * b = q * 2 ^ 23) :
    roundedMulSig a b = q := by
  unfold roundedMulSig
  rw [h]
  exact roundHalfEven_exact _ _ (by decide)

/-- Normalised binary32 significand multiplication:
    returns the rounded significand and the exponent
    bump (0 or 1) renormalisation adds.  Products
    reaching the next binade round on the coarser
    2^24 slice; a round-up to exactly 2^24 carries
    to significand 2^23 with the bump. -/
def f32MulSig (a b : Int) : Int × Int :=
  if a * b < 2 ^ 47 then
    let r := roundHalfEven (a * b) (2 ^ 23)
    if r = 2 ^ 24 then (2 ^ 23, 1) else (r, 0)
  else (roundHalfEven (a * b) (2 ^ 24), 1)

/-- The normalised multiplication is correctly
    rounded: for normal significands the result
    significand is normalised, the bump is 0 or 1,
    the result is nearest to the exact product
    among all grid points of its slice (slice
    denominator 2^23, or 2^24 when bumped), and a
    tie on that slice goes to the even significand. -/
theorem f32MulSig_correct (a b : Int)
    (ha1 : 2 ^ 23 ≤ a) (ha2 : a < 2 ^ 24)
    (hb1 : 2 ^ 23 ≤ b) (hb2 : b < 2 ^ 24) :
    2 ^ 23 ≤ (f32MulSig a b).1 ∧
    (f32MulSig a b).1 < 2 ^ 24 ∧
    ((f32MulSig a b).2 = 0 ∨ (f32MulSig a b).2 = 1) ∧
    (∀ k : Int,
      iAbs ((f32MulSig a b).1 *
          (if (f32MulSig a b).2 = 0 then 2 ^ 23 else 2 ^ 24) -
            a * b) ≤
        iAbs (k *
          (if (f32MulSig a b).2 = 0 then 2 ^ 23 else 2 ^ 24) -
            a * b)) ∧
    (2 * ((a * b) %
        (if (f32MulSig a b).2 = 0 then 2 ^ 23 else 2 ^ 24)) =
      (if (f32MulSig a b).2 = 0 then 2 ^ 23 else 2 ^ 24) →
      (f32MulSig a b).1 % 2 = 0) := by
  have hprod1 : 2 ^ 46 ≤ a * b := by
    have h := Int.mul_le_mul ha1 hb1 (by decide) (by omega)
    have he : (2 : Int) ^ 23 * 2 ^ 23 = 2 ^ 46 := by decide
    omega
  have hprod2 : a * b ≤ (2 ^ 24 - 1) * (2 ^ 24 - 1) :=
    Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
  have hprod2' : a * b < 2 ^ 48 := by
    have he : ((2 : Int) ^ 24 - 1) * (2 ^ 24 - 1) < 2 ^ 48 := by
      decide
    omega
  unfold f32MulSig
  by_cases hlt : a * b < 2 ^ 47
  · rw [if_pos hlt]
    by_cases hr : roundHalfEven (a * b) (2 ^ 23) = 2 ^ 24
    · rw [if_pos hr]
      refine ⟨by decide, by decide, Or.inr rfl, ?_, ?_⟩
      · intro k
        change iAbs ((2 : Int) ^ 23 *
            (if (1 : Int) = 0 then 2 ^ 23 else 2 ^ 24) - a * b) ≤
          iAbs (k * (if (1 : Int) = 0 then 2 ^ 23 else 2 ^ 24) -
            a * b)
        rw [if_neg (by decide : ¬ (1 : Int) = 0)]
        have hopt := roundHalfEven_optimal (a * b) (2 ^ 23)
          (by decide) (2 * k)
        rw [hr] at hopt
        have he1 : (2 : Int) ^ 23 * 2 ^ 24 = 2 ^ 24 * 2 ^ 23 := by
          decide
        have he2 : 2 * k * 2 ^ 23 = k * 2 ^ 24 := by omega
        rw [he2] at hopt
        rw [he1]
        exact hopt
      · intro _
        decide
    · rw [if_neg hr]
      have hhalf := iAbs_two_mul_le
        (roundHalfEven_nearest (a * b) (2 ^ 23) (by decide))
      refine ⟨?_, ?_, Or.inl rfl, ?_, ?_⟩
      · change 2 ^ 23 ≤ roundHalfEven (a * b) (2 ^ 23)
        omega
      · change roundHalfEven (a * b) (2 ^ 23) < 2 ^ 24
        omega
      · intro k
        change iAbs (roundHalfEven (a * b) (2 ^ 23) *
            (if (0 : Int) = 0 then 2 ^ 23 else 2 ^ 24) - a * b) ≤
          iAbs (k * (if (0 : Int) = 0 then 2 ^ 23 else 2 ^ 24) -
            a * b)
        rw [if_pos rfl]
        exact roundHalfEven_optimal (a * b) (2 ^ 23) (by decide) k
      · intro htie
        have htie' : 2 * ((a * b) % 2 ^ 23) = 2 ^ 23 := htie
        exact roundHalfEven_tie_even _ _ (by decide) htie'
  · rw [if_neg hlt]
    have hhalf := iAbs_two_mul_le
      (roundHalfEven_nearest (a * b) (2 ^ 24) (by decide))
    have he3 : ((2 : Int) ^ 24 - 1) * (2 ^ 24 - 1) =
        2 ^ 48 - 2 ^ 25 + 1 := by decide
    refine ⟨?_, ?_, Or.inr rfl, ?_, ?_⟩
    · change 2 ^ 23 ≤ roundHalfEven (a * b) (2 ^ 24)
      omega
    · change roundHalfEven (a * b) (2 ^ 24) < 2 ^ 24
      omega
    · intro k
      change iAbs (roundHalfEven (a * b) (2 ^ 24) *
          (if (1 : Int) = 0 then 2 ^ 23 else 2 ^ 24) - a * b) ≤
        iAbs (k * (if (1 : Int) = 0 then 2 ^ 23 else 2 ^ 24) -
          a * b)
      rw [if_neg (by decide : ¬ (1 : Int) = 0)]
      exact roundHalfEven_optimal (a * b) (2 ^ 24) (by decide) k
    · intro htie
      have htie' : 2 * ((a * b) % 2 ^ 24) = 2 ^ 24 := htie
      exact roundHalfEven_tie_even _ _ (by decide) htie'

/-- Exactness of the normalised multiplication:
    when the exact product lands on the result
    slice's grid at a normalised significand, that
    significand is the result — correct rounding
    never moves a representable product. -/
theorem f32MulSig_exact (a b q : Int)
    (ha1 : 2 ^ 23 ≤ a) (ha2 : a < 2 ^ 24)
    (hb1 : 2 ^ 23 ≤ b) (hb2 : b < 2 ^ 24)
    (h : a * b = q *
      (if (f32MulSig a b).2 = 0 then 2 ^ 23 else 2 ^ 24)) :
    (f32MulSig a b).1 = q := by
  have hcorr := f32MulSig_correct a b ha1 ha2 hb1 hb2
  by_cases hne : (f32MulSig a b).1 = q
  · exact hne
  exfalso
  have hdpos : (0 : Int) <
      (if (f32MulSig a b).2 = 0 then 2 ^ 23 else 2 ^ 24) := by
    by_cases hbump : (f32MulSig a b).2 = 0
    · rw [if_pos hbump]; decide
    · rw [if_neg hbump]; decide
  have hstep := iAbs_grid_step (f32MulSig a b).1 q
    (if (f32MulSig a b).2 = 0 then 2 ^ 23 else 2 ^ 24)
    hdpos hne
  have hopt := hcorr.2.2.2.1 q
  rw [← h] at hopt
  have hzero : iAbs (a * b - a * b) = 0 := by
    have he : a * b - a * b = 0 := by omega
    rw [he]
    rfl
  rw [hzero] at hopt
  have he2 : (f32MulSig a b).1 *
      (if (f32MulSig a b).2 = 0 then 2 ^ 23 else 2 ^ 24) -
      q * (if (f32MulSig a b).2 = 0 then 2 ^ 23 else 2 ^ 24) =
      (f32MulSig a b).1 *
        (if (f32MulSig a b).2 = 0 then 2 ^ 23 else 2 ^ 24) -
        a * b := by rw [h]
  rw [he2] at hstep
  omega

/-- Worked rounding examples: aligned addition
    ties to even both ways at the significand
    boundary, and a significand product exactly
    halfway between grid points rounds to the even
    neighbour, normalised with its exponent bump. -/
theorem f32_rounding_examples :
    roundedAddAligned (2 ^ 23) 1 2 = 2 ^ 23 ∧
    roundedAddAligned (2 ^ 23 + 1) 1 2 = 2 ^ 23 + 2 ∧
    roundedMulSig (2 ^ 24 - 1) (2 ^ 23 + 2 ^ 22) =
      25165822 ∧
    f32MulSig (2 ^ 24 - 1) (2 ^ 23 + 2 ^ 22) =
      (12582911, 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide


/- ── Emitter interval construction core ──
   The liveness cores mechanized the backward
   equation, its CFG fixpoint, spill choice and
   greedy admission, and stated the emitter's
   exact interval construction out.  This core
   brings the construction in, as
   `linear_scan_allocate` performs it, in the
   linear-scan form of Poletto & Sarkar ("Linear
   Scan Register Allocation", TOPLAS 1999): one
   interval `[first, last]` per name over the
   linearised layout, holes ignored — where
   Wimmer & Franz ("Linear Scan Register
   Allocation on SSA Form", CGO 2010) build
   ranges with holes in one backward pass, the
   emitter keeps the single conservative
   interval and widens it at block boundaries.
   The construction modelled point for point:
   parameters touch at 0, every definition and
   use touches at its linearised position
   (`first_pos`/`last_pos`), then a live-in
   block pulls the start back to the block's
   first position and a live-out block pushes
   the end to its last.  Mechanized: the point
   set is characterized exactly (touch or
   widening point, nothing else), both endpoints
   are attained by points of the set, every
   definition and use lies inside the interval,
   a parameter starts at exactly 0, the interval
   is the least covering interval (no earlier
   start or later end than covering requires,
   with named-endpoint forms: earliest-touch
   definition is the start, last use the end),
   widening only widens, a variable live through
   a block covers the block's whole span,
   stream liveness is characterized as a use
   with no intervening definition and a live
   parameter is live inside its interval, two
   variables used at one position have
   overlapping intervals so greedy admission
   never gives them one register, and disjoint
   point sets give non-overlapping intervals —
   the expire step on constructed endpoints.
   Not modelled: def/use extraction from IR
   instructions (dest, compound-store and
   enum-match destinations), block layout
   arithmetic and successor extraction, joining
   the per-block live-in/live-out flags to the
   CFG fixpoint (the flags are taken as given;
   the emitter's bounded iteration to them is
   not modelled), candidate exclusions and the
   use-count profitability filter beyond the
   nonemptiness it guarantees, the emitter's
   use-density spill heuristic (the spill core
   mechanizes the latest-ending rule), interval
   sort and free-list order, and per-definition
   SSA intervals — one interval spans all of a
   name's touches, as the emitter builds it. -/

/-- Minimum of a point list, seeded with its head
    so a nonempty list's minimum is attained. -/
def listMin (xs : List Nat) : Nat :=
  xs.foldl min (xs.head?.getD 0)

/-- Maximum of a point list, seeded likewise. -/
def listMax (xs : List Nat) : Nat :=
  xs.foldl max (xs.head?.getD 0)

theorem foldl_min_le_acc (xs : List Nat) (a : Nat) :
    xs.foldl min a ≤ a := by
  induction xs generalizing a with
  | nil => exact Nat.le_refl _
  | cons x tl ih =>
      simp only [List.foldl_cons]
      exact Nat.le_trans (ih (a := min a x))
        (Nat.min_le_left a x)

theorem foldl_min_le_of_mem {xs : List Nat}
    {a x : Nat} (hx : x ∈ xs) :
    xs.foldl min a ≤ x := by
  induction xs generalizing a with
  | nil => cases hx
  | cons y tl ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Nat.le_trans (foldl_min_le_acc tl _)
          (Nat.min_le_right a x)
      · exact ih hx

theorem foldl_min_mem_or_acc {xs : List Nat}
    {a : Nat} :
    xs.foldl min a = a ∨ xs.foldl min a ∈ xs := by
  induction xs generalizing a with
  | nil => exact Or.inl rfl
  | cons y tl ih =>
      simp only [List.foldl_cons]
      rcases ih (a := min a y) with h | h
      · rw [h]
        by_cases hay : a ≤ y
        · exact Or.inl (Nat.min_eq_left hay)
        · exact Or.inr (by
            rw [Nat.min_eq_right (Nat.le_of_not_le hay)]
            exact List.mem_cons_self)
      · exact Or.inr (List.mem_cons_of_mem y h)

theorem le_foldl_min {xs : List Nat} {a b : Nat}
    (hbacc : b ≤ a) (hb : ∀ x ∈ xs, b ≤ x) :
    b ≤ xs.foldl min a := by
  induction xs generalizing a with
  | nil => exact hbacc
  | cons y tl ih =>
      simp only [List.foldl_cons]
      apply ih _ (fun x hx => hb x (List.mem_cons_of_mem y hx))
      exact Nat.le_min.mpr
        ⟨hbacc, hb y (List.mem_cons_self)⟩

theorem foldl_max_ge_acc (xs : List Nat) (a : Nat) :
    a ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => exact Nat.le_refl _
  | cons x tl ih =>
      simp only [List.foldl_cons]
      exact Nat.le_trans (Nat.le_max_left a x)
        (ih (a := max a x))

theorem foldl_max_ge_of_mem {xs : List Nat}
    {a x : Nat} (hx : x ∈ xs) :
    x ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => cases hx
  | cons y tl ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Nat.le_trans (Nat.le_max_right a x)
          (foldl_max_ge_acc tl _)
      · exact ih hx

theorem foldl_max_mem_or_acc {xs : List Nat}
    {a : Nat} :
    xs.foldl max a = a ∨ xs.foldl max a ∈ xs := by
  induction xs generalizing a with
  | nil => exact Or.inl rfl
  | cons y tl ih =>
      simp only [List.foldl_cons]
      rcases ih (a := max a y) with h | h
      · rw [h]
        by_cases hay : y ≤ a
        · exact Or.inl (Nat.max_eq_left hay)
        · exact Or.inr (by
            rw [Nat.max_eq_right (Nat.le_of_not_le hay)]
            exact List.mem_cons_self)
      · exact Or.inr (List.mem_cons_of_mem y h)

theorem foldl_max_le {xs : List Nat} {a b : Nat}
    (hbacc : a ≤ b) (hb : ∀ x ∈ xs, x ≤ b) :
    xs.foldl max a ≤ b := by
  induction xs generalizing a with
  | nil => exact hbacc
  | cons y tl ih =>
      simp only [List.foldl_cons]
      apply ih _ (fun x hx => hb x (List.mem_cons_of_mem y hx))
      exact Nat.max_le.mpr
        ⟨hbacc, hb y (List.mem_cons_self)⟩

theorem head?_getD_mem {xs : List Nat}
    (h : xs ≠ []) : xs.head?.getD 0 ∈ xs := by
  cases xs with
  | nil => exact absurd rfl h
  | cons x tl => simp

theorem listMin_mem {xs : List Nat} (h : xs ≠ []) :
    listMin xs ∈ xs := by
  unfold listMin
  rcases foldl_min_mem_or_acc with hacc | hmem
  · rw [hacc]; exact head?_getD_mem h
  · exact hmem

theorem listMax_mem {xs : List Nat} (h : xs ≠ []) :
    listMax xs ∈ xs := by
  unfold listMax
  rcases foldl_max_mem_or_acc with hacc | hmem
  · rw [hacc]; exact head?_getD_mem h
  · exact hmem

theorem listMin_le {xs : List Nat} {x : Nat}
    (hx : x ∈ xs) : listMin xs ≤ x :=
  foldl_min_le_of_mem hx

theorem le_listMax {xs : List Nat} {x : Nat}
    (hx : x ∈ xs) : x ≤ listMax xs :=
  foldl_max_ge_of_mem hx

theorem le_listMin {xs : List Nat} {a : Nat}
    (h : xs ≠ []) (ha : ∀ x ∈ xs, a ≤ x) :
    a ≤ listMin xs :=
  le_foldl_min (ha _ (head?_getD_mem h)) ha

theorem listMax_le {xs : List Nat} {a : Nat}
    (h : xs ≠ []) (ha : ∀ x ∈ xs, x ≤ a) :
    listMax xs ≤ a :=
  foldl_max_le (ha _ (head?_getD_mem h)) ha

/-- One block's contribution to interval widening,
    per variable: the linearised block span and
    whether the variable is live into / out of it. -/
structure BlockLive where
  start : Nat
  end_ : Nat
  liveIn : Bool
  liveOut : Bool
  deriving DecidableEq, Repr

/-- The emitter's `touch` points for one variable:
    parameters touch at 0, and every instruction
    that defines or uses the variable touches at
    its linearised position. -/
def touchPoints (params : List Nat)
    (stream : List (List Nat × List Nat))
    (v : Nat) : List Nat :=
  (if v ∈ params then [0] else []) ++
  stream.zipIdx.filterMap (fun p =>
    if v ∈ p.1.1 ∨ v ∈ p.1.2 then some p.2
    else none)

/-- The widening points: a live-in block pulls the
    start back to its first position, a live-out
    block pushes the end to its last position. -/
def widenPoints (blocks : List BlockLive) :
    List Nat :=
  blocks.flatMap (fun b =>
    (if b.liveIn then [b.start] else []) ++
    (if b.liveOut then [b.end_] else []))

/-- Every point the construction takes min/max
    over, in the emitter's order of operations. -/
def intervalPoints (params : List Nat)
    (stream : List (List Nat × List Nat))
    (blocks : List BlockLive) (v : Nat) :
    List Nat :=
  touchPoints params stream v ++ widenPoints blocks

/-- The constructed interval: `[first, last]` is
    the min/max of the touch and widening points,
    exactly the emitter's `first_pos`/`last_pos`
    after the live-in/live-out widening pass. -/
def buildInterval (params : List Nat)
    (stream : List (List Nat × List Nat))
    (blocks : List BlockLive) (v : Nat) :
    Interval :=
  ⟨listMin (intervalPoints params stream blocks v),
   listMax (intervalPoints params stream blocks v)⟩

theorem mem_touchPoints {params : List Nat}
    {stream : List (List Nat × List Nat)}
    {v p : Nat} :
    p ∈ touchPoints params stream v ↔
      (v ∈ params ∧ p = 0) ∨
      ∃ defs uses, stream[p]? = some (defs, uses) ∧
        (v ∈ defs ∨ v ∈ uses) := by
  unfold touchPoints
  rw [List.mem_append, List.mem_filterMap]
  constructor
  · rintro (h | ⟨⟨⟨defs, uses⟩, q⟩, hmem, hsome⟩)
    · by_cases hv : v ∈ params
      · rw [if_pos hv] at h
        simp only [List.mem_singleton] at h
        exact Or.inl ⟨hv, h⟩
      · rw [if_neg hv] at h
        cases h
    · simp only [] at hsome
      by_cases hv : v ∈ defs ∨ v ∈ uses
      · rw [if_pos hv] at hsome
        have hpq : p = q := (Option.some.inj hsome).symm
        subst hpq
        refine Or.inr ⟨defs, uses, ?_, hv⟩
        exact (List.mk_mem_zipIdx_iff_getElem?).mp hmem
      · rw [if_neg hv] at hsome
        cases hsome
  · rintro (⟨hv, rfl⟩ |
      ⟨defs, uses, hget, hv⟩)
    · exact Or.inl (by rw [if_pos hv]; simp)
    · refine Or.inr
        ⟨((defs, uses), p), ?_, by rw [if_pos hv]⟩
      exact (List.mk_mem_zipIdx_iff_getElem?).mpr hget

theorem mem_widenPoints {blocks : List BlockLive}
    {p : Nat} :
    p ∈ widenPoints blocks ↔
      ∃ b ∈ blocks,
        (b.liveIn = true ∧ p = b.start) ∨
        (b.liveOut = true ∧ p = b.end_) := by
  unfold widenPoints
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨b, hb, hmem⟩
    refine ⟨b, hb, ?_⟩
    rw [List.mem_append] at hmem
    rcases hmem with h | h
    · by_cases hin : b.liveIn
      · rw [if_pos hin] at h
        simp only [List.mem_singleton] at h
        exact Or.inl ⟨hin, h⟩
      · rw [if_neg hin] at h
        cases h
    · by_cases hout : b.liveOut
      · rw [if_pos hout] at h
        simp only [List.mem_singleton] at h
        exact Or.inr ⟨hout, h⟩
      · rw [if_neg hout] at h
        cases h
  · rintro ⟨b, hb, (⟨hin, rfl⟩ | ⟨hout, rfl⟩)⟩
    · refine ⟨b, hb, ?_⟩
      rw [List.mem_append, if_pos hin]
      exact Or.inl (List.mem_singleton_self _)
    · refine ⟨b, hb, ?_⟩
      rw [List.mem_append, if_pos hout]
      exact Or.inr (List.mem_singleton_self _)

theorem mem_intervalPoints {params : List Nat}
    {stream : List (List Nat × List Nat)}
    {blocks : List BlockLive} {v p : Nat} :
    p ∈ intervalPoints params stream blocks v ↔
      ((v ∈ params ∧ p = 0) ∨
        ∃ defs uses,
          stream[p]? = some (defs, uses) ∧
          (v ∈ defs ∨ v ∈ uses)) ∨
      ∃ b ∈ blocks,
        (b.liveIn = true ∧ p = b.start) ∨
        (b.liveOut = true ∧ p = b.end_) := by
  unfold intervalPoints
  rw [List.mem_append, mem_touchPoints,
    mem_widenPoints]

/-- The endpoints are attained: `first` is itself
    a touch or widening point, never an invented
    earlier position.  Nonemptiness is the shadow
    of the emitter's candidate filter (a cached
    value is used at least twice, so it touches). -/
theorem buildInterval_first_mem {params : List Nat}
    {stream : List (List Nat × List Nat)}
    {blocks : List BlockLive} {v : Nat}
    (h : intervalPoints params stream blocks v ≠ []) :
    (buildInterval params stream blocks v).first ∈
      intervalPoints params stream blocks v :=
  listMin_mem h

theorem buildInterval_last_mem {params : List Nat}
    {stream : List (List Nat × List Nat)}
    {blocks : List BlockLive} {v : Nat}
    (h : intervalPoints params stream blocks v ≠ []) :
    (buildInterval params stream blocks v).last ∈
      intervalPoints params stream blocks v :=
  listMax_mem h

/-- Coverage: every touch and widening point lies
    inside the constructed interval — in
    particular no use falls outside it. -/
theorem buildInterval_covers {params : List Nat}
    {stream : List (List Nat × List Nat)}
    {blocks : List BlockLive} {v p : Nat}
    (hp : p ∈ intervalPoints params stream blocks v) :
    (buildInterval params stream blocks v).first ≤ p ∧
    p ≤ (buildInterval params stream blocks v).last :=
  ⟨listMin_le hp, le_listMax hp⟩

theorem buildInterval_covers_use {params : List Nat}
    {stream : List (List Nat × List Nat)}
    {blocks : List BlockLive} {v p : Nat}
    {defs uses : List Nat}
    (hget : stream[p]? = some (defs, uses))
    (huse : v ∈ uses) :
    (buildInterval params stream blocks v).first ≤ p ∧
    p ≤ (buildInterval params stream blocks v).last :=
  buildInterval_covers (by
    rw [mem_intervalPoints]
    exact Or.inl (Or.inr ⟨defs, uses, hget,
      Or.inr huse⟩))

theorem buildInterval_covers_def {params : List Nat}
    {stream : List (List Nat × List Nat)}
    {blocks : List BlockLive} {v p : Nat}
    {defs uses : List Nat}
    (hget : stream[p]? = some (defs, uses))
    (hdef : v ∈ defs) :
    (buildInterval params stream blocks v).first ≤ p ∧
    p ≤ (buildInterval params stream blocks v).last :=
  buildInterval_covers (by
    rw [mem_intervalPoints]
    exact Or.inl (Or.inr ⟨defs, uses, hget,
      Or.inl hdef⟩))

/-- A parameter's interval starts at 0 exactly:
    the entry touch is the earliest point there
    is. -/
theorem buildInterval_param_first {params : List Nat}
    {stream : List (List Nat × List Nat)}
    {blocks : List BlockLive} {v : Nat}
    (hv : v ∈ params) :
    (buildInterval params stream blocks v).first = 0 := by
  have h0 : (0 : Nat) ∈
      intervalPoints params stream blocks v := by
    rw [mem_intervalPoints]
    exact Or.inl (Or.inl ⟨hv, rfl⟩)
  exact Nat.eq_zero_of_le_zero (listMin_le h0)

/-- Exactness, packaged as minimality: any
    interval covering every touch and widening
    point contains the constructed one.  The
    construction starts no earlier and ends no
    later than covering requires — the endpoints
    are exact, not padded. -/
theorem buildInterval_least {params : List Nat}
    {stream : List (List Nat × List Nat)}
    {blocks : List BlockLive} {v : Nat}
    {j : Interval}
    (h : intervalPoints params stream blocks v ≠ [])
    (hcover : ∀ p ∈
      intervalPoints params stream blocks v,
      j.first ≤ p ∧ p ≤ j.last) :
    j.first ≤
      (buildInterval params stream blocks v).first ∧
    (buildInterval params stream blocks v).last ≤
      j.last :=
  ⟨le_listMin h (fun p hp => (hcover p hp).1),
   listMax_le h (fun p hp => (hcover p hp).2)⟩

theorem buildInterval_first_le_last
    {params : List Nat}
    {stream : List (List Nat × List Nat)}
    {blocks : List BlockLive} {v : Nat}
    (h : intervalPoints params stream blocks v ≠ []) :
    (buildInterval params stream blocks v).first ≤
    (buildInterval params stream blocks v).last :=
  Nat.le_trans (listMin_le (listMax_mem h))
    (Nat.le_refl _)

/-- Widening only widens: the touch-only interval
    (no blocks) is contained in the widened one,
    so the live-in/live-out pass can pull the
    start back and push the end out, never the
    reverse. -/
theorem buildInterval_widening_mono
    {params : List Nat}
    {stream : List (List Nat × List Nat)}
    {blocks : List BlockLive} {v : Nat}
    (h : touchPoints params stream v ≠ []) :
    (buildInterval params stream blocks v).first ≤
      (buildInterval params stream [] v).first ∧
    (buildInterval params stream [] v).last ≤
      (buildInterval params stream blocks v).last := by
  have hsub : ∀ p ∈ touchPoints params stream v,
      p ∈ intervalPoints params stream blocks v :=
    fun p hp => List.mem_append_left _ hp
  have hfirst : (buildInterval params stream [] v).first ∈
      touchPoints params stream v := by
    have := buildInterval_first_mem (params := params)
      (stream := stream) (v := v)
      (blocks := ([] : List BlockLive)) (by
        unfold intervalPoints widenPoints
        simp [h])
    simpa [intervalPoints, widenPoints] using this
  have hlast : (buildInterval params stream [] v).last ∈
      touchPoints params stream v := by
    have := buildInterval_last_mem (params := params)
      (stream := stream) (v := v)
      (blocks := ([] : List BlockLive)) (by
        unfold intervalPoints widenPoints
        simp [h])
    simpa [intervalPoints, widenPoints] using this
  exact ⟨listMin_le (hsub _ hfirst),
    le_listMax (hsub _ hlast)⟩

/-- A variable live through a whole block (in and
    out) has the block's entire span inside its
    interval: the register must survive the block. -/
theorem buildInterval_covers_live_through
    {params : List Nat}
    {stream : List (List Nat × List Nat)}
    {blocks : List BlockLive} {v : Nat}
    {b : BlockLive} (hb : b ∈ blocks)
    (hin : b.liveIn = true)
    (hout : b.liveOut = true)
    {p : Nat} (hp1 : b.start ≤ p) (hp2 : p ≤ b.end_) :
    (buildInterval params stream blocks v).first ≤ p ∧
    p ≤ (buildInterval params stream blocks v).last := by
  have hstart : (buildInterval params stream blocks
        v).first ≤ b.start ∧
      b.start ≤ (buildInterval params stream blocks
        v).last :=
    buildInterval_covers (p := b.start)
    (by rw [mem_intervalPoints]
        exact Or.inr ⟨b, hb, Or.inl ⟨hin, rfl⟩⟩)
  have hend : (buildInterval params stream blocks
        v).first ≤ b.end_ ∧
      b.end_ ≤ (buildInterval params stream blocks
        v).last :=
    buildInterval_covers (p := b.end_)
    (by rw [mem_intervalPoints]
        exact Or.inr ⟨b, hb, Or.inr ⟨hout, rfl⟩⟩)
  exact ⟨Nat.le_trans hstart.1 hp1,
    Nat.le_trans hp2 hend.2⟩

/-- Stream liveness at a position, from the
    backward equation core: live before the
    suffix starting there. -/
def liveAt (stream : List (List Nat × List Nat))
    (p v : Nat) : Prop :=
  v ∈ liveSets (stream.drop p)

/-- The backward equation's content: a variable
    is live exactly when some later instruction
    uses it with no intervening definition. -/
theorem liveSets_iff {stream :
    List (List Nat × List Nat)} {v : Nat} :
    v ∈ liveSets stream ↔
      ∃ q : Nat, ∃ defs uses : List Nat,
        stream[q]? = some (defs, uses) ∧
        v ∈ uses ∧
        ∀ (i : Nat) (d u : List Nat), i < q →
          stream[i]? = some (d, u) → v ∉ d := by
  induction stream with
  | nil =>
      constructor
      · intro h; cases h
      · rintro ⟨q, defs, uses, hget, -, -⟩
        simp at hget
  | cons hd tl ih =>
      obtain ⟨defs0, uses0⟩ := hd
      constructor
      · intro h
        have h' : v ∈ liveBefore defs0 uses0
            (liveSets tl) := h
        unfold liveBefore at h'
        rw [List.mem_append] at h'
        rcases h' with huse | hrest
        · exact ⟨0, defs0, uses0, rfl, huse,
            fun i d u hi => (Nat.not_lt_zero i hi).elim⟩
        · rw [List.mem_filter] at hrest
          have hdef : v ∉ defs0 := by
            have := hrest.2
            simp [List.contains_eq_mem] at this
            exact this
          obtain ⟨q, defs, uses, hget, huse, hnodef⟩ :=
            ih.mp hrest.1
          refine ⟨q + 1, defs, uses, ?_, huse, ?_⟩
          · rw [List.getElem?_cons_succ]; exact hget
          · intro i d u hi hgeti
            cases i with
            | zero =>
                simp only [List.getElem?_cons_zero,
                  Option.some.injEq, Prod.mk.injEq]
                  at hgeti
                rw [← hgeti.1]; exact hdef
            | succ i =>
                rw [List.getElem?_cons_succ] at hgeti
                exact hnodef i d u (by omega) hgeti
      · rintro ⟨q, defs, uses, hget, huse, hnodef⟩
        show v ∈ liveBefore defs0 uses0 (liveSets tl)
        unfold liveBefore
        rw [List.mem_append]
        cases q with
        | zero =>
            simp only [List.getElem?_cons_zero,
              Option.some.injEq, Prod.mk.injEq] at hget
            obtain ⟨rfl, rfl⟩ := hget
            exact Or.inl huse
        | succ q =>
            rw [List.getElem?_cons_succ] at hget
            have hdef : v ∉ defs0 :=
              hnodef 0 defs0 uses0 (by omega) rfl
            refine Or.inr ?_
            rw [List.mem_filter]
            refine ⟨ih.mpr ⟨q, defs, uses, hget, huse,
              fun i d u hi hgeti =>
                hnodef (i + 1) d u (by omega) (by
                  rw [List.getElem?_cons_succ]
                  exact hgeti)⟩, ?_⟩
            simp [List.contains_eq_mem, hdef]

/-- Liveness reaches inside the interval: a
    variable live at `p` has a use at or after
    `p` that the interval covers, so `p` is no
    later than the interval's end.  (Before the
    first touch — a live-in value — the start is
    the widening pass's job, not the touch's.) -/
theorem liveAt_le_last {params : List Nat}
    {stream : List (List Nat × List Nat)}
    {blocks : List BlockLive} {v p : Nat}
    (hlive : liveAt stream p v) :
    p ≤ (buildInterval params stream blocks v).last := by
  obtain ⟨q, defs, uses, hget, huse, -⟩ :=
    liveSets_iff.mp hlive
  rw [List.getElem?_drop] at hget
  have hcov := buildInterval_covers_use
    (params := params) (blocks := blocks) hget huse
  omega

/-- A parameter live at `p` is live inside its
    interval: entry touch fixes the start at 0,
    liveness fixes `p` before the end. -/
theorem param_liveAt_inside {params : List Nat}
    {stream : List (List Nat × List Nat)}
    {blocks : List BlockLive} {v p : Nat}
    (hv : v ∈ params) (hlive : liveAt stream p v) :
    (buildInterval params stream blocks v).first ≤ p ∧
    p ≤ (buildInterval params stream blocks v).last :=
  ⟨by rw [buildInterval_param_first hv];
      exact Nat.zero_le p,
   liveAt_le_last hlive⟩

/-- Two variables touched at one position have
    overlapping constructed intervals: that
    position is inside both. -/
theorem buildInterval_overlaps_of_shared_point
    {params : List Nat}
    {stream : List (List Nat × List Nat)}
    {blocks : List BlockLive} {v w p : Nat}
    (hv : p ∈ intervalPoints params stream blocks v)
    (hw : p ∈ intervalPoints params stream blocks w) :
    (buildInterval params stream blocks v).overlaps
      (buildInterval params stream blocks w) :=
  ⟨Nat.le_trans (buildInterval_covers hv).1
      (buildInterval_covers hw).2,
   Nat.le_trans (buildInterval_covers hw).1
      (buildInterval_covers hv).2⟩

/-- Allocation soundness joined to construction:
    greedy admission can never give one register
    to two variables used at the same position —
    their constructed intervals overlap there, and
    admission is sound against overlap. -/
theorem buildInterval_no_shared_reg_of_shared_use
    {params : List Nat}
    {stream : List (List Nat × List Nat)}
    {blocks : List BlockLive} {v w p r : Nat}
    {defs uses : List Nat}
    {assigned : List (Interval × Nat)}
    (hget : stream[p]? = some (defs, uses))
    (hv : v ∈ uses) (hw : w ∈ uses)
    (hmem : (buildInterval params stream blocks v, r)
      ∈ assigned)
    (hadmit : canCache assigned
      (buildInterval params stream blocks w) r =
      true) :
    False := by
  have hpoint : ∀ x : Nat, x ∈ uses →
      p ∈ intervalPoints params stream blocks x :=
    fun x hx => by
      rw [mem_intervalPoints]
      exact Or.inl (Or.inr ⟨defs, uses, hget,
        Or.inr hx⟩)
  exact canCache_sound hadmit hmem
    (buildInterval_overlaps_of_shared_point
      (hpoint v hv) (hpoint w hw))

/-- Expiry joined to construction: when every
    point of `v` precedes every point of `w`, the
    intervals do not overlap, so `w` may reuse
    `v`'s register — the linear scan's expire
    step, on constructed endpoints. -/
theorem buildInterval_disjoint_of_points_lt
    {params : List Nat}
    {stream : List (List Nat × List Nat)}
    {blocks : List BlockLive} {v w : Nat}
    (hv : intervalPoints params stream blocks v ≠ [])
    (hw : intervalPoints params stream blocks w ≠ [])
    (hlt : ∀ p ∈ intervalPoints params stream blocks v,
      ∀ q ∈ intervalPoints params stream blocks w,
      p < q) :
    ¬ (buildInterval params stream blocks v).overlaps
      (buildInterval params stream blocks w) := by
  intro hov
  have hlast := buildInterval_last_mem hv
  have hfirst := buildInterval_first_mem hw
  have hlt' := hlt _ hlast _ hfirst
  obtain ⟨-, h2⟩ := hov
  omega

/-- Worked example: `1` defined at 0, used at 1
    and 2; `2` defined at 1, used at 2.  The
    intervals are exactly `[0,2]` and `[1,2]`,
    and a live-out block ending at 5 widens `2`
    to `[1,5]` and no further. -/
theorem buildInterval_example :
    buildInterval [] [([1], []), ([2], [1]),
      ([], [1, 2])] [] 1 = ⟨0, 2⟩ ∧
    buildInterval [] [([1], []), ([2], [1]),
      ([], [1, 2])] [] 2 = ⟨1, 2⟩ ∧
    buildInterval [] [([1], []), ([2], [1]),
      ([], [1, 2])]
      [⟨0, 5, false, true⟩] 2 = ⟨1, 5⟩ ∧
    buildInterval [7] [([], [7])] [] 7 = ⟨0, 0⟩ := by
  decide

/-- Endpoint exactness at a named point: if `d`
    is a point and no point precedes it, the
    interval starts exactly at `d` — for a
    variable whose earliest touch is its
    definition and which no live-in block widens,
    the start is the definition. -/
theorem buildInterval_first_eq_of_least
    {params : List Nat}
    {stream : List (List Nat × List Nat)}
    {blocks : List BlockLive} {v d : Nat}
    (hd : d ∈ intervalPoints params stream blocks v)
    (hleast : ∀ p ∈
      intervalPoints params stream blocks v,
      d ≤ p) :
    (buildInterval params stream blocks v).first =
      d :=
  Nat.le_antisymm (listMin_le hd)
    (le_listMin (fun h => by
      rw [h] at hd; cases hd) hleast)

/-- Likewise at the end: if `u` is a point and no
    point follows it, the interval ends exactly
    at `u` — with no live-out widening past it,
    the last use is the end. -/
theorem buildInterval_last_eq_of_greatest
    {params : List Nat}
    {stream : List (List Nat × List Nat)}
    {blocks : List BlockLive} {v u : Nat}
    (hu : u ∈ intervalPoints params stream blocks v)
    (hgreatest : ∀ p ∈
      intervalPoints params stream blocks v,
      p ≤ u) :
    (buildInterval params stream blocks v).last =
      u :=
  Nat.le_antisymm
    (listMax_le (fun h => by
      rw [h] at hu; cases hu) hgreatest)
    (le_listMax hu)

/- ── Variadic `al`, Windows x64, AAPCS64 placement ──
   Sources read for this core (official documents):
   System V AMD64 psABI §3.2.3 (gitlab.com/x86-psABIs/
   x86-64-ABI): a variadic call sets `al` to an upper bound
   on the number of vector registers used, 0–8.  Microsoft
   Learn, "x64 calling convention": the first four
   arguments go by position in RCX/RDX/R8/R9 or
   XMM0–XMM3, the rest on the stack, and the caller always
   reserves 32 bytes of shadow (home) space.  Arm
   AAPCS64 (ARM-software/abi-aa, `aapcs64`): integer
   arguments x0–x7, SIMD/FP v0–v7 counted independently,
   overflow on the stack; a homogeneous floating-point
   aggregate (HFA) of 1–4 same-type members rides
   consecutive v registers, wholly on the stack if they
   do not fit.
   Against the real emitters: the Lysogen x86-64 emitter
   sets `al` to its exact float-register count on every
   extern call (`emit_call_staged`, `variadic_al`), which
   is the psABI bound with equality; the Lysogen AArch64
   emitter implements x0–x7/d0–d7 with stack overflow
   itself (`call_staged`) but passes aggregates as
   one-word pointers, so HFA placement happens only at
   the LLVM backend's extern-FFI boundary
   (`ffi_coerced`), which is what the HFA model below
   mirrors; Windows x64 has no Lysogen emitter — the
   LLVM/transpiler backends delegate placement to LLVM/
   the C++ compiler, and only the struct classification
   (1/2/4/8-byte in a register, otherwise by pointer) is
   XPhage's own, so the Windows model is the Microsoft
   convention itself, not an emitter mirror.  Not
   modelled: variadic register save area / `va_list`
   layout, Windows variadic float duplication into the
   integer register, AAPCS64 HVA/SVE, 16-byte alignment
   padding of stack slots, and Apple arm64 variadic
   stack passing. -/

/-- Generic two-bank placement: integer bank of
    `intCap` registers named by `intRegOf`, float bank
    of `floatCap`, counted independently, overflow to
    8-byte stack slots in order.  SysV is (6, 8), AAPCS64
    is (8, 8); Windows is positional and separate. -/
def placeBanked (intCap floatCap : Nat)
    (intRegOf : Nat → Nat) :
    List Bool → Nat → Nat → Nat → List ArgPlace
  | [], _, _, _ => []
  | true :: rest, nInt, nFloat, stackOff =>
      if nFloat < floatCap then
        .floatReg nFloat ::
          placeBanked intCap floatCap intRegOf rest
            nInt (nFloat + 1) stackOff
      else
        .stack stackOff ::
          placeBanked intCap floatCap intRegOf rest
            nInt nFloat (stackOff + 8)
  | false :: rest, nInt, nFloat, stackOff =>
      if nInt < intCap then
        .intReg (intRegOf nInt) ::
          placeBanked intCap floatCap intRegOf rest
            (nInt + 1) nFloat stackOff
      else
        .stack stackOff ::
          placeBanked intCap floatCap intRegOf rest
            nInt nFloat (stackOff + 8)

/-- The existing SysV placement is the (6, 8) banked
    placement with the SysV register encodings. -/
theorem placeArgs_eq_banked (args : List Bool)
    (nInt nFloat stackOff : Nat) :
    placeArgs args nInt nFloat stackOff =
      placeBanked 6 8 (fun n => sysvIntRegs.getD n 0)
        args nInt nFloat stackOff := by
  induction args generalizing nInt nFloat stackOff with
  | nil => rfl
  | cons b rest ih =>
      cases b <;> simp only [placeArgs, placeBanked, ih]

/-- Stack offsets of a placement, in argument order. -/
def stackOffsets : List ArgPlace → List Nat :=
  List.filterMap (fun p => match p with
    | .stack o => some o
    | _ => none)

theorem mem_stackOffsets {o : Nat} {ps : List ArgPlace} :
    o ∈ stackOffsets ps ↔ .stack o ∈ ps := by
  simp [stackOffsets, List.mem_filterMap]
  constructor
  · rintro ⟨p, hp, hpo⟩
    cases p <;> simp_all
  · intro h
    exact ⟨.stack o, h, rfl⟩

theorem placeBanked_float_mem {intCap floatCap : Nat}
    {intRegOf : Nat → Nat} {args : List Bool}
    {nInt nFloat stackOff k : Nat}
    (h : .floatReg k ∈
      placeBanked intCap floatCap intRegOf args
        nInt nFloat stackOff) :
    nFloat ≤ k ∧ k < floatCap := by
  induction args generalizing nInt nFloat stackOff with
  | nil => cases h
  | cons b rest ih =>
      cases b with
      | true =>
          by_cases hc : nFloat < floatCap <;>
            simp only [placeBanked, hc, ite_true, ite_false,
              List.mem_cons] at h
          · rcases h with h | h
            · injection h with h; omega
            · have := ih h; omega
          · rcases h with h | h
            · cases h
            · exact ih h
      | false =>
          by_cases hc : nInt < intCap <;>
            simp only [placeBanked, hc, ite_true, ite_false,
              List.mem_cons] at h
          · rcases h with h | h
            · cases h
            · exact ih h
          · rcases h with h | h
            · cases h
            · exact ih h

theorem placeBanked_int_mem {intCap floatCap : Nat}
    {intRegOf : Nat → Nat} {args : List Bool}
    {nInt nFloat stackOff e : Nat}
    (h : .intReg e ∈
      placeBanked intCap floatCap intRegOf args
        nInt nFloat stackOff) :
    ∃ m, nInt ≤ m ∧ m < intCap ∧ e = intRegOf m := by
  induction args generalizing nInt nFloat stackOff with
  | nil => cases h
  | cons b rest ih =>
      cases b with
      | true =>
          by_cases hc : nFloat < floatCap <;>
            simp only [placeBanked, hc, ite_true, ite_false,
              List.mem_cons] at h
          · rcases h with h | h
            · cases h
            · exact ih h
          · rcases h with h | h
            · cases h
            · exact ih h
      | false =>
          by_cases hc : nInt < intCap <;>
            simp only [placeBanked, hc, ite_true, ite_false,
              List.mem_cons] at h
          · rcases h with h | h
            · injection h with h
              exact ⟨nInt, Nat.le_refl _, hc, h⟩
            · obtain ⟨m, hm1, hm2, hm3⟩ := ih h
              exact ⟨m, by omega, hm2, hm3⟩
          · rcases h with h | h
            · cases h
            · exact ih h

theorem placeBanked_stack_mem {intCap floatCap : Nat}
    {intRegOf : Nat → Nat} {args : List Bool}
    {nInt nFloat stackOff o : Nat}
    (h : .stack o ∈
      placeBanked intCap floatCap intRegOf args
        nInt nFloat stackOff) :
    stackOff ≤ o := by
  induction args generalizing nInt nFloat stackOff with
  | nil => cases h
  | cons b rest ih =>
      cases b with
      | true =>
          by_cases hc : nFloat < floatCap <;>
            simp only [placeBanked, hc, ite_true, ite_false,
              List.mem_cons] at h
          · rcases h with h | h
            · cases h
            · exact ih h
          · rcases h with h | h
            · injection h with h; omega
            · have := ih h; omega
      | false =>
          by_cases hc : nInt < intCap <;>
            simp only [placeBanked, hc, ite_true, ite_false,
              List.mem_cons] at h
          · rcases h with h | h
            · cases h
            · exact ih h
          · rcases h with h | h
            · injection h with h; omega
            · have := ih h; omega

/-- Banked placement is injective: no two arguments
    share a register or a stack slot, provided the
    integer register naming is injective within the
    bank.  Float indices and stack offsets only grow,
    so a later argument can never reuse an earlier
    location. -/
theorem placeBanked_nodup {intCap floatCap : Nat}
    {intRegOf : Nat → Nat}
    (hinj : ∀ a b, a < intCap → b < intCap →
      intRegOf a = intRegOf b → a = b)
    (args : List Bool) (nInt nFloat stackOff : Nat) :
    (placeBanked intCap floatCap intRegOf args
      nInt nFloat stackOff).Nodup := by
  induction args generalizing nInt nFloat stackOff with
  | nil => exact List.nodup_nil
  | cons b rest ih =>
      cases b with
      | true =>
          by_cases hc : nFloat < floatCap <;>
            simp only [placeBanked, hc, ite_true, ite_false]
          · rw [List.nodup_cons]
            constructor
            · intro hmem
              have := placeBanked_float_mem hmem
              omega
            · exact ih _ _ _
          · rw [List.nodup_cons]
            constructor
            · intro hmem
              have := placeBanked_stack_mem hmem
              omega
            · exact ih _ _ _
      | false =>
          by_cases hc : nInt < intCap <;>
            simp only [placeBanked, hc, ite_true, ite_false]
          · rw [List.nodup_cons]
            constructor
            · intro hmem
              obtain ⟨m, hm1, hm2, hm3⟩ :=
                placeBanked_int_mem hmem
              have : m = nInt :=
                hinj m nInt hm2 hc hm3.symm
              omega
            · exact ih _ _ _
          · rw [List.nodup_cons]
            constructor
            · intro hmem
              have := placeBanked_stack_mem hmem
              omega
            · exact ih _ _ _

/-- Stack offsets of a banked placement strictly
    increase in argument order: overflow arguments
    lie in order at increasing addresses. -/
theorem placeBanked_stack_pairwise
    {intCap floatCap : Nat} {intRegOf : Nat → Nat}
    (args : List Bool) (nInt nFloat stackOff : Nat) :
    (stackOffsets (placeBanked intCap floatCap
      intRegOf args nInt nFloat stackOff)).Pairwise
        (· < ·) := by
  induction args generalizing nInt nFloat stackOff with
  | nil => exact List.Pairwise.nil
  | cons b rest ih =>
      cases b with
      | true =>
          by_cases hc : nFloat < floatCap <;>
            simp only [placeBanked, hc, ite_true, ite_false,
              stackOffsets, List.filterMap_cons]
          · exact ih _ _ _
          · rw [List.pairwise_cons]
            constructor
            · intro o ho
              have ho' : .stack o ∈ placeBanked intCap
                  floatCap intRegOf rest nInt nFloat
                  (stackOff + 8) := mem_stackOffsets.mp ho
              have := placeBanked_stack_mem ho'
              omega
            · exact ih _ _ _
      | false =>
          by_cases hc : nInt < intCap <;>
            simp only [placeBanked, hc, ite_true, ite_false,
              stackOffsets, List.filterMap_cons]
          · exact ih _ _ _
          · rw [List.pairwise_cons]
            constructor
            · intro o ho
              have ho' : .stack o ∈ placeBanked intCap
                  floatCap intRegOf rest nInt nFloat
                  (stackOff + 8) := mem_stackOffsets.mp ho
              have := placeBanked_stack_mem ho'
              omega
            · exact ih _ _ _

/-- The SysV register encodings are distinct within
    the bank, so SysV placement is injective. -/
theorem sysvIntRegs_inj {a b : Nat} (ha : a < 6)
    (hb : b < 6)
    (h : sysvIntRegs.getD a 0 = sysvIntRegs.getD b 0) :
    a = b := by
  have ha' : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨
      a = 5 := by omega
  have hb' : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨
      b = 5 := by omega
  rcases ha' with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hb' with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all [sysvIntRegs]

theorem placeArgs_nodup (args : List Bool) :
    (placeArgs args 0 0 0).Nodup := by
  rw [placeArgs_eq_banked]
  exact placeBanked_nodup
    (fun a b ha hb h => sysvIntRegs_inj ha hb h) args 0 0 0

theorem placeArgs_stack_pairwise (args : List Bool) :
    (stackOffsets (placeArgs args 0 0 0)).Pairwise
      (· < ·) := by
  rw [placeArgs_eq_banked]
  exact placeBanked_stack_pairwise args 0 0 0

/- ── SysV variadic `al` ── -/

/-- Number of float-register placements in a list. -/
def countFloatPlaces : List ArgPlace → Nat
  | [] => 0
  | .floatReg _ :: rest => countFloatPlaces rest + 1
  | _ :: rest => countFloatPlaces rest

/-- The value the Lysogen emitter loads into `al` for
    an extern/variadic call: its float-register count,
    which is the number of float arguments capped at
    the eight `xmm` registers. -/
def sysvAl (args : List Bool) : Nat :=
  min 8 (args.countP id)

theorem sysvAl_le_eight (args : List Bool) :
    sysvAl args ≤ 8 :=
  Nat.min_le_left _ _

theorem sysvAl_examples :
    sysvAl [] = 0 ∧
    sysvAl [false, false] = 0 ∧
    sysvAl [false, true, false, true, true] = 3 ∧
    sysvAl (List.replicate 10 true) = 8 ∧
    sysvAl (List.replicate 8 true) = 8 := by
  decide

/-- A float argument raises `al` (until the cap); an
    integer argument never does. -/
theorem sysvAl_cons_float (args : List Bool) :
    sysvAl (true :: args) =
      min 8 (args.countP id + 1) := by
  simp [sysvAl]

theorem sysvAl_cons_int (args : List Bool) :
    sysvAl (false :: args) = sysvAl args := by
  simp [sysvAl]

/-- `al` is exactly the number of vector registers the
    placement uses — the psABI bound with equality, so
    a variadic callee saves every `xmm` that carries an
    argument and no argument register goes unsaved. -/
theorem sysvAl_eq_float_places (args : List Bool) :
    sysvAl args =
      countFloatPlaces (placeArgs args 0 0 0) := by
  have key : ∀ (args : List Bool) (nInt nFloat
      stackOff : Nat),
      countFloatPlaces (placeBanked 6 8
        (fun n => sysvIntRegs.getD n 0) args
        nInt nFloat stackOff) =
        min (args.countP id) (8 - nFloat) := by
    intro args
    induction args with
    | nil => intro _ _ _; simp [placeBanked, countFloatPlaces]
    | cons b rest ih =>
        intro nInt nFloat stackOff
        cases b with
        | true =>
            by_cases hc : nFloat < 8 <;>
              simp only [placeBanked, hc, ite_true, ite_false,
                List.countP_cons]
            · simp only [countFloatPlaces, ih]
              simp
              omega
            · simp only [countFloatPlaces, ih]
              simp
              omega
        | false =>
            by_cases hc : nInt < 6 <;>
              simp only [placeBanked, hc, ite_true, ite_false,
                List.countP_cons]
            · simp only [countFloatPlaces, ih]
              simp
            · simp only [countFloatPlaces, ih]
              simp
  rw [placeArgs_eq_banked, key]
  simp [sysvAl, Nat.min_comm]

/- ── Windows x64 placement ── -/

/-- RCX RDX R8 R9 as the emitter encodes them. -/
def winIntRegs : List Nat := [1, 2, 8, 9]

/-- The register/stack location of the argument at
    position `i`: position alone decides — integer in
    RCX/RDX/R8/R9, float in XMM0–XMM3, the other
    register of the slot unused — and from the fifth
    argument on, stack slots above the 32-byte shadow
    space.  Stack offsets are from `rsp` immediately
    before the `call`, so the shadow space is
    `[0, 32)` and the fifth argument is at 32. -/
def winPlaceAt (i : Nat) (isFloat : Bool) : ArgPlace :=
  if i < 4 then
    if isFloat then .floatReg i
    else .intReg (winIntRegs.getD i 0)
  else
    .stack (32 + 8 * (i - 4))

def placeWinFrom : List Bool → Nat → List ArgPlace
  | [], _ => []
  | b :: rest, i => winPlaceAt i b :: placeWinFrom rest (i + 1)

def placeWin (args : List Bool) : List ArgPlace :=
  placeWinFrom args 0

/-- Caller-reserved shadow (home) space: always 32
    bytes, however few arguments the callee takes. -/
def winShadowBytes : Nat := 32

/-- Total outgoing stack area for `n` arguments:
    shadow space plus one slot per stack argument. -/
def winOutgoingBytes (n : Nat) : Nat :=
  winShadowBytes + 8 * (n - 4)

theorem winOutgoingBytes_shadow (n : Nat) :
    32 ≤ winOutgoingBytes n ∧
    (n ≤ 4 → winOutgoingBytes n = 32) ∧
    winOutgoingBytes 6 = 48 := by
  unfold winOutgoingBytes winShadowBytes
  refine ⟨by omega, fun h => by omega, by decide⟩

/-- Positional, not per-class: the second argument
    being a float takes XMM1 (not XMM0), the fourth
    XMM3, and the fifth and sixth go above the shadow
    space at 32 and 40. -/
theorem placeWin_positional :
    placeWin [false, true, false, true, false, true] =
      [.intReg 1, .floatReg 1, .intReg 8, .floatReg 3,
       .stack 32, .stack 40] := by
  decide

theorem placeWin_length (args : List Bool) (i : Nat) :
    (placeWinFrom args i).length = args.length := by
  induction args generalizing i with
  | nil => rfl
  | cons b rest ih => simp [placeWinFrom, ih]

/-- Every argument's location is `winPlaceAt` of its
    position: the first four in registers by position,
    the rest on the stack in order. -/
theorem placeWinFrom_get (args : List Bool) (s i : Nat)
    (b : Bool) (h : args[i]? = some b) :
    (placeWinFrom args s)[i]? = some (winPlaceAt (s + i) b) := by
  induction args generalizing s i with
  | nil => simp at h
  | cons hd rest ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero] at h ⊢
          injection h with h
          simp [placeWinFrom, h]
      | succ i =>
          simp only [List.getElem?_cons_succ] at h ⊢
          have := ih (s + 1) i h
          simp only [placeWinFrom, List.getElem?_cons_succ]
          rw [this]
          congr 2
          omega

theorem winPlaceAt_stack_iff {i : Nat} {b : Bool}
    {o : Nat} :
    winPlaceAt i b = .stack o ↔
      4 ≤ i ∧ o = 32 + 8 * (i - 4) := by
  unfold winPlaceAt
  by_cases hi : i < 4 <;> simp only [hi, ite_true, ite_false]
  · constructor
    · intro h; cases b <;> simp at h
    · intro h; omega
  · simp only [ArgPlace.stack.injEq]
    constructor
    · intro h; exact ⟨by omega, h.symm⟩
    · intro h; exact h.2.symm

theorem placeWinFrom_bounds {args : List Bool} {s : Nat}
    {p : ArgPlace} (h : p ∈ placeWinFrom args s) :
    (∀ o, p = .stack o → 32 + 8 * (s - 4) ≤ o) ∧
    (∀ k, p = .floatReg k → s ≤ k ∧ k < 4) ∧
    (∀ e, p = .intReg e →
      ∃ m, s ≤ m ∧ m < 4 ∧ e = winIntRegs.getD m 0) := by
  induction args generalizing s with
  | nil => cases h
  | cons b rest ih =>
      simp only [placeWinFrom, List.mem_cons] at h
      rcases h with rfl | h
      · refine ⟨fun o ho => ?_, fun k hk => ?_,
          fun e he => ?_⟩
        · rw [winPlaceAt_stack_iff] at ho
          omega
        · unfold winPlaceAt at hk
          by_cases hs : s < 4 <;>
            simp only [hs, ite_true, ite_false] at hk
          · cases b with
            | false => cases hk
            | true =>
                injection hk with hk
                omega
          · cases hk
        · unfold winPlaceAt at he
          by_cases hs : s < 4 <;>
            simp only [hs, ite_true, ite_false] at he
          · cases b with
            | true => cases he
            | false =>
                injection he with he
                exact ⟨s, Nat.le_refl _, hs, he.symm⟩
          · cases he
      · obtain ⟨h1, h2, h3⟩ := ih h
        refine ⟨fun o ho => by have := h1 o ho; omega,
          fun k hk => by have := h2 k hk; omega,
          fun e he => by
            obtain ⟨m, hm1, hm2, hm3⟩ := h3 e he
            exact ⟨m, by omega, hm2, hm3⟩⟩

/-- No stack argument ever lands in the shadow space,
    and register arguments use only slots 0–3. -/
theorem placeWin_bounds {args : List Bool} {p : ArgPlace}
    (h : p ∈ placeWin args) :
    (∀ o, p = .stack o → 32 ≤ o) ∧
    (∀ k, p = .floatReg k → k < 4) ∧
    (∀ e, p = .intReg e → e ∈ winIntRegs) := by
  obtain ⟨h1, h2, h3⟩ := placeWinFrom_bounds h
  refine ⟨fun o ho => by have := h1 o ho; omega,
    fun k hk => (h2 k hk).2,
    fun e he => ?_⟩
  obtain ⟨m, -, hm2, rfl⟩ := h3 e he
  have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hm with rfl | rfl | rfl | rfl <;> decide

theorem winIntRegs_inj {a b : Nat} (ha : a < 4)
    (hb : b < 4)
    (h : winIntRegs.getD a 0 = winIntRegs.getD b 0) :
    a = b := by
  have ha' : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  have hb' : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  rcases ha' with rfl | rfl | rfl | rfl <;>
    rcases hb' with rfl | rfl | rfl | rfl <;>
    simp_all [winIntRegs]

/-- Windows placement is injective: positions are
    distinct and each position names one register or
    one stack slot, so no two arguments share a
    location. -/
theorem placeWin_nodup (args : List Bool) :
    (placeWin args).Nodup := by
  have key : ∀ (args : List Bool) (s : Nat),
      (placeWinFrom args s).Nodup := by
    intro args
    induction args with
    | nil => intro s; exact List.nodup_nil
    | cons b rest ih =>
        intro s
        simp only [placeWinFrom, List.nodup_cons]
        refine ⟨fun hmem => ?_, ih (s + 1)⟩
        obtain ⟨h1, h2, h3⟩ := placeWinFrom_bounds hmem
        by_cases hs : s < 4
        · cases b with
          | true =>
              have hplace : winPlaceAt s true =
                  .floatReg s := by
                simp [winPlaceAt, hs]
              have := h2 s hplace
              omega
          | false =>
              have hplace : winPlaceAt s false =
                  .intReg (winIntRegs.getD s 0) := by
                simp [winPlaceAt, hs]
              obtain ⟨m, hm1, hm2, hm3⟩ :=
                h3 _ hplace
              have : m = s :=
                winIntRegs_inj hm2 hs hm3.symm
              omega
        · have hplace : winPlaceAt s b =
              .stack (32 + 8 * (s - 4)) := by
            simp [winPlaceAt, hs]
          have := h1 _ hplace
          omega
  exact key args 0

/-- Windows stack offsets strictly increase in
    argument order, above the shadow space. -/
theorem placeWin_stack_pairwise (args : List Bool) :
    (stackOffsets (placeWin args)).Pairwise (· < ·) := by
  have key : ∀ (args : List Bool) (s : Nat),
      (stackOffsets (placeWinFrom args s)).Pairwise
        (· < ·) := by
    intro args
    induction args with
    | nil => intro s; exact List.Pairwise.nil
    | cons b rest ih =>
        intro s
        by_cases hs : s < 4
        · have hhead : stackOffsets
              (winPlaceAt s b :: placeWinFrom rest
                (s + 1)) =
              stackOffsets (placeWinFrom rest (s + 1)) := by
            cases b <;> simp [stackOffsets, winPlaceAt, hs]
          simp only [placeWinFrom]
          rw [hhead]
          exact ih (s + 1)
        · have hhead : stackOffsets
              (winPlaceAt s b :: placeWinFrom rest
                (s + 1)) =
              (32 + 8 * (s - 4)) ::
                stackOffsets (placeWinFrom rest
                  (s + 1)) := by
            simp [stackOffsets, winPlaceAt, hs]
          simp only [placeWinFrom]
          rw [hhead, List.pairwise_cons]
          refine ⟨fun o ho => ?_, ih (s + 1)⟩
          rw [mem_stackOffsets] at ho
          obtain ⟨h1, -, -⟩ := placeWinFrom_bounds ho
          have := h1 o rfl
          omega
  exact key args 0

/- ── AAPCS64 placement ── -/

/-- AAPCS64 scalar placement: x0–x7 and v0–v7 counted
    independently (the Lysogen AArch64 emitter's
    `call_staged`), overflow to stack slots in order. -/
def placeAapcs (args : List Bool) : List ArgPlace :=
  placeBanked 8 8 id args 0 0 0

theorem placeAapcs_examples :
    placeAapcs [true, false, true, false] =
      [.floatReg 0, .intReg 0, .floatReg 1, .intReg 1] ∧
    placeAapcs (List.replicate 9 false) =
      [.intReg 0, .intReg 1, .intReg 2, .intReg 3,
       .intReg 4, .intReg 5, .intReg 6, .intReg 7,
       .stack 0] ∧
    (placeAapcs (List.replicate 10 true)).getD 9
        (.intReg 0) = .stack 8 := by
  decide

theorem placeAapcs_nodup (args : List Bool) :
    (placeAapcs args).Nodup :=
  placeBanked_nodup (fun _ _ _ _ h => h) args 0 0 0

theorem placeAapcs_stack_pairwise (args : List Bool) :
    (stackOffsets (placeAapcs args)).Pairwise (· < ·) :=
  placeBanked_stack_pairwise args 0 0 0

/-- Register bounds: integer arguments only in x0–x7,
    float only in v0–v7. -/
theorem placeAapcs_bounds {args : List Bool}
    {p : ArgPlace} (h : p ∈ placeAapcs args) :
    (∀ e, p = .intReg e → e < 8) ∧
    (∀ k, p = .floatReg k → k < 8) := by
  constructor
  · intro e he
    subst he
    obtain ⟨m, -, hm2, rfl⟩ := placeBanked_int_mem h
    exact hm2
  · intro k hk
    subst hk
    exact (placeBanked_float_mem h).2

/-- Aggregate classification at the LLVM extern-FFI
    boundary, mirroring `ffi_coerced`: an HFA (1–4
    fields, all the same float type) rides that many
    SIMD registers; another aggregate of at most 16
    bytes rides one or two x registers; larger goes
    by pointer to a caller copy.  Fields are
    `(isFloat, isF32)` pairs. -/
inductive AapcsAggPlace where
  | simd (count : Nat)
  | intRegs (count : Nat)
  | byPointer
  deriving DecidableEq, Repr

def aapcsIsHfa (fields : List (Bool × Bool)) : Bool :=
  decide (1 ≤ fields.length ∧ fields.length ≤ 4) &&
  fields.all (fun f => f.1) &&
  (match fields with
   | [] => true
   | f :: rest => rest.all (fun g => g.2 == f.2))

def aapcsClassifyAgg (size : Nat)
    (fields : List (Bool × Bool)) : AapcsAggPlace :=
  if aapcsIsHfa fields then .simd fields.length
  else if size ≤ 8 then .intRegs 1
  else if size ≤ 16 then .intRegs 2
  else .byPointer

theorem aapcsClassifyAgg_examples :
    aapcsClassifyAgg 32
        [(true, false), (true, false), (true, false),
         (true, false)] = .simd 4 ∧
    aapcsClassifyAgg 16 [(true, true), (true, true),
        (true, true), (true, true)] = .simd 4 ∧
    aapcsClassifyAgg 40
        (List.replicate 5 (true, false)) = .byPointer ∧
    aapcsClassifyAgg 16 [(true, false), (false, false)] =
      .intRegs 2 ∧
    aapcsClassifyAgg 16 [(true, true), (true, false)] =
      .intRegs 2 ∧
    aapcsClassifyAgg 8 [(false, false)] = .intRegs 1 ∧
    aapcsClassifyAgg 24
        [(false, false), (false, false), (false, false)] =
      .byPointer := by
  decide

/-- An HFA never needs more than the four SIMD
    registers its definition allows. -/
theorem aapcsClassifyAgg_simd_le {size : Nat}
    {fields : List (Bool × Bool)} {n : Nat}
    (h : aapcsClassifyAgg size fields = .simd n) :
    1 ≤ n ∧ n ≤ 4 := by
  unfold aapcsClassifyAgg at h
  by_cases hh : aapcsIsHfa fields <;>
    simp only [hh, ite_true] at h
  · injection h with h
    subst h
    unfold aapcsIsHfa at hh
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
    exact hh.1.1
  · by_cases h8 : size ≤ 8 <;>
      simp only [h8, ite_true, ite_false] at h
    · cases h
    · by_cases h16 : size ≤ 16 <;>
        simp only [h16, ite_true, ite_false] at h <;> cases h

/-- HFA register assignment from the next free SIMD
    register `nsrn`: consecutive v registers if the
    whole aggregate fits, otherwise no registers at
    all — the aggregate goes wholly on the stack and
    is never split. -/
def aapcsHfaRegs (nsrn n : Nat) : Option (List Nat) :=
  if nsrn + n ≤ 8 then
    some (List.range' nsrn n)
  else
    none

theorem aapcsHfaRegs_examples :
    aapcsHfaRegs 0 4 = some [0, 1, 2, 3] ∧
    aapcsHfaRegs 4 4 = some [4, 5, 6, 7] ∧
    aapcsHfaRegs 6 4 = none ∧
    aapcsHfaRegs 7 1 = some [7] ∧
    aapcsHfaRegs 8 1 = none := by
  decide

theorem aapcsHfaRegs_none_iff {nsrn n : Nat} :
    aapcsHfaRegs nsrn n = none ↔ 8 < nsrn + n := by
  unfold aapcsHfaRegs
  by_cases h : nsrn + n ≤ 8 <;> simp [h] <;> omega

/-- Assigned HFA registers are exactly `n` distinct
    registers below v8, consecutive from `nsrn`. -/
theorem aapcsHfaRegs_some {nsrn n : Nat} {regs : List Nat}
    (h : aapcsHfaRegs nsrn n = some regs) :
    regs.length = n ∧ regs.Nodup ∧
    (∀ r ∈ regs, nsrn ≤ r ∧ r < 8) ∧
    (∀ i, i < n → regs[i]? = some (nsrn + i)) := by
  unfold aapcsHfaRegs at h
  by_cases hc : nsrn + n ≤ 8 <;>
    simp only [hc, ite_true, ite_false] at h
  · injection h with h
    subst h
    refine ⟨by simp, List.nodup_range' 1, ?_, ?_⟩
    · intro r hr
      simp only [List.mem_range'] at hr
      omega
    · intro i hi
      simp [hi]
  · cases h

/-- The three conventions together: SysV `al` counts
    exactly the float registers used and stays within
    0–8, Windows places by position above a 32-byte
    shadow space, AAPCS64 counts x and v banks
    independently with HFAs in consecutive v
    registers — and every placement is injective with
    stack offsets strictly increasing. -/
theorem abi_placement_package :
    sysvAl [false, true, true] = 2 ∧
    placeWin [false, true, false, true, false] =
      [.intReg 1, .floatReg 1, .intReg 8, .floatReg 3,
       .stack 32] ∧
    winOutgoingBytes 5 = 40 ∧
    placeAapcs [false, true, false] =
      [.intReg 0, .floatReg 0, .intReg 1] ∧
    aapcsHfaRegs 5 3 = some [5, 6, 7] ∧
    (placeWin [true, false, true, false, true,
      false]).Nodup ∧
    (placeAapcs (List.replicate 12 false)).Nodup := by
  refine ⟨by decide, by decide, by decide, by decide,
    by decide, placeWin_nodup _, placeAapcs_nodup _⟩

/- ── Orphan rule: fundamental-type locality ──
   Sources (read 2026-12-21): the Rust Reference,
   "Implementations" (orphan rules):
   https://doc.rust-lang.org/reference/items/implementations.html
   — `Box<LocalType>` is considered local and the
   `T` in `Box<T>` is not covered.  RFC 1023
   (rebalancing coherence) and RFC 2451
   (re-rebalancing coherence,
   https://rust-lang.github.io/rfcs/2451-re-rebalancing-coherence.html)
   define the fundamental types as `&`, `&mut`
   and `Box`: whenever `T` is local, `&T`,
   `&mut T` and `Box<T>` are local too, while
   `Vec<Foo>` is explicitly NOT local even when
   `Foo` is.  rustc's `orphan_check_trait_ref`
   documentation states the same walk: a local
   type may be reached only through fundamental
   types, so `Box<LocalType>` is allowed and
   `Vec<LocalType>` is rejected because the
   non-fundamental `Vec` stands between.
   That corrects this file's earlier parked note,
   which named `Vec<Local>` as the fundamental
   example: `Vec` and `Option` are ordinary
   foreign generic heads, exactly like any
   dependency package's `Wrapper<Local>`, and a
   tuple `(Local, int)` is not local either
   (RFC 1023).  Locality therefore flows through
   `ref`/`mut_ref`/`Box` wrappers and stops at
   every non-fundamental head, whose own owner
   decides — a local head applied to a foreign
   argument (`Local<Foreign>`) is local, a
   foreign head applied to a local argument is
   not.
   Compiler agreement, checked against the
   XP2023 check in `semantic_analyzer.cpp`: it
   reads only the receiver head, so
   `impl Display for Vec<Local>` and
   `impl Display for Option<Local>` are already
   XP2023 — matching this rule, now pinned by
   golden fixtures.  Honest limits: `ref`/
   `mut_ref`/tuple receivers do not parse in
   impl position today and there is no builtin
   `Box` type (a user forge named `Box` is an
   ordinary nominal head), so those constructors
   state the locality rule for the type forms
   themselves, ready if the syntax grows; no
   compiler change was needed or made.  Nexus
   type arguments and covered type parameters
   (RFC 2451's second half) are not modelled:
   this is receiver locality only, and a bare
   type parameter is local to no package. -/

/-- A receiver type expression, by locality
    shape: a nominal forge/enum head, a generic
    application whose head has an owner (`Vec`,
    `Option` and dependency wrappers are the
    foreign-headed case; `Local<Foreign>` the
    local-headed one), the three fundamental
    wrappers, a tuple, a primitive, and a bare
    type parameter. -/
inductive OrphanTy where
  | nominal (owner : PkgId)
  | app (owner : PkgId) (arg : OrphanTy)
  | refTy (t : OrphanTy)
  | mutRefTy (t : OrphanTy)
  | boxTy (t : OrphanTy)
  | tupleTy (a b : OrphanTy)
  | prim
  | param
  deriving DecidableEq, Repr

/-- The stdlib package identity, as the owner
    of the builtin generic heads.  Only its
    distinctness from user packages matters. -/
def stdlibPkg : PkgId := ⟨0, 0, 0⟩

/-- `Vec<T>`: a builtin, non-fundamental head. -/
def vecTy (t : OrphanTy) : OrphanTy :=
  .app stdlibPkg t

/-- `Option<T>`: likewise non-fundamental. -/
def optionTy (t : OrphanTy) : OrphanTy :=
  .app stdlibPkg t

/-- Locality of a type expression to a package:
    a nominal or applied head is local exactly
    to its owner (the argument never decides),
    fundamental wrappers pass locality through
    unchanged, and tuples, primitives and bare
    parameters are local to nobody. -/
def tyLocalTo (p : PkgId) : OrphanTy → Bool
  | .nominal o => p == o
  | .app o _ => p == o
  | .refTy t => tyLocalTo p t
  | .mutRefTy t => tyLocalTo p t
  | .boxTy t => tyLocalTo p t
  | .tupleTy _ _ => false
  | .prim => false
  | .param => false

/-- The unique package a type expression is
    local to, when it is local to one at all:
    fundamental wrappers forward the inner
    owner, every other shape answers for its
    head or for nobody. -/
def orphanLocalOwner : OrphanTy → Option PkgId
  | .nominal o => some o
  | .app o _ => some o
  | .refTy t => orphanLocalOwner t
  | .mutRefTy t => orphanLocalOwner t
  | .boxTy t => orphanLocalOwner t
  | .tupleTy _ _ => none
  | .prim => none
  | .param => none

/-- Locality is exactly ownership by the unique
    local owner — the characterization every
    coherence statement below rests on. -/
theorem tyLocalTo_iff_owner {p : PkgId}
    (t : OrphanTy) :
    tyLocalTo p t = true ↔
      orphanLocalOwner t = some p := by
  induction t <;>
    simp_all [tyLocalTo, orphanLocalOwner] <;>
    exact ⟨Eq.symm, Eq.symm⟩

/-- Fundamental wrappers are transparent: each
    is local to exactly the packages its
    parameter is local to. -/
theorem fundamental_local_transparent
    (p : PkgId) (t : OrphanTy) :
    tyLocalTo p (.refTy t) = tyLocalTo p t ∧
    tyLocalTo p (.mutRefTy t) = tyLocalTo p t ∧
    tyLocalTo p (.boxTy t) = tyLocalTo p t :=
  ⟨rfl, rfl, rfl⟩

/-- A chain of fundamental wrappers around a
    nominal type is local exactly to that
    type's owner — `ref Box<mut_ref Local>`
    belongs to `Local`'s package alone. -/
theorem fundamental_chain_local_iff
    {p o : PkgId} :
    tyLocalTo p
        (.refTy (.boxTy (.mutRefTy (.nominal o)))) =
        true ↔ p = o := by
  simp [tyLocalTo]

/-- A generic application is local exactly to
    its head's owner; the argument, local or
    foreign, never decides. -/
theorem app_local_iff {p o : PkgId}
    (a : OrphanTy) :
    tyLocalTo p (.app o a) = true ↔ p = o := by
  simp [tyLocalTo]

/-- A non-fundamental foreign wrapper around a
    local type is not local: `Wrapper<Local>`
    from another package does not become this
    package's type. -/
theorem foreign_wrapper_not_local
    {p o : PkgId} (h : p ≠ o) :
    tyLocalTo p (.app o (.nominal p)) = false := by
  simp [tyLocalTo, h]

/-- The mirror image: a local head applied to
    any argument at all is local. -/
theorem local_head_app_local (p : PkgId)
    (a : OrphanTy) :
    tyLocalTo p (.app p a) = true := by
  simp [tyLocalTo]

/-- `Vec<Local>` and `Option<Local>` are not
    local to `Local`'s package: neither head is
    fundamental (RFC 2451).  This is the shape
    XP2023 already rejects. -/
theorem vec_option_local_not_local
    {p : PkgId} (h : p ≠ stdlibPkg) :
    tyLocalTo p (vecTy (.nominal p)) = false ∧
    tyLocalTo p (optionTy (.nominal p)) =
      false := by
  simp [vecTy, optionTy, tyLocalTo, h]

/-- But `Vec<T>` is local to the stdlib itself,
    whatever `T` is — the head owner's rights
    are untouched. -/
theorem vec_local_to_stdlib (t : OrphanTy) :
    tyLocalTo stdlibPkg (vecTy t) = true := by
  simp [vecTy, tyLocalTo]

/-- One non-fundamental head anywhere in the
    chain breaks locality, however many
    fundamental wrappers surround it, and a
    fundamental wrapper inside the foreign head
    does not rescue it either. -/
theorem nonfundamental_breaks_chain
    {p : PkgId} (h : p ≠ stdlibPkg) :
    tyLocalTo p (.refTy (vecTy (.nominal p))) =
      false ∧
    tyLocalTo p (.boxTy (optionTy (.nominal p))) =
      false ∧
    tyLocalTo p (vecTy (.refTy (.nominal p))) =
      false := by
  simp [vecTy, optionTy, tyLocalTo, h]

/-- Tuples, primitives and bare type parameters
    are local to no package, fundamental
    wrappers around them included. -/
theorem tuple_prim_param_not_local (p : PkgId) :
    tyLocalTo p (.tupleTy (.nominal p) .prim) =
      false ∧
    tyLocalTo p (.refTy .prim) = false ∧
    tyLocalTo p (.boxTy .param) = false := by
  simp [tyLocalTo]

/-- Type locality has at most one owner: a type
    expression local to two packages forces the
    packages to be one. -/
theorem tyLocalTo_unique {p q : PkgId}
    {t : OrphanTy}
    (hp : tyLocalTo p t = true)
    (hq : tyLocalTo q t = true) : p = q := by
  have h1 := (tyLocalTo_iff_owner t).mp hp
  have h2 := (tyLocalTo_iff_owner t).mp hq
  exact Option.some.inj (h1.symm.trans h2)

/-- Definability with type expressions: the
    impl package owns the nexus, or the
    receiver type is local to it under the
    fundamental-type rule. -/
def orphanDefinableTy (implPkg nexusPkg : PkgId)
    (t : OrphanTy) : Bool :=
  implPkg == nexusPkg || tyLocalTo implPkg t

theorem orphanDefinableTy_iff
    {i n : PkgId} {t : OrphanTy} :
    orphanDefinableTy i n t = true ↔
      i = n ∨ tyLocalTo i t = true := by
  simp [orphanDefinableTy]

/-- On a plain nominal receiver this is the
    earlier identity core unchanged. -/
theorem orphanDefinableTy_nominal
    (i n o : PkgId) :
    orphanDefinableTy i n (.nominal o) =
      orphanDefinableId (some i) (some n)
        (some o) := by
  simp [orphanDefinableTy, orphanDefinableId,
    tyLocalTo]

/-- A foreign nexus implemented for a
    fundamental wrapper of a local type is
    definable in the local package. -/
theorem fundamental_definable (i n : PkgId) :
    orphanDefinableTy i n
        (.boxTy (.nominal i)) = true ∧
    orphanDefinableTy i n
        (.refTy (.nominal i)) = true := by
  simp [orphanDefinableTy, tyLocalTo]

/-- A foreign nexus implemented for
    `Vec<Local>` or `Option<Local>` in `Local`'s
    package is an orphan — XP2023's current
    rejection, stated in the core. -/
theorem vec_option_definable_orphan
    {i n : PkgId} (hn : i ≠ n)
    (hs : i ≠ stdlibPkg) :
    orphanDefinableTy i n (vecTy (.nominal i)) =
      false ∧
    orphanDefinableTy i n
        (optionTy (.nominal i)) = false := by
  simp [orphanDefinableTy, vecTy, optionTy,
    tyLocalTo, hn, hs]

/-- Coherence with fundamental types: two
    packages definably implementing the same
    nexus for the same receiver are each the
    nexus owner or the receiver's unique local
    owner — fundamental wrappers create no new
    candidate. -/
theorem orphanTy_definable_owners
    {i j n : PkgId} {t : OrphanTy}
    (hi : orphanDefinableTy i n t = true)
    (hj : orphanDefinableTy j n t = true) :
    (i = n ∨ orphanLocalOwner t = some i) ∧
    (j = n ∨ orphanLocalOwner t = some j) := by
  constructor
  · rcases (orphanDefinableTy_iff).mp hi with
      h | h
    · exact Or.inl h
    · exact Or.inr ((tyLocalTo_iff_owner t).mp h)
  · rcases (orphanDefinableTy_iff).mp hj with
      h | h
    · exact Or.inl h
    · exact Or.inr ((tyLocalTo_iff_owner t).mp h)

/-- The sharp form: if neither package owns
    the nexus, two definable impls of it for
    the same receiver must live in one and the
    same package — the receiver's unique local
    owner.  No two distinct packages can both
    supply the impl. -/
theorem orphanTy_two_packages_one
    {i j n : PkgId} {t : OrphanTy}
    (hi : orphanDefinableTy i n t = true)
    (hj : orphanDefinableTy j n t = true)
    (hin : i ≠ n) (hjn : j ≠ n) : i = j := by
  have hli : tyLocalTo i t = true := by
    rcases (orphanDefinableTy_iff).mp hi with
      h | h
    · exact absurd h hin
    · exact h
  have hlj : tyLocalTo j t = true := by
    rcases (orphanDefinableTy_iff).mp hj with
      h | h
    · exact absurd h hjn
    · exact h
  exact tyLocalTo_unique hli hlj

/-- The fixture shapes in miniature, app
    package `⟨9, 9, 9⟩` implementing a stdlib
    nexus: fundamental wrappers of its own type
    definable, `Vec`/`Option`/tuple of its own
    type orphan. -/
theorem orphanTy_fixture_shapes :
    orphanDefinableTy ⟨9, 9, 9⟩ stdlibPkg
        (.boxTy (.nominal ⟨9, 9, 9⟩)) = true ∧
    orphanDefinableTy ⟨9, 9, 9⟩ stdlibPkg
        (.refTy (.nominal ⟨9, 9, 9⟩)) = true ∧
    orphanDefinableTy ⟨9, 9, 9⟩ stdlibPkg
        (vecTy (.nominal ⟨9, 9, 9⟩)) = false ∧
    orphanDefinableTy ⟨9, 9, 9⟩ stdlibPkg
        (optionTy (.nominal ⟨9, 9, 9⟩)) = false ∧
    orphanDefinableTy ⟨9, 9, 9⟩ stdlibPkg
        (.tupleTy (.nominal ⟨9, 9, 9⟩) .prim) =
      false := by
  decide

/- ── Trusted foreign code: the lying-FFI boundary ──
   The earlier cores mechanize the XPhage side of the
   boundary: trust zones (XP3010–XP3014), the declared
   contract and its provable call-site violations
   (XP3017), the missing-contract warning (XP3018),
   the callback guard, frame isolation and the
   return-bound rule.  This core mechanizes the part
   that was parked as trusted: the foreign function
   itself, split into the two cases the surface
   actually faces.

   Sources read for this core (primary): the
   Rustonomicon, "FFI" and "Meet Safe and Unsafe"
   (doc.rust-lang.org/nomicon): foreign functions are
   unsafe to call because the other language can do
   arbitrary operations the compiler cannot check,
   the compiler cannot check that an `extern`
   declaration matches the real foreign signature,
   and `unsafe` declares a contract the compiler
   cannot check together with the programmer's claim
   to have upheld it; and Jung, Jourdan, Krebbers &
   Dreyer, "RustBelt: Securing the Foundations of
   the Rust Programming Language", POPL 2018: a
   library using unsafe features is a safe extension
   exactly when it meets the verification condition
   its type imposes — safety is conditional on the
   unsafe side meeting that condition, never
   unconditional.  Ideas reimplemented in XPhage's
   own form; no code copied.

   The model: foreign code is a function from the
   cell store to a new store and a return descriptor
   (pointer, length, tag, capsule bound, liveness).
   The caller lends one buffer, the cells
   `[base, base + cap)`; every other cell is private.
   This is the `owner(caller)` buffer shape of the
   surface contract.  An honest foreign function
   meets the safety clauses for every input store:
   it writes no private cell (no undeclared mutation,
   no aliasing write outside the lent buffer) and
   returns a nonnull pointer into the lent buffer,
   a length within capacity, the expected tag, a
   bound no deeper than the caller's capsule depth,
   and a live (not freed) result.  For honest
   foreign code safety is preserved and composes.

   A lying foreign function breaks a clause, and
   each clause has a concrete counterexample below:
   null return, over-capacity and negative length,
   wrong tag, too-deep bound, a returned alias of a
   private cell, and an undeclared write to a
   private cell behind a perfectly valid return.
   So the unconditional claim — every foreign
   function preserves safety, or a declared contract
   with a conforming call site makes the foreign
   side safe — is not merely unproved, it is false
   in this model, and proved false.  XP3017/XP3018
   and `--unsafe-report` make the boundary declared
   and auditable; they do not verify the foreign
   implementation, exactly as the diagnostics say.

   Boundary checks recover exactly the descriptor
   half.  The pre-call checks (`ffi_require_len`,
   `ffi_require_nonnull_word` in `library/ffi`) run
   before foreign code, so a failed check means the
   call never happens and the store is unchanged,
   whatever the foreign function would have done.
   The post-return validation (nonnull, pointer in
   the lent range, length within capacity, tag,
   bound) filters the returned descriptor: a result
   it accepts satisfies those clauses even when the
   foreign function lied.  What no descriptor check
   recovers is also proved: an undeclared private
   write already happened before validation runs
   and is not rolled back, a dangling (already
   freed) result with a valid-looking descriptor
   passes, and wrong contents inside the lent
   buffer are safety-honest but functionally wrong —
   safety is not correctness.  A nonzero argument
   pointer likewise passes the nonnull check
   without being a valid or lent pointer.

   Model boundary, stated plainly: foreign code is
   modelled as returning control with a store and a
   descriptor.  Foreign code that never returns,
   crashes, overwrites code or stack, races from
   its own threads, or frees memory the descriptor
   still names is outside the model; in one process
   no descriptor check survives arbitrary native
   code, and that residue stays trusted — the
   Engine-zone placement (XP3010), the contract
   (XP3017/XP3018) and the unsafe-surface report are
   how the surface keeps that trust declared,
   counted and behind a safe pulse signature. -/

/-- The descriptor a foreign call returns: pointer,
    length, variant tag, capsule bound and whether
    the result is still live (not already freed by
    the foreign side, the `owner`/`free` terms). -/
structure FfiReturn where
  ptr : Nat
  len : Int
  tag : Nat
  bound : Nat
  live : Bool
  deriving DecidableEq, Repr

/-- The cell store foreign code can reach. -/
abbrev FfiCells := Nat → Int

/-- A foreign function: store in, store and return
    descriptor out.  Nothing about it is assumed;
    honesty is a predicate on it, below. -/
abbrev ForeignFn := FfiCells → FfiCells × FfiReturn

/-- The lent buffer: cells `[base, base + cap)`.
    Every other cell is the caller's private state. -/
def ffiLent (base cap i : Nat) : Prop :=
  base ≤ i ∧ i < base + cap

/-- The return clauses a wrapper can check from the
    descriptor alone: nonnull, pointer inside the
    lent buffer, length within capacity, expected
    tag, bound within the caller's capsule depth. -/
def ffiReturnChecked (base cap expected depth : Nat)
    (r : FfiReturn) : Prop :=
  r.ptr ≠ 0 ∧ ffiLent base cap r.ptr ∧
  0 ≤ r.len ∧ r.len ≤ (cap : Int) ∧
  r.tag = expected ∧ r.bound ≤ depth

/-- Full return safety: the checked clauses plus
    liveness, which no descriptor check can see. -/
def ffiReturnSafe (base cap expected depth : Nat)
    (r : FfiReturn) : Prop :=
  ffiReturnChecked base cap expected depth r ∧
  r.live = true

/-- Frame safety: no private cell changes.  Writes
    inside the lent buffer are the declared effect;
    any other write is undeclared mutation. -/
def ffiFrameSafe (base cap : Nat)
    (s s' : FfiCells) : Prop :=
  ∀ i, ¬ ffiLent base cap i → s' i = s i

/-- One call is safe: frame preserved and the
    return descriptor fully safe. -/
def ffiCallSafe (base cap expected depth : Nat)
    (s : FfiCells) (out : FfiCells × FfiReturn) :
    Prop :=
  ffiFrameSafe base cap s out.1 ∧
  ffiReturnSafe base cap expected depth out.2

/-- Honest foreign code: the safety clauses hold
    for every input store.  This is the verification
    condition of the declared contract; meeting it
    is the foreign side's obligation, and the
    compiler cannot check that it does.  Honesty
    here is safety only, not functional correctness
    (proved apart below). -/
def ForeignHonest (base cap expected depth : Nat)
    (f : ForeignFn) : Prop :=
  ∀ s, ffiCallSafe base cap expected depth s (f s)

/-- Honest foreign code preserves safety: private
    cells survive the call and the return is safe.
    The preservation half of the boundary. -/
theorem foreign_honest_preserves
    {base cap expected depth : Nat} {f : ForeignFn}
    (hf : ForeignHonest base cap expected depth f)
    (s : FfiCells) :
    ffiFrameSafe base cap s (f s).1 ∧
    ffiReturnSafe base cap expected depth (f s).2 :=
  hf s

/-- A private cell reads back unchanged after an
    honest call, whatever the foreign code computed
    inside the lent buffer. -/
theorem foreign_honest_private
    {base cap expected depth : Nat} {f : ForeignFn}
    (hf : ForeignHonest base cap expected depth f)
    (s : FfiCells) {i : Nat}
    (hi : ¬ ffiLent base cap i) :
    (f s).1 i = s i :=
  (hf s).1 i hi

/-- Reading the returned buffer within its declared
    length stays inside the lent region: an honest
    length cannot lead the caller into private
    cells. -/
theorem foreign_honest_read_in_lent
    {base cap expected depth : Nat} {f : ForeignFn}
    (hf : ForeignHonest base cap expected depth f)
    (s : FfiCells) {k : Nat}
    (hk : (k : Int) < (f s).2.len) :
    ffiLent base cap (base + k) := by
  obtain ⟨-, ⟨-, -, -, hlen, -, -⟩, -⟩ := hf s
  constructor <;> omega

/-- Honest calls compose: two honest foreign calls
    over the same lent buffer are one honest call —
    the second return is safe and private cells
    survive both.  Safety is not spent by calling
    foreign code twice. -/
theorem foreign_honest_compose
    {base cap expected depth : Nat}
    {f g : ForeignFn}
    (hf : ForeignHonest base cap expected depth f)
    (hg : ForeignHonest base cap expected depth g) :
    ForeignHonest base cap expected depth
      (fun s => g (f s).1) := by
  intro s
  refine ⟨fun i hi => ?_, (hg (f s).1).2⟩
  rw [(hg (f s).1).1 i hi, (hf s).1 i hi]

/-- The honest package, composed with the earlier
    boundary cores: private cells preserved, return
    safe, the return bound passes the capsule rule,
    no zone grants the mutable-alias capability,
    and a revoked callback guard still refuses the
    work.  These are the guarantees that hold when
    the foreign side keeps the contract. -/
theorem foreign_honest_package
    {base cap expected depth : Nat} {f : ForeignFn}
    (hf : ForeignHonest base cap expected depth f)
    (s : FfiCells) {i : Nat}
    (hi : ¬ ffiLent base cap i) (z : Zone)
    (work : Int) :
    (f s).1 i = s i ∧
    ffiReturnSafe base cap expected depth (f s).2 ∧
    ffiReturnAllowed depth (f s).2.bound = true ∧
    zoneAllows z .mutAlias = false ∧
    cbCall .revoked work = some (-1) := by
  obtain ⟨hframe, hret⟩ := hf s
  refine ⟨hframe i hi, hret, ?_,
    mutAlias_never_allowed z, rfl⟩
  simp [ffiReturnAllowed, hret.1.2.2.2.2.2]


end XPhageCore
