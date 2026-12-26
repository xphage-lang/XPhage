/- XPhage formal core — Frontend: raw AST, sema elaboration, linking, scheduling, locks.
   Split from the single-file XPhageCore.lean;
   declaration names and statements unchanged. -/

import XPhageCore.Semantics

namespace XPhageCore

/- ── Front end: raw AST, sema elaboration ──

   The lowering section above is stated for the
   modelled surface fragment and assumes the
   reserved-register discipline (`ConcNoTmp`:
   the program never reads the scratch register
   `tmp`).  Its honest-scope note names the gap:
   nothing showed a front end producing that
   shape or enforcing that discipline.  This
   section models that front end at the same
   fragment scale and derives the discipline
   instead of assuming it.

   Primary sources for the shape.  Jacques-Henri
   Jourdan, François Pottier & Xavier Leroy,
   "Validating LR(1) Parsers", ESOP 2012: a
   verified compiler's parsing pass needs its
   own correctness evidence — the parser is
   correct with respect to a grammar
   specification, by validation of the automaton
   against the grammar, and that evidence is
   what lets the rest of the compiler trust the
   tree it receives.  Here the raw tree below is
   exactly that received shape, and the honest
   limit is stated plainly: no grammar, lexer or
   LR automaton is modelled, so nothing here
   shows the real parser produces this tree from
   source text — that validation is still owed.
   Andrew K. Wright & Matthias Felleisen, "A
   syntactic approach to type soundness",
   Information and Computation 115(1), 1994:
   static semantics is a judgement over syntax,
   and soundness is proved syntactically
   (progress and preservation) rather than by
   denotation.  The sema pass below is that
   idea at fragment scale: a decidable
   well-formedness checker over the raw tree,
   proved sound and complete with respect to
   elaboration — the checker accepts exactly
   the raw programs that elaborate, so an
   accepted program is never stuck in sema and
   a rejected one is rejected for a named
   reason (an undeclared name).  Nicolaas
   Govert de Bruijn, "Lambda calculus notation
   with nameless dummies", Indagationes
   Mathematicae 34, 1972: occurrences of a
   variable are replaced by integers, so the
   elaborated form carries no names.  The
   elaboration below is that move at statement
   level: raw names are resolved through an
   environment to register slots, and the
   surface fragment the earlier sections prove
   things about is the nameless form.  Robert
   Harper, "Practical Foundations for
   Programming Languages", 2nd ed., 2016, for
   the surface/core distinction itself: the
   front end elaborates a surface language into
   a core language whose semantics is the one
   proved about.  The rules and proofs are
   written in this file's own style; no code is
   taken from those works.

   Model.  `RawExpr`/`RawOp`/`RawConc` are the
   parser-output shape for the same fragment
   the surface layer covers: literals, named
   variable occurrences, addition and equality;
   assignment to a name, plain/acquire reads
   into a name, plain/release writes,
   sequencing, value-dependent if/else, bounded
   `repeatN`; acquire/release/acq-rel fences
   and structured spawn/join.  Names are `Nat`
   identifiers, as locations and registers
   already are in this file.  An environment
   `SemaEnv` maps a name to the register slot sema
   assigned it, or `none` if the name was never
   declared.  `elabExpr`/`elabOp`/`elabConc`
   elaborate raw to surface, failing (`none`)
   exactly when some occurring name is
   undeclared.  `rawExprWF`/`rawOpWF`/
   `rawConcWF` are the decidable sema checker:
   every occurring name is declared.
   `SemaEnvReserves tmp env` says no declared name
   was assigned the scratch slot — the
   allocator's side of the reserved-register
   discipline.  `semaEnvOfNames tmp declared` is a
   concrete allocator: a declared name `x` gets
   slot `slotOf tmp x`, which skips `tmp`, so
   reservation and injectivity (distinct names,
   distinct slots — no aliasing) are proved of
   the allocator, not assumed of it.

   What is proved: the checker is sound and
   complete with respect to elaboration at all
   three layers (accepts exactly what
   elaborates; rejects exactly what does not);
   an undeclared name is rejected and fails
   elaboration, in expression, assignment and
   read-target position; elaboration preserves
   statement shape and access mode (a raw plain
   write elaborates only to a surface plain
   write at the same location, and likewise
   acquire read, release write, fences,
   spawn/join); under a reserving environment
   every elaborated program satisfies
   `ConcNoTmp tmp` — lowering's assumption is
   derived from the front end, not assumed of
   the program; the concrete allocator reserves
   the scratch, is injective, and resolves
   exactly the declared names; and the composed
   front-end theorem: for a raw program that
   elaborates under a reserving environment,
   surface runs and lowered core runs have
   exactly the same traces and final memory, so
   the whole path raw → surface → core adds and
   removes no observable behaviour.

   Honest scope.  This is a modelled front end
   for the modelled fragment, not the real
   parser or the real semantic analysis: there
   is no lexer, grammar or LR automaton (the
   Jourdan–Pottier–Leroy validation of the real
   parser against a grammar is still owed), no
   types beyond declaredness (no ownership,
   borrowing, capsule or effect checking — the
   Wright–Felleisen progress/preservation pair
   for the real type system is not claimed
   here), no scopes, shadowing, functions,
   aggregates, calls, locks, RMW statements or
   unbounded loops, and the allocator is the
   fragment's slot assignment, not the real
   register allocator.  The real optimization
   pipeline, assembling and linking, and
   interleaving/scheduling remain unmodelled.
   No whole-language or Rust-level claim is
   made; the limitations section stays. -/

/-- Raw expressions: the parser-output shape.
    Variable occurrences carry names, not
    register slots. -/
inductive RawExpr where
  | lit (n : Nat)
  | var (x : Nat)
  | add (a b : RawExpr)
  | eq (a b : RawExpr)
  deriving DecidableEq, Repr

/-- Raw single-thread statements, mirroring the
    surface fragment with named targets. -/
inductive RawOp where
  | skip
  | assign (x : Nat) (e : RawExpr)
  | plainWrite (loc : Nat) (e : RawExpr)
  | plainRead (loc x : Nat)
  | acquireRead (loc x : Nat)
  | releaseWrite (loc : Nat) (e : RawExpr)
  | seq (s1 s2 : RawOp)
  | ifElse (e : RawExpr) (s1 s2 : RawOp)
  | repeatN (n : Nat) (s : RawOp)
  deriving DecidableEq, Repr

/-- Raw concurrent statements: fences and
    structured spawn/join over raw base
    statements. -/
inductive RawConc where
  | base (s : RawOp)
  | fenceAcquire
  | fenceRelease
  | fenceAcqRel
  | seq (s1 s2 : RawConc)
  | ifElse (e : RawExpr) (s1 s2 : RawConc)
  | repeatN (n : Nat) (s : RawConc)
  | spawnJoin (child : Nat) (s : RawConc)
  deriving DecidableEq, Repr

/-- A sema environment: the register slot each
    declared name was assigned, `none` for a
    name that was never declared. -/
abbrev SemaEnv := Nat → Option Nat

/-- The allocator's side of the
    reserved-register discipline: no declared
    name holds the scratch slot. -/
def SemaEnvReserves (tmp : Nat) (env : SemaEnv) : Prop :=
  ∀ x r, env x = some r → r ≠ tmp

/-- No aliasing: distinct declared names hold
    distinct slots. -/
def SemaEnvInj (env : SemaEnv) : Prop :=
  ∀ x y r, env x = some r → env y = some r →
    x = y

/-- Elaborate a raw expression: names resolve
    to their slots; an undeclared name fails. -/
def elabExpr (env : SemaEnv) : RawExpr →
    Option OpExpr
  | .lit n => some (.lit n)
  | .var x => (env x).map .reg
  | .add a b => do
      let a' ← elabExpr env a
      let b' ← elabExpr env b
      return .add a' b'
  | .eq a b => do
      let a' ← elabExpr env a
      let b' ← elabExpr env b
      return .eq a' b'

/-- Elaborate a raw single-thread statement. -/
def elabOp (env : SemaEnv) : RawOp → Option OpStmt
  | .skip => some .skip
  | .assign x e => do
      let r ← env x
      let e' ← elabExpr env e
      return .assign r e'
  | .plainWrite loc e => do
      let e' ← elabExpr env e
      return .plainWrite loc e'
  | .plainRead loc x => do
      let r ← env x
      return .plainRead loc r
  | .acquireRead loc x => do
      let r ← env x
      return .acquireRead loc r
  | .releaseWrite loc e => do
      let e' ← elabExpr env e
      return .releaseWrite loc e'
  | .seq s1 s2 => do
      let s1' ← elabOp env s1
      let s2' ← elabOp env s2
      return .seq s1' s2'
  | .ifElse e s1 s2 => do
      let e' ← elabExpr env e
      let s1' ← elabOp env s1
      let s2' ← elabOp env s2
      return .ifElse e' s1' s2'
  | .repeatN n s => do
      let s' ← elabOp env s
      return .repeatN n s'

/-- Elaborate a raw concurrent statement. -/
def elabConc (env : SemaEnv) : RawConc →
    Option ConcStmt
  | .base s => (elabOp env s).map .base
  | .fenceAcquire => some .fenceAcquire
  | .fenceRelease => some .fenceRelease
  | .fenceAcqRel => some .fenceAcqRel
  | .seq s1 s2 => do
      let s1' ← elabConc env s1
      let s2' ← elabConc env s2
      return .seq s1' s2'
  | .ifElse e s1 s2 => do
      let e' ← elabExpr env e
      let s1' ← elabConc env s1
      let s2' ← elabConc env s2
      return .ifElse e' s1' s2'
  | .repeatN n s => do
      let s' ← elabConc env s
      return .repeatN n s'
  | .spawnJoin child s => do
      let s' ← elabConc env s
      return .spawnJoin child s'

/-- The decidable sema checker, expression
    layer: every occurring name is declared. -/
def rawExprWF (env : SemaEnv) : RawExpr → Bool
  | .lit _ => true
  | .var x => (env x).isSome
  | .add a b => rawExprWF env a && rawExprWF env b
  | .eq a b => rawExprWF env a && rawExprWF env b

/-- The checker, single-thread layer. -/
def rawOpWF (env : SemaEnv) : RawOp → Bool
  | .skip => true
  | .assign x e =>
      (env x).isSome && rawExprWF env e
  | .plainWrite _ e => rawExprWF env e
  | .plainRead _ x => (env x).isSome
  | .acquireRead _ x => (env x).isSome
  | .releaseWrite _ e => rawExprWF env e
  | .seq s1 s2 => rawOpWF env s1 && rawOpWF env s2
  | .ifElse e s1 s2 =>
      rawExprWF env e && rawOpWF env s1 &&
        rawOpWF env s2
  | .repeatN _ s => rawOpWF env s

/-- The checker, concurrent layer. -/
def rawConcWF (env : SemaEnv) : RawConc → Bool
  | .base s => rawOpWF env s
  | .fenceAcquire => true
  | .fenceRelease => true
  | .fenceAcqRel => true
  | .seq s1 s2 =>
      rawConcWF env s1 && rawConcWF env s2
  | .ifElse e s1 s2 =>
      rawExprWF env e && rawConcWF env s1 &&
        rawConcWF env s2
  | .repeatN _ s => rawConcWF env s
  | .spawnJoin _ s => rawConcWF env s

/-- Checker soundness and completeness,
    expression layer: the checker accepts
    exactly the raw expressions that elaborate.
    An accepted expression is never stuck in
    sema; a rejected one does not elaborate. -/
theorem rawExprWF_iff_elab (env : SemaEnv)
    (e : RawExpr) :
    rawExprWF env e = true ↔
      ∃ e', elabExpr env e = some e' := by
  induction e with
  | lit n => simp [rawExprWF, elabExpr]
  | var x =>
      cases h : env x <;>
        simp [rawExprWF, elabExpr, h]
  | add a b iha ihb =>
      constructor
      · intro h
        simp only [rawExprWF, Bool.and_eq_true] at h
        obtain ⟨a', ha⟩ := iha.mp h.1
        obtain ⟨b', hb⟩ := ihb.mp h.2
        exact ⟨.add a' b', by
          simp [elabExpr, ha, hb]⟩
      · rintro ⟨e', h⟩
        cases ha : elabExpr env a with
        | none => simp [elabExpr, ha] at h
        | some a' =>
            cases hb : elabExpr env b with
            | none => simp [elabExpr, ha, hb] at h
            | some b' =>
                simp only [rawExprWF, Bool.and_eq_true]
                exact ⟨iha.mpr ⟨a', ha⟩,
                  ihb.mpr ⟨b', hb⟩⟩
  | eq a b iha ihb =>
      constructor
      · intro h
        simp only [rawExprWF, Bool.and_eq_true] at h
        obtain ⟨a', ha⟩ := iha.mp h.1
        obtain ⟨b', hb⟩ := ihb.mp h.2
        exact ⟨.eq a' b', by
          simp [elabExpr, ha, hb]⟩
      · rintro ⟨e', h⟩
        cases ha : elabExpr env a with
        | none => simp [elabExpr, ha] at h
        | some a' =>
            cases hb : elabExpr env b with
            | none => simp [elabExpr, ha, hb] at h
            | some b' =>
                simp only [rawExprWF, Bool.and_eq_true]
                exact ⟨iha.mpr ⟨a', ha⟩,
                  ihb.mpr ⟨b', hb⟩⟩

/-- Checker soundness and completeness,
    single-thread layer. -/
theorem rawOpWF_iff_elab (env : SemaEnv) (s : RawOp) :
    rawOpWF env s = true ↔
      ∃ s', elabOp env s = some s' := by
  induction s with
  | skip => simp [rawOpWF, elabOp]
  | assign x e =>
      constructor
      · intro h
        simp only [rawOpWF, Bool.and_eq_true] at h
        cases hx : env x with
        | none => simp [hx] at h
        | some r =>
            obtain ⟨e', he⟩ :=
              (rawExprWF_iff_elab env e).mp h.2
            exact ⟨.assign r e', by
              simp [elabOp, hx, he]⟩
      · rintro ⟨s', h⟩
        cases hx : env x with
        | none => simp [elabOp, hx] at h
        | some r =>
            cases he : elabExpr env e with
            | none => simp [elabOp, hx, he] at h
            | some e' =>
                simp only [rawOpWF, Bool.and_eq_true]
                exact ⟨by simp [hx],
                  (rawExprWF_iff_elab env e).mpr
                    ⟨e', he⟩⟩
  | plainWrite loc e =>
      constructor
      · intro h
        obtain ⟨e', he⟩ :=
          (rawExprWF_iff_elab env e).mp h
        exact ⟨.plainWrite loc e', by
          simp [elabOp, he]⟩
      · rintro ⟨s', h⟩
        cases he : elabExpr env e with
        | none => simp [elabOp, he] at h
        | some e' =>
            exact (rawExprWF_iff_elab env e).mpr
              ⟨e', he⟩
  | plainRead loc x =>
      cases hx : env x <;>
        simp [rawOpWF, elabOp, hx]
  | acquireRead loc x =>
      cases hx : env x <;>
        simp [rawOpWF, elabOp, hx]
  | releaseWrite loc e =>
      constructor
      · intro h
        obtain ⟨e', he⟩ :=
          (rawExprWF_iff_elab env e).mp h
        exact ⟨.releaseWrite loc e', by
          simp [elabOp, he]⟩
      · rintro ⟨s', h⟩
        cases he : elabExpr env e with
        | none => simp [elabOp, he] at h
        | some e' =>
            exact (rawExprWF_iff_elab env e).mpr
              ⟨e', he⟩
  | seq s1 s2 ih1 ih2 =>
      constructor
      · intro h
        simp only [rawOpWF, Bool.and_eq_true] at h
        obtain ⟨s1', h1⟩ := ih1.mp h.1
        obtain ⟨s2', h2⟩ := ih2.mp h.2
        exact ⟨.seq s1' s2', by
          simp [elabOp, h1, h2]⟩
      · rintro ⟨s', h⟩
        cases h1 : elabOp env s1 with
        | none => simp [elabOp, h1] at h
        | some s1' =>
            cases h2 : elabOp env s2 with
            | none => simp [elabOp, h1, h2] at h
            | some s2' =>
                simp only [rawOpWF, Bool.and_eq_true]
                exact ⟨ih1.mpr ⟨s1', h1⟩,
                  ih2.mpr ⟨s2', h2⟩⟩
  | ifElse e s1 s2 ih1 ih2 =>
      constructor
      · intro h
        simp only [rawOpWF, Bool.and_eq_true] at h
        obtain ⟨e', he⟩ :=
          (rawExprWF_iff_elab env e).mp h.1.1
        obtain ⟨s1', h1⟩ := ih1.mp h.1.2
        obtain ⟨s2', h2⟩ := ih2.mp h.2
        exact ⟨.ifElse e' s1' s2', by
          simp [elabOp, he, h1, h2]⟩
      · rintro ⟨s', h⟩
        cases he : elabExpr env e with
        | none => simp [elabOp, he] at h
        | some e' =>
            cases h1 : elabOp env s1 with
            | none => simp [elabOp, he, h1] at h
            | some s1' =>
                cases h2 : elabOp env s2 with
                | none =>
                    simp [elabOp, he, h1, h2] at h
                | some s2' =>
                    simp only [rawOpWF,
                      Bool.and_eq_true]
                    exact ⟨⟨(rawExprWF_iff_elab env
                        e).mpr ⟨e', he⟩,
                      ih1.mpr ⟨s1', h1⟩⟩,
                      ih2.mpr ⟨s2', h2⟩⟩
  | repeatN n s ih =>
      constructor
      · intro h
        obtain ⟨s', hs⟩ := ih.mp h
        exact ⟨.repeatN n s', by
          simp [elabOp, hs]⟩
      · rintro ⟨s', h⟩
        cases hs : elabOp env s with
        | none => simp [elabOp, hs] at h
        | some s'' => exact ih.mpr ⟨s'', hs⟩

/-- Checker soundness and completeness,
    concurrent layer. -/
theorem rawConcWF_iff_elab (env : SemaEnv)
    (s : RawConc) :
    rawConcWF env s = true ↔
      ∃ s', elabConc env s = some s' := by
  induction s with
  | base s =>
      constructor
      · intro h
        obtain ⟨s', hs⟩ :=
          (rawOpWF_iff_elab env s).mp h
        exact ⟨.base s', by simp [elabConc, hs]⟩
      · rintro ⟨s', h⟩
        cases hs : elabOp env s with
        | none => simp [elabConc, hs] at h
        | some s'' =>
            exact (rawOpWF_iff_elab env s).mpr
              ⟨s'', hs⟩
  | fenceAcquire => simp [rawConcWF, elabConc]
  | fenceRelease => simp [rawConcWF, elabConc]
  | fenceAcqRel => simp [rawConcWF, elabConc]
  | seq s1 s2 ih1 ih2 =>
      constructor
      · intro h
        simp only [rawConcWF, Bool.and_eq_true] at h
        obtain ⟨s1', h1⟩ := ih1.mp h.1
        obtain ⟨s2', h2⟩ := ih2.mp h.2
        exact ⟨.seq s1' s2', by
          simp [elabConc, h1, h2]⟩
      · rintro ⟨s', h⟩
        cases h1 : elabConc env s1 with
        | none => simp [elabConc, h1] at h
        | some s1' =>
            cases h2 : elabConc env s2 with
            | none => simp [elabConc, h1, h2] at h
            | some s2' =>
                simp only [rawConcWF,
                  Bool.and_eq_true]
                exact ⟨ih1.mpr ⟨s1', h1⟩,
                  ih2.mpr ⟨s2', h2⟩⟩
  | ifElse e s1 s2 ih1 ih2 =>
      constructor
      · intro h
        simp only [rawConcWF, Bool.and_eq_true] at h
        obtain ⟨e', he⟩ :=
          (rawExprWF_iff_elab env e).mp h.1.1
        obtain ⟨s1', h1⟩ := ih1.mp h.1.2
        obtain ⟨s2', h2⟩ := ih2.mp h.2
        exact ⟨.ifElse e' s1' s2', by
          simp [elabConc, he, h1, h2]⟩
      · rintro ⟨s', h⟩
        cases he : elabExpr env e with
        | none => simp [elabConc, he] at h
        | some e' =>
            cases h1 : elabConc env s1 with
            | none => simp [elabConc, he, h1] at h
            | some s1' =>
                cases h2 : elabConc env s2 with
                | none =>
                    simp [elabConc, he, h1, h2] at h
                | some s2' =>
                    simp only [rawConcWF,
                      Bool.and_eq_true]
                    exact ⟨⟨(rawExprWF_iff_elab env
                        e).mpr ⟨e', he⟩,
                      ih1.mpr ⟨s1', h1⟩⟩,
                      ih2.mpr ⟨s2', h2⟩⟩
  | repeatN n s ih =>
      constructor
      · intro h
        obtain ⟨s', hs⟩ := ih.mp h
        exact ⟨.repeatN n s', by
          simp [elabConc, hs]⟩
      · rintro ⟨s', h⟩
        cases hs : elabConc env s with
        | none => simp [elabConc, hs] at h
        | some s'' => exact ih.mpr ⟨s'', hs⟩
  | spawnJoin child s ih =>
      constructor
      · intro h
        obtain ⟨s', hs⟩ := ih.mp h
        exact ⟨.spawnJoin child s', by
          simp [elabConc, hs]⟩
      · rintro ⟨s', h⟩
        cases hs : elabConc env s with
        | none => simp [elabConc, hs] at h
        | some s'' => exact ih.mpr ⟨s'', hs⟩

/-- Rejection is exact: the checker rejects a
    raw concurrent program exactly when
    elaboration fails. -/
theorem rawConcWF_false_iff (env : SemaEnv)
    (s : RawConc) :
    rawConcWF env s = false ↔
      elabConc env s = none := by
  constructor
  · intro h
    cases he : elabConc env s with
    | none => rfl
    | some s' =>
        have := (rawConcWF_iff_elab env s).mpr
          ⟨s', he⟩
        rw [h] at this
        exact Bool.false_ne_true this |>.elim
  · intro h
    cases hw : rawConcWF env s with
    | false => rfl
    | true =>
        obtain ⟨s', hs⟩ :=
          (rawConcWF_iff_elab env s).mp hw
        rw [h] at hs
        cases hs

/-- An undeclared name is rejected and fails
    elaboration, in expression position. -/
theorem elabExpr_var_undeclared {env : SemaEnv}
    {x : Nat} (h : env x = none) :
    elabExpr env (.var x) = none ∧
    rawExprWF env (.var x) = false := by
  simp [elabExpr, rawExprWF, h]

/-- An undeclared assignment target is rejected
    and fails elaboration. -/
theorem elabOp_assign_undeclared {env : SemaEnv}
    {x : Nat} {e : RawExpr} (h : env x = none) :
    elabOp env (.assign x e) = none ∧
    rawOpWF env (.assign x e) = false := by
  simp [elabOp, rawOpWF, h]

/-- An undeclared read target is rejected and
    fails elaboration, plain and acquire. -/
theorem elabOp_read_undeclared {env : SemaEnv}
    {loc x : Nat} (h : env x = none) :
    elabOp env (.plainRead loc x) = none ∧
    elabOp env (.acquireRead loc x) = none ∧
    rawOpWF env (.plainRead loc x) = false ∧
    rawOpWF env (.acquireRead loc x) = false := by
  simp [elabOp, rawOpWF, h]

/-- Elaboration preserves access shape and mode:
    a raw plain write elaborates only to a
    surface plain write at the same location, a
    raw release write only to a release write,
    a raw acquire read only to an acquire read
    at the same location.  Sema cannot silently
    change a mode. -/
theorem elabOp_mode_shape {env : SemaEnv}
    {loc : Nat} {e : RawExpr} {s' : OpStmt} :
    (elabOp env (.plainWrite loc e) = some s' →
      ∃ e', s' = .plainWrite loc e') ∧
    (elabOp env (.releaseWrite loc e) = some s' →
      ∃ e', s' = .releaseWrite loc e') ∧
    (∀ x, elabOp env (.acquireRead loc x) =
        some s' →
      ∃ r, s' = .acquireRead loc r) := by
  refine ⟨fun h => ?_, fun h => ?_, fun x h => ?_⟩
  · cases he : elabExpr env e with
    | none => simp [elabOp, he] at h
    | some e' =>
        simp [elabOp, he] at h
        exact ⟨e', h.symm⟩
  · cases he : elabExpr env e with
    | none => simp [elabOp, he] at h
    | some e' =>
        simp [elabOp, he] at h
        exact ⟨e', h.symm⟩
  · cases hx : env x with
    | none => simp [elabOp, hx] at h
    | some r =>
        simp [elabOp, hx] at h
        exact ⟨r, h.symm⟩

/-- Fences and spawn/join keep their mode and
    structure through elaboration. -/
theorem elabConc_fence_shape {env : SemaEnv} :
    elabConc env .fenceAcquire =
      some .fenceAcquire ∧
    elabConc env .fenceRelease =
      some .fenceRelease ∧
    elabConc env .fenceAcqRel =
      some .fenceAcqRel ∧
    (∀ child s s',
      elabConc env (.spawnJoin child s) =
        some s' →
      ∃ t, s' = .spawnJoin child t) := by
  refine ⟨rfl, rfl, rfl, fun child s s' h => ?_⟩
  cases hs : elabConc env s with
  | none => simp [elabConc, hs] at h
  | some t =>
      simp [elabConc, hs] at h
      exact ⟨t, h.symm⟩

/-- The derived discipline, expression layer:
    under a reserving environment, an elaborated
    expression never reads the scratch. -/
theorem elabExpr_noTmp {tmp : Nat} {env : SemaEnv}
    (hres : SemaEnvReserves tmp env) {e : RawExpr}
    {e' : OpExpr} (h : elabExpr env e = some e') :
    ExprNoTmp tmp e' := by
  induction e generalizing e' with
  | lit n =>
      simp [elabExpr] at h
      subst h
      trivial
  | var x =>
      cases hx : env x with
      | none => simp [elabExpr, hx] at h
      | some r =>
          simp [elabExpr, hx] at h
          subst h
          exact hres x r hx
  | add a b iha ihb =>
      cases ha : elabExpr env a with
      | none => simp [elabExpr, ha] at h
      | some a' =>
          cases hb : elabExpr env b with
          | none => simp [elabExpr, ha, hb] at h
          | some b' =>
              simp [elabExpr, ha, hb] at h
              subst h
              exact ⟨iha ha, ihb hb⟩
  | eq a b iha ihb =>
      cases ha : elabExpr env a with
      | none => simp [elabExpr, ha] at h
      | some a' =>
          cases hb : elabExpr env b with
          | none => simp [elabExpr, ha, hb] at h
          | some b' =>
              simp [elabExpr, ha, hb] at h
              subst h
              exact ⟨iha ha, ihb hb⟩

/-- The derived discipline, single-thread
    layer: an elaborated statement never reads
    the scratch.  Assignment and read targets
    may be any declared slot; reservation keeps
    every declared slot off the scratch. -/
theorem elabOp_noTmp {tmp : Nat} {env : SemaEnv}
    (hres : SemaEnvReserves tmp env) {s : RawOp}
    {s' : OpStmt} (h : elabOp env s = some s') :
    OpNoTmp tmp s' := by
  induction s generalizing s' with
  | skip =>
      simp [elabOp] at h
      subst h
      trivial
  | assign x e =>
      cases hx : env x with
      | none => simp [elabOp, hx] at h
      | some r =>
          cases he : elabExpr env e with
          | none => simp [elabOp, hx, he] at h
          | some e' =>
              simp [elabOp, hx, he] at h
              subst h
              exact elabExpr_noTmp hres he
  | plainWrite loc e =>
      cases he : elabExpr env e with
      | none => simp [elabOp, he] at h
      | some e' =>
          simp [elabOp, he] at h
          subst h
          exact elabExpr_noTmp hres he
  | plainRead loc x =>
      cases hx : env x with
      | none => simp [elabOp, hx] at h
      | some r =>
          simp [elabOp, hx] at h
          subst h
          trivial
  | acquireRead loc x =>
      cases hx : env x with
      | none => simp [elabOp, hx] at h
      | some r =>
          simp [elabOp, hx] at h
          subst h
          trivial
  | releaseWrite loc e =>
      cases he : elabExpr env e with
      | none => simp [elabOp, he] at h
      | some e' =>
          simp [elabOp, he] at h
          subst h
          exact elabExpr_noTmp hres he
  | seq s1 s2 ih1 ih2 =>
      cases h1 : elabOp env s1 with
      | none => simp [elabOp, h1] at h
      | some s1' =>
          cases h2 : elabOp env s2 with
          | none => simp [elabOp, h1, h2] at h
          | some s2' =>
              simp [elabOp, h1, h2] at h
              subst h
              exact ⟨ih1 h1, ih2 h2⟩
  | ifElse e s1 s2 ih1 ih2 =>
      cases he : elabExpr env e with
      | none => simp [elabOp, he] at h
      | some e' =>
          cases h1 : elabOp env s1 with
          | none => simp [elabOp, he, h1] at h
          | some s1' =>
              cases h2 : elabOp env s2 with
              | none =>
                  simp [elabOp, he, h1, h2] at h
              | some s2' =>
                  simp [elabOp, he, h1, h2] at h
                  subst h
                  exact ⟨elabExpr_noTmp hres he,
                    ih1 h1, ih2 h2⟩
  | repeatN n s ih =>
      cases hs : elabOp env s with
      | none => simp [elabOp, hs] at h
      | some s'' =>
          simp [elabOp, hs] at h
          subst h
          exact ih (s' := s'') hs

/-- The derived discipline, concurrent layer:
    every program the front end elaborates
    under a reserving environment satisfies
    `ConcNoTmp tmp` — the assumption lowering
    was stated under is now a theorem about
    elaborated programs. -/
theorem elabConc_noTmp {tmp : Nat} {env : SemaEnv}
    (hres : SemaEnvReserves tmp env) {s : RawConc}
    {s' : ConcStmt}
    (h : elabConc env s = some s') :
    ConcNoTmp tmp s' := by
  induction s generalizing s' with
  | base s =>
      cases hs : elabOp env s with
      | none => simp [elabConc, hs] at h
      | some s'' =>
          simp [elabConc, hs] at h
          subst h
          exact elabOp_noTmp hres hs
  | fenceAcquire =>
      simp [elabConc] at h
      subst h
      trivial
  | fenceRelease =>
      simp [elabConc] at h
      subst h
      trivial
  | fenceAcqRel =>
      simp [elabConc] at h
      subst h
      trivial
  | seq s1 s2 ih1 ih2 =>
      cases h1 : elabConc env s1 with
      | none => simp [elabConc, h1] at h
      | some s1' =>
          cases h2 : elabConc env s2 with
          | none => simp [elabConc, h1, h2] at h
          | some s2' =>
              simp [elabConc, h1, h2] at h
              subst h
              exact ⟨ih1 h1, ih2 h2⟩
  | ifElse e s1 s2 ih1 ih2 =>
      cases he : elabExpr env e with
      | none => simp [elabConc, he] at h
      | some e' =>
          cases h1 : elabConc env s1 with
          | none => simp [elabConc, he, h1] at h
          | some s1' =>
              cases h2 : elabConc env s2 with
              | none =>
                  simp [elabConc, he, h1, h2] at h
              | some s2' =>
                  simp [elabConc, he, h1, h2] at h
                  subst h
                  exact ⟨elabExpr_noTmp hres he,
                    ih1 h1, ih2 h2⟩
  | repeatN n s ih =>
      cases hs : elabConc env s with
      | none => simp [elabConc, hs] at h
      | some s'' =>
          simp [elabConc, hs] at h
          subst h
          exact ih (s' := s'') hs
  | spawnJoin child s ih =>
      cases hs : elabConc env s with
      | none => simp [elabConc, hs] at h
      | some s'' =>
          simp [elabConc, hs] at h
          subst h
          exact ih (s' := s'') hs

/-- The concrete allocator's slot for a name:
    the name's own index, shifted past the
    scratch register. -/
def slotOf (tmp x : Nat) : Nat :=
  if x < tmp then x else x + 1

/-- No allocated slot is the scratch. -/
theorem slotOf_ne_tmp (tmp x : Nat) :
    slotOf tmp x ≠ tmp := by
  unfold slotOf
  by_cases h : x < tmp <;> simp [h] <;> omega

/-- Distinct names get distinct slots: the
    allocator introduces no aliasing. -/
theorem slotOf_inj {tmp x y : Nat}
    (h : slotOf tmp x = slotOf tmp y) : x = y := by
  unfold slotOf at h
  by_cases hx : x < tmp <;> by_cases hy : y < tmp <;>
    simp [hx, hy] at h <;> omega

/-- The concrete environment of a declaration
    list: declared names resolve to their
    allocated slots, everything else is
    undeclared. -/
def semaEnvOfNames (tmp : Nat)
    (declared : List Nat) : SemaEnv :=
  fun x => if x ∈ declared then
    some (slotOf tmp x) else none

/-- The concrete allocator reserves the
    scratch, by construction. -/
theorem semaEnvOfNames_reserves (tmp : Nat)
    (declared : List Nat) :
    SemaEnvReserves tmp (semaEnvOfNames tmp declared) := by
  intro x r h
  unfold semaEnvOfNames at h
  split at h
  · injection h with h'
    rw [← h']
    exact slotOf_ne_tmp tmp x
  · cases h

/-- The concrete allocator is injective:
    distinct declared names never alias. -/
theorem semaEnvOfNames_inj (tmp : Nat)
    (declared : List Nat) :
    SemaEnvInj (semaEnvOfNames tmp declared) := by
  intro x y r hx hy
  unfold semaEnvOfNames at hx hy
  split at hx
  · split at hy
    · injection hx with hx'
      injection hy with hy'
      exact slotOf_inj (hx'.trans hy'.symm)
    · cases hy
  · cases hx

/-- The concrete allocator resolves exactly
    the declared names. -/
theorem semaEnvOfNames_resolves {tmp : Nat}
    {declared : List Nat} {x : Nat} :
    (∃ r, semaEnvOfNames tmp declared x = some r) ↔
      x ∈ declared := by
  constructor
  · rintro ⟨r, h⟩
    by_cases hm : x ∈ declared
    · exact hm
    · simp [semaEnvOfNames, hm] at h
  · intro hm
    exact ⟨slotOf tmp x, by
      simp [semaEnvOfNames, hm]⟩

/-- Under an injective environment, two
    different declared names elaborate to
    different registers: sema preserves the
    distinctness the source wrote. -/
theorem elabExpr_var_distinct {env : SemaEnv}
    (hinj : SemaEnvInj env) {x y : Nat} (hxy : x ≠ y)
    {ex ey : OpExpr}
    (hx : elabExpr env (.var x) = some ex)
    (hy : elabExpr env (.var y) = some ey) :
    ex ≠ ey := by
  cases hxv : env x with
  | none => simp [elabExpr, hxv] at hx
  | some rx =>
      cases hyv : env y with
      | none => simp [elabExpr, hyv] at hy
      | some ry =>
          simp [elabExpr, hxv] at hx
          simp [elabExpr, hyv] at hy
          subst hx
          subst hy
          intro h
          injection h with h'
          exact hxy (hinj x y rx hxv (h' ▸ hyv))

/-- The composed front-end theorem: a raw
    program that elaborates under a reserving
    environment has surface runs exactly when
    its lowering has core runs, with the same
    trace and the same final memory.  The whole
    path raw → surface → core adds and removes
    no observable behaviour, and the
    reserved-register hypothesis is discharged
    by elaboration, not assumed of the raw
    program. -/
theorem frontend_trace_iff {tmp tid : Nat}
    {env : SemaEnv} (hres : SemaEnvReserves tmp env)
    {s : RawConc} {s' : ConcStmt}
    (helab : elabConc env s = some s')
    {regs : OpRegs} {mem mem' : OpMem}
    {trace : List ConcAccess} :
    (∃ regs', ConcRun tid s' regs mem trace
      regs' mem') ↔
    (∃ regsC' traceC,
      CoreRun tid (lowerConc tmp s') regs mem
        traceC regsC' mem' ∧
      traceC.map coreToConc = trace) :=
  lowerConc_trace_iff (elabConc_noTmp hres helab)

/-- The same composition from the checker's
    side: a raw program the sema checker
    accepts, under the concrete allocator,
    elaborates to a surface program whose runs
    are exactly its lowering's core runs. -/
theorem frontend_checked_trace_iff
    {tmp tid : Nat} {declared : List Nat}
    {s : RawConc}
    (hwf : rawConcWF (semaEnvOfNames tmp declared) s
      = true)
    {regs : OpRegs} {mem mem' : OpMem}
    {trace : List ConcAccess} :
    ∃ s', elabConc (semaEnvOfNames tmp declared) s =
        some s' ∧
      ((∃ regs', ConcRun tid s' regs mem trace
          regs' mem') ↔
        (∃ regsC' traceC,
          CoreRun tid (lowerConc tmp s') regs mem
            traceC regsC' mem' ∧
          traceC.map coreToConc = trace)) := by
  obtain ⟨s', hs'⟩ :=
    (rawConcWF_iff_elab _ s).mp hwf
  exact ⟨s', hs', frontend_trace_iff
    (semaEnvOfNames_reserves tmp declared) hs'⟩

/-- A concrete raw program through the whole
    front end: name 0 declared, scratch 9; the
    raw program plain-writes 1, release-fences,
    then spawns a child that acquire-reads into
    name 0.  It elaborates, and its lowering
    has a core run whose mapped trace is
    exactly the surface trace. -/
theorem frontend_example :
    ∃ s' regsC' traceC mem',
      elabConc (semaEnvOfNames 9 [0])
          (.seq (.base (.plainWrite 0 (.lit 1)))
            (.seq .fenceRelease
              (.spawnJoin 1
                (.base (.acquireRead 0 0))))) =
        some s' ∧
      CoreRun 0 (lowerConc 9 s') (fun _ => 0)
        (fun _ => 0) traceC regsC' mem' ∧
      traceC.map coreToConc =
        [.surf (.plainWrite 0 0 1), .fenceRelease 0,
          .spawn 0 1, .surf (.acquireRead 1 0 1),
          .join 0 1] ∧
      mem' 0 = 1 := by
  have helab : elabConc (semaEnvOfNames 9 [0])
        (.seq (.base (.plainWrite 0 (.lit 1)))
          (.seq .fenceRelease
            (.spawnJoin 1
              (.base (.acquireRead 0 0))))) =
      some (.seq (.base (.plainWrite 0 (.lit 1)))
        (.seq .fenceRelease
          (.spawnJoin 1
            (.base (.acquireRead 0 0))))) := by
    simp [elabConc, elabOp, elabExpr,
      semaEnvOfNames, slotOf]
  obtain ⟨regsC', traceC, mem', hr, ht, hm⟩ :=
    lowerConc_example
  exact ⟨_, regsC', traceC, mem', helab, hr, ht,
    hm⟩

/- ── Optimization pipeline: folding, dead branches ──

   The front end above elaborates raw programs
   to the surface fragment and lowering takes
   the surface fragment to the core form; both
   were proved to add and remove no observable
   behaviour.  The honest-scope notes named the
   next gap: nothing modelled what an optimizer
   may do between those two steps.  This
   section models an optimization pipeline at
   the same fragment scale and proves it
   preserves observable behaviour exactly —
   same trace, same final registers, same final
   memory, in both directions — so the composed
   path raw → surface → optimized surface →
   core is again behaviour-exact.

   Primary sources for the shape.  Mark N.
   Wegman & F. Kenneth Zadeck, "Constant
   propagation with conditional branches", ACM
   Transactions on Programming Languages and
   Systems 13(2), 1991: values proved constant
   on all executions may be folded at compile
   time, and a branch whose condition is a
   known constant has only one executable edge,
   so the other branch is dead.  The passes
   below are that idea at fragment scale:
   constant folding of literal arithmetic and
   equality, the additive identity laws, and
   elimination of a branch whose folded
   condition is a literal — with the honest
   limit that no dataflow analysis propagates
   constants across statements, so only
   constants already present in one expression
   fold.  Ron Cytron, Jeanne Ferrante, Barry K.
   Rosen, Mark N. Wegman & F. Kenneth Zadeck,
   "Efficiently computing static single
   assignment form and the control dependence
   graph", ACM Transactions on Programming
   Languages and Systems 13(4), 1991: SSA form
   is the representation that makes such
   optimizations sparse and efficient in a real
   compiler.  No SSA form is modelled here —
   the fragment's registers are already the
   named slots sema assigned — so nothing here
   shows the real pipeline's analyses; what is
   proved is the correctness relation any such
   pass must meet.  Xavier Leroy, "Formal
   verification of a realistic compiler",
   Communications of the ACM 52(7), 2009: a
   verified compiler's passes are each proved
   semantics-preserving and the proofs compose.
   The pipeline below is that composition at
   fragment scale: two passes, each proved to
   preserve runs exactly, composed with each
   other and with the front end and lowering.
   The rules and proofs are written in this
   file's own style; no code is taken from
   those works.

   Model.  `optFoldExpr` folds an expression
   bottom-up: literal addition and equality
   compute at compile time, `e + 0` and `0 + e`
   simplify to `e`.  `optOp`/`optConc` run the
   statement passes over the single-thread and
   concurrent layers: expressions fold, an
   if/else whose folded condition is a literal
   keeps only the branch that literal selects
   (the dead branch, with any accesses and
   fences in it, is removed — it could never
   execute), a bounded repeat of count zero
   becomes skip, and sequencing with skip
   drops the skip.  Fences, spawn/join and
   every access statement keep their shape and
   mode: the optimizer never removes, reorders
   or re-modes a memory access that can
   execute, which the trace equality below
   states exactly.  `optPipeline` is two passes
   of `optConc`, the pipeline shape: passes
   compose, and each pass's preservation proof
   is reused, not redone.

   What is proved: folding preserves the value
   of every expression in every register file
   and never introduces a read of the reserved
   scratch register; the statement passes
   preserve runs exactly at both layers (a run
   of the optimized program is a run of the
   original with the same trace and final
   state, and conversely, so optimization adds
   and removes no observable behaviour);
   optimization preserves the
   never-reads-the-scratch discipline, so an
   optimized elaborated program still meets
   lowering's hypothesis by derivation; the
   two-pass pipeline preserves runs exactly;
   and the composed theorem: for a raw program
   that elaborates under a reserving
   environment, surface runs and lowered
   optimized core runs have exactly the same
   traces and final memory.

   Honest scope.  This is a modelled pipeline
   for the modelled fragment, not the real
   optimizer: there is no SSA construction or
   dataflow analysis (the Cytron et al.
   representation and the full Wegman–Zadeck
   sparse conditional constant propagation,
   which propagates constants across statements
   and through joins, are not modelled), no
   copy propagation, dead-assignment
   elimination (final registers are observable
   in this model, so a dead assignment is not
   removable here), inlining, loop-invariant
   code motion, strength reduction or
   instruction scheduling, no reordering of
   accesses across fences or of any accesses
   at all, and no register allocation beyond
   the fragment's slot assignment.  Assembling
   and linking, interleaving/scheduling, locks
   and unbounded loops remain unmodelled.  No
   whole-language or Rust-level claim is made;
   the limitations section stays. -/

/-- Smart addition for the optimizer: fold two
    literals, apply the additive identity laws.
    Dropping the other operand at `+ 0` is sound
    here because fragment expressions are pure
    and total; the value lemma below is the
    proof obligation a real pass must meet. -/
def optFoldAdd : OpExpr → OpExpr → OpExpr
  | .lit m, .lit n => .lit (m + n)
  | .lit 0, b => b
  | a, .lit 0 => a
  | a, b => .add a b

/-- Smart equality for the optimizer: fold two
    literals to the literal the equality test
    would produce. -/
def optFoldEq : OpExpr → OpExpr → OpExpr
  | .lit m, .lit n =>
      .lit (if m = n then 1 else 0)
  | a, b => .eq a b

/-- Bottom-up constant folding over fragment
    expressions. -/
def optFoldExpr : OpExpr → OpExpr
  | .lit n => .lit n
  | .reg r => .reg r
  | .add a b =>
      optFoldAdd (optFoldExpr a) (optFoldExpr b)
  | .eq a b =>
      optFoldEq (optFoldExpr a) (optFoldExpr b)

theorem opEval_optFoldAdd (regs : OpRegs)
    (a b : OpExpr) :
    opEval regs (optFoldAdd a b) =
      opEval regs a + opEval regs b := by
  unfold optFoldAdd
  split <;> simp_all [opEval]

theorem opEval_optFoldEq (regs : OpRegs)
    (a b : OpExpr) :
    opEval regs (optFoldEq a b) =
      opEval regs (.eq a b) := by
  unfold optFoldEq
  split <;> rfl

/-- Folding preserves the value of every
    expression in every register file. -/
theorem opEval_optFoldExpr (regs : OpRegs)
    (e : OpExpr) :
    opEval regs (optFoldExpr e) =
      opEval regs e := by
  induction e with
  | lit n => rfl
  | reg r => rfl
  | add a b iha ihb =>
      simp only [optFoldExpr, opEval_optFoldAdd,
        iha, ihb, opEval]
  | eq a b iha ihb =>
      simp only [optFoldExpr, opEval_optFoldEq,
        opEval, iha, ihb]

/-- Folding never introduces a read of the
    reserved scratch register. -/
theorem optFoldExpr_noTmp {tmp : Nat}
    {e : OpExpr} (h : ExprNoTmp tmp e) :
    ExprNoTmp tmp (optFoldExpr e) := by
  induction e with
  | lit n => trivial
  | reg r => exact h
  | add a b iha ihb =>
      have ha := iha h.1
      have hb := ihb h.2
      unfold optFoldExpr optFoldAdd
      split
      · trivial
      · exact hb
      · exact ha
      · exact ⟨ha, hb⟩
  | eq a b iha ihb =>
      have ha := iha h.1
      have hb := ihb h.2
      unfold optFoldExpr optFoldEq
      split
      · trivial
      · exact ⟨ha, hb⟩

/-- Sequencing with skip, optimized: a skip on
    either side drops out. -/
def optSeqSkip : OpStmt → OpStmt → OpStmt
  | .skip, t => t
  | t, .skip => t
  | t1, t2 => .seq t1 t2

/-- Branch selection after folding: a literal
    condition keeps only the branch it selects;
    any other condition keeps the if/else with
    the folded condition. -/
def optIf : OpExpr → OpStmt → OpStmt → OpStmt
  | .lit 0, _, s2 => s2
  | .lit (_ + 1), s1, _ => s1
  | e, s1, s2 => .ifElse e s1 s2

/-- The single-thread optimization pass. -/
def optOp : OpStmt → OpStmt
  | .skip => .skip
  | .assign r e => .assign r (optFoldExpr e)
  | .plainWrite loc e =>
      .plainWrite loc (optFoldExpr e)
  | .plainRead loc r => .plainRead loc r
  | .acquireRead loc r => .acquireRead loc r
  | .releaseWrite loc e =>
      .releaseWrite loc (optFoldExpr e)
  | .seq s1 s2 =>
      optSeqSkip (optOp s1) (optOp s2)
  | .ifElse e s1 s2 =>
      optIf (optFoldExpr e) (optOp s1) (optOp s2)
  | .repeatN 0 _ => .skip
  | .repeatN (n + 1) s =>
      .repeatN (n + 1) (optOp s)

/-- A skip sequenced before a statement adds
    nothing to its runs. -/
theorem opRun_skip_seq_iff {tid : Nat}
    {b : OpStmt} {regs regs' : OpRegs}
    {mem mem' : OpMem} {trace : List SurfAccess} :
    OpRun tid (.seq .skip b) regs mem trace
        regs' mem' ↔
      OpRun tid b regs mem trace regs' mem' := by
  constructor
  · intro h
    cases h with
    | seq h1 h2 =>
        cases h1
        simpa using h2
  · intro h
    have := OpRun.seq (tid := tid)
      (s1 := .skip) (s2 := b) (regs := regs)
      (regs1 := regs) (regs2 := regs')
      (mem := mem) (mem1 := mem) (mem2 := mem')
      (t1 := []) (t2 := trace) OpRun.skip h
    simpa using this

/-- A skip sequenced after a statement adds
    nothing to its runs. -/
theorem opRun_seq_skip_iff {tid : Nat}
    {a : OpStmt} {regs regs' : OpRegs}
    {mem mem' : OpMem} {trace : List SurfAccess} :
    OpRun tid (.seq a .skip) regs mem trace
        regs' mem' ↔
      OpRun tid a regs mem trace regs' mem' := by
  constructor
  · intro h
    cases h with
    | seq h1 h2 =>
        cases h2
        simpa using h1
  · intro h
    have := OpRun.seq (tid := tid)
      (s1 := a) (s2 := .skip) (regs := regs)
      (regs1 := regs') (regs2 := regs')
      (mem := mem) (mem1 := mem') (mem2 := mem')
      (t1 := trace) (t2 := []) h OpRun.skip
    simpa using this

/-- Dropping a skip from a sequence preserves
    runs exactly. -/
theorem opRun_optSeqSkip_iff {tid : Nat}
    {a b : OpStmt} {regs regs' : OpRegs}
    {mem mem' : OpMem} {trace : List SurfAccess} :
    OpRun tid (optSeqSkip a b) regs mem trace
        regs' mem' ↔
      OpRun tid (.seq a b) regs mem trace
        regs' mem' := by
  unfold optSeqSkip
  split
  · exact opRun_skip_seq_iff.symm
  · exact opRun_seq_skip_iff.symm
  · exact Iff.rfl

/-- Selecting the branch a literal condition
    picks preserves runs exactly: the removed
    branch could never execute. -/
theorem opRun_optIf_iff {tid : Nat}
    {e : OpExpr} {a b : OpStmt}
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List SurfAccess} :
    OpRun tid (optIf e a b) regs mem trace
        regs' mem' ↔
      OpRun tid (.ifElse e a b) regs mem trace
        regs' mem' := by
  cases e with
  | lit n =>
      cases n with
      | zero =>
          constructor
          · intro h
            exact OpRun.ifElseBranch rfl h
          · intro h
            cases h with
            | ifThen hne _ => exact absurd rfl hne
            | ifElseBranch _ h2 => exact h2
      | succ n =>
          constructor
          · intro h
            exact OpRun.ifThen (by simp [opEval]) h
          · intro h
            cases h with
            | ifThen _ h1 => exact h1
            | ifElseBranch he _ =>
                simp [opEval] at he
  | reg r => simp only [optIf]
  | add x y => simp only [optIf]
  | eq x y => simp only [optIf]

/-- Bounded repeat of an optimized body
    preserves runs exactly, for every count. -/
theorem opRun_repeatN_optOp_iff {tid : Nat}
    {s : OpStmt}
    (ih : ∀ {regs regs' : OpRegs}
      {mem mem' : OpMem} {trace : List SurfAccess},
      OpRun tid (optOp s) regs mem trace
          regs' mem' ↔
        OpRun tid s regs mem trace regs' mem')
    (n : Nat) {regs regs' : OpRegs}
    {mem mem' : OpMem} {trace : List SurfAccess} :
    OpRun tid (.repeatN n (optOp s)) regs mem
        trace regs' mem' ↔
      OpRun tid (.repeatN n s) regs mem trace
        regs' mem' := by
  induction n generalizing regs mem trace
      regs' mem' with
  | zero =>
      constructor <;> intro h <;> cases h <;>
        exact OpRun.repeatZero
  | succ n ihn =>
      constructor
      · intro h
        cases h with
        | repeatSucc h1 h2 =>
            exact OpRun.repeatSucc (ih.mp h1)
              (ihn.mp h2)
      · intro h
        cases h with
        | repeatSucc h1 h2 =>
            exact OpRun.repeatSucc (ih.mpr h1)
              (ihn.mpr h2)

/-- The single-thread pass preserves runs
    exactly: same trace, same final registers,
    same final memory, both directions. -/
theorem opRun_optOp_iff {tid : Nat}
    {s : OpStmt} {regs regs' : OpRegs}
    {mem mem' : OpMem} {trace : List SurfAccess} :
    OpRun tid (optOp s) regs mem trace
        regs' mem' ↔
      OpRun tid s regs mem trace regs' mem' := by
  induction s generalizing regs mem trace
      regs' mem' with
  | skip => simp only [optOp]
  | assign r e =>
      constructor <;> intro h <;> cases h
      · rw [opEval_optFoldExpr]
        exact OpRun.assign
      · rw [← opEval_optFoldExpr]
        exact OpRun.assign
  | plainWrite loc e =>
      constructor <;> intro h <;> cases h
      · rw [opEval_optFoldExpr]
        exact OpRun.plainWrite
      · rw [← opEval_optFoldExpr]
        exact OpRun.plainWrite
  | plainRead loc r => simp only [optOp]
  | acquireRead loc r => simp only [optOp]
  | releaseWrite loc e =>
      constructor <;> intro h <;> cases h
      · rw [opEval_optFoldExpr]
        exact OpRun.releaseWrite
      · rw [← opEval_optFoldExpr]
        exact OpRun.releaseWrite
  | seq s1 s2 ih1 ih2 =>
      show OpRun tid
          (optSeqSkip (optOp s1) (optOp s2))
          regs mem trace regs' mem' ↔ _
      rw [opRun_optSeqSkip_iff]
      constructor
      · intro h
        cases h with
        | seq h1 h2 =>
            exact OpRun.seq (ih1.mp h1) (ih2.mp h2)
      · intro h
        cases h with
        | seq h1 h2 =>
            exact OpRun.seq (ih1.mpr h1) (ih2.mpr h2)
  | ifElse e s1 s2 ih1 ih2 =>
      show OpRun tid
          (optIf (optFoldExpr e) (optOp s1)
            (optOp s2)) regs mem trace regs' mem' ↔ _
      rw [opRun_optIf_iff]
      constructor
      · intro h
        cases h with
        | ifThen hne h1 =>
            refine OpRun.ifThen ?_ (ih1.mp h1)
            rwa [opEval_optFoldExpr] at hne
        | ifElseBranch he h2 =>
            refine OpRun.ifElseBranch ?_ (ih2.mp h2)
            rwa [opEval_optFoldExpr] at he
      · intro h
        cases h with
        | ifThen hne h1 =>
            refine OpRun.ifThen ?_ (ih1.mpr h1)
            rwa [opEval_optFoldExpr]
        | ifElseBranch he h2 =>
            refine OpRun.ifElseBranch ?_ (ih2.mpr h2)
            rwa [opEval_optFoldExpr]
  | repeatN n s ih =>
      cases n with
      | zero =>
          constructor <;> intro h <;> cases h
          · exact OpRun.repeatZero
          · exact OpRun.skip
      | succ n =>
          show OpRun tid
              (.repeatN (n + 1) (optOp s))
              regs mem trace regs' mem' ↔ _
          exact opRun_repeatN_optOp_iff
            (fun {regs regs' mem mem' trace} =>
              ih (regs := regs) (regs' := regs')
                (mem := mem) (mem' := mem')
                (trace := trace))
            (n + 1)

/-- The pass preserves the
    never-reads-the-scratch discipline,
    single-thread layer. -/
theorem optOp_noTmp {tmp : Nat} {s : OpStmt}
    (h : OpNoTmp tmp s) :
    OpNoTmp tmp (optOp s) := by
  induction s with
  | skip => trivial
  | assign r e => exact optFoldExpr_noTmp h
  | plainWrite loc e => exact optFoldExpr_noTmp h
  | plainRead loc r => trivial
  | acquireRead loc r => trivial
  | releaseWrite loc e =>
      exact optFoldExpr_noTmp h
  | seq s1 s2 ih1 ih2 =>
      have h1 := ih1 h.1
      have h2 := ih2 h.2
      show OpNoTmp tmp
        (optSeqSkip (optOp s1) (optOp s2))
      unfold optSeqSkip
      split
      · exact h2
      · exact h1
      · exact ⟨h1, h2⟩
  | ifElse e s1 s2 ih1 ih2 =>
      have he := optFoldExpr_noTmp h.1
      have h1 := ih1 h.2.1
      have h2 := ih2 h.2.2
      show OpNoTmp tmp
        (optIf (optFoldExpr e) (optOp s1) (optOp s2))
      unfold optIf
      split
      · exact h2
      · exact h1
      · exact ⟨he, h1, h2⟩
  | repeatN n s ih =>
      cases n with
      | zero => trivial
      | succ n => exact ih h

/-- Sequencing with skip at the concurrent
    layer: there is no skip statement, so the
    only droppable sequence member is a base
    skip. -/
def optConcSeqSkip : ConcStmt → ConcStmt →
    ConcStmt
  | .base .skip, t => t
  | t, .base .skip => t
  | t1, t2 => .seq t1 t2

/-- Branch selection at the concurrent layer. -/
def optConcIf : OpExpr → ConcStmt → ConcStmt →
    ConcStmt
  | .lit 0, _, s2 => s2
  | .lit (_ + 1), s1, _ => s1
  | e, s1, s2 => .ifElse e s1 s2

/-- The concurrent optimization pass: fences
    and spawn/join keep their shape and mode. -/
def optConc : ConcStmt → ConcStmt
  | .base s => .base (optOp s)
  | .fenceAcquire => .fenceAcquire
  | .fenceRelease => .fenceRelease
  | .fenceAcqRel => .fenceAcqRel
  | .seq s1 s2 =>
      optConcSeqSkip (optConc s1) (optConc s2)
  | .ifElse e s1 s2 =>
      optConcIf (optFoldExpr e) (optConc s1)
        (optConc s2)
  | .repeatN 0 _ => .base .skip
  | .repeatN (n + 1) s =>
      .repeatN (n + 1) (optConc s)
  | .spawnJoin child s =>
      .spawnJoin child (optConc s)

/-- A base skip run is exactly the empty run. -/
theorem concRun_base_skip_iff {tid : Nat}
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List ConcAccess} :
    ConcRun tid (.base .skip) regs mem trace
        regs' mem' ↔
      trace = [] ∧ regs' = regs ∧ mem' = mem := by
  constructor
  · intro h
    cases h with
    | base hbase =>
        cases hbase
        exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact ConcRun.base OpRun.skip

/-- A base skip sequenced before a concurrent
    statement adds nothing to its runs. -/
theorem concRun_baseSkip_seq_iff {tid : Nat}
    {b : ConcStmt} {regs regs' : OpRegs}
    {mem mem' : OpMem} {trace : List ConcAccess} :
    ConcRun tid (.seq (.base .skip) b) regs mem
        trace regs' mem' ↔
      ConcRun tid b regs mem trace regs' mem' := by
  constructor
  · intro h
    cases h with
    | seq h1 h2 =>
        obtain ⟨ht, hr, hm⟩ :=
          concRun_base_skip_iff.mp h1
        subst ht; subst hr; subst hm
        simpa using h2
  · intro h
    have hskip : ConcRun tid (.base .skip)
        regs mem [] regs mem :=
      ConcRun.base OpRun.skip
    have := ConcRun.seq hskip h
    simpa using this

/-- A base skip sequenced after a concurrent
    statement adds nothing to its runs. -/
theorem concRun_seq_baseSkip_iff {tid : Nat}
    {a : ConcStmt} {regs regs' : OpRegs}
    {mem mem' : OpMem} {trace : List ConcAccess} :
    ConcRun tid (.seq a (.base .skip)) regs mem
        trace regs' mem' ↔
      ConcRun tid a regs mem trace regs' mem' := by
  constructor
  · intro h
    cases h with
    | seq h1 h2 =>
        obtain ⟨ht, hr, hm⟩ :=
          concRun_base_skip_iff.mp h2
        subst ht; subst hr; subst hm
        simpa using h1
  · intro h
    have hskip : ConcRun tid (.base .skip)
        regs' mem' [] regs' mem' :=
      ConcRun.base OpRun.skip
    have := ConcRun.seq h hskip
    simpa using this

/-- Dropping a base skip from a concurrent
    sequence preserves runs exactly. -/
theorem concRun_optConcSeqSkip_iff {tid : Nat}
    {a b : ConcStmt} {regs regs' : OpRegs}
    {mem mem' : OpMem} {trace : List ConcAccess} :
    ConcRun tid (optConcSeqSkip a b) regs mem
        trace regs' mem' ↔
      ConcRun tid (.seq a b) regs mem trace
        regs' mem' := by
  unfold optConcSeqSkip
  split
  · exact concRun_baseSkip_seq_iff.symm
  · exact concRun_seq_baseSkip_iff.symm
  · exact Iff.rfl

/-- Selecting the branch a literal condition
    picks preserves concurrent runs exactly. -/
theorem concRun_optConcIf_iff {tid : Nat}
    {e : OpExpr} {a b : ConcStmt}
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List ConcAccess} :
    ConcRun tid (optConcIf e a b) regs mem trace
        regs' mem' ↔
      ConcRun tid (.ifElse e a b) regs mem trace
        regs' mem' := by
  cases e with
  | lit n =>
      cases n with
      | zero =>
          constructor
          · intro h
            exact ConcRun.ifElseBranch rfl h
          · intro h
            cases h with
            | ifThen hne _ => exact absurd rfl hne
            | ifElseBranch _ h2 => exact h2
      | succ n =>
          constructor
          · intro h
            exact ConcRun.ifThen (by simp [opEval]) h
          · intro h
            cases h with
            | ifThen _ h1 => exact h1
            | ifElseBranch he _ =>
                simp [opEval] at he
  | reg r => simp only [optConcIf]
  | add x y => simp only [optConcIf]
  | eq x y => simp only [optConcIf]

/-- Bounded repeat of an optimized concurrent
    body preserves runs exactly. -/
theorem concRun_repeatN_optConc_iff {tid : Nat}
    {s : ConcStmt}
    (ih : ∀ {regs regs' : OpRegs}
      {mem mem' : OpMem} {trace : List ConcAccess},
      ConcRun tid (optConc s) regs mem trace
          regs' mem' ↔
        ConcRun tid s regs mem trace regs' mem')
    (n : Nat) {regs regs' : OpRegs}
    {mem mem' : OpMem} {trace : List ConcAccess} :
    ConcRun tid (.repeatN n (optConc s)) regs mem
        trace regs' mem' ↔
      ConcRun tid (.repeatN n s) regs mem trace
        regs' mem' := by
  induction n generalizing regs mem trace
      regs' mem' with
  | zero =>
      constructor <;> intro h <;> cases h <;>
        exact ConcRun.repeatZero
  | succ n ihn =>
      constructor
      · intro h
        cases h with
        | repeatSucc h1 h2 =>
            exact ConcRun.repeatSucc (ih.mp h1)
              (ihn.mp h2)
      · intro h
        cases h with
        | repeatSucc h1 h2 =>
            exact ConcRun.repeatSucc (ih.mpr h1)
              (ihn.mpr h2)

/-- The concurrent pass preserves runs exactly:
    same trace (accesses, fences, spawn/join
    markers, in order), same final registers,
    same final memory, both directions.  The
    optimizer removes no executable access and
    reorders none. -/
theorem concRun_optConc_iff {tid : Nat}
    {s : ConcStmt} {regs regs' : OpRegs}
    {mem mem' : OpMem} {trace : List ConcAccess} :
    ConcRun tid (optConc s) regs mem trace
        regs' mem' ↔
      ConcRun tid s regs mem trace regs' mem' := by
  induction s generalizing tid regs mem trace
      regs' mem' with
  | base s =>
      constructor
      · intro h
        cases h with
        | base hbase =>
            exact ConcRun.base
              (opRun_optOp_iff.mp hbase)
      · intro h
        cases h with
        | base hbase =>
            exact ConcRun.base
              (opRun_optOp_iff.mpr hbase)
  | fenceAcquire => simp only [optConc]
  | fenceRelease => simp only [optConc]
  | fenceAcqRel => simp only [optConc]
  | seq s1 s2 ih1 ih2 =>
      show ConcRun tid
          (optConcSeqSkip (optConc s1) (optConc s2))
          regs mem trace regs' mem' ↔ _
      rw [concRun_optConcSeqSkip_iff]
      constructor
      · intro h
        cases h with
        | seq h1 h2 =>
            exact ConcRun.seq (ih1.mp h1) (ih2.mp h2)
      · intro h
        cases h with
        | seq h1 h2 =>
            exact ConcRun.seq (ih1.mpr h1)
              (ih2.mpr h2)
  | ifElse e s1 s2 ih1 ih2 =>
      show ConcRun tid
          (optConcIf (optFoldExpr e) (optConc s1)
            (optConc s2)) regs mem trace regs' mem'
          ↔ _
      rw [concRun_optConcIf_iff]
      constructor
      · intro h
        cases h with
        | ifThen hne h1 =>
            refine ConcRun.ifThen ?_ (ih1.mp h1)
            rwa [opEval_optFoldExpr] at hne
        | ifElseBranch he h2 =>
            refine ConcRun.ifElseBranch ?_
              (ih2.mp h2)
            rwa [opEval_optFoldExpr] at he
      · intro h
        cases h with
        | ifThen hne h1 =>
            refine ConcRun.ifThen ?_ (ih1.mpr h1)
            rwa [opEval_optFoldExpr]
        | ifElseBranch he h2 =>
            refine ConcRun.ifElseBranch ?_
              (ih2.mpr h2)
            rwa [opEval_optFoldExpr]
  | repeatN n s ih =>
      cases n with
      | zero =>
          constructor
          · intro h
            obtain ⟨ht, hr, hm⟩ :=
              concRun_base_skip_iff.mp h
            subst ht; subst hr; subst hm
            exact ConcRun.repeatZero
          · intro h
            cases h
            exact ConcRun.base OpRun.skip
      | succ n =>
          show ConcRun tid
              (.repeatN (n + 1) (optConc s))
              regs mem trace regs' mem' ↔ _
          exact concRun_repeatN_optConc_iff
            (fun {regs regs' mem mem' trace} =>
              ih (tid := tid) (regs := regs)
                (regs' := regs') (mem := mem)
                (mem' := mem') (trace := trace))
            (n + 1)
  | spawnJoin child s ih =>
      constructor
      · intro h
        cases h with
        | spawnJoin hchild =>
            exact ConcRun.spawnJoin (ih.mp hchild)
      · intro h
        cases h with
        | spawnJoin hchild =>
            exact ConcRun.spawnJoin (ih.mpr hchild)

/-- The concurrent pass preserves the
    never-reads-the-scratch discipline, so an
    optimized program still meets lowering's
    hypothesis. -/
theorem optConc_noTmp {tmp : Nat} {s : ConcStmt}
    (h : ConcNoTmp tmp s) :
    ConcNoTmp tmp (optConc s) := by
  induction s with
  | base s => exact optOp_noTmp h
  | fenceAcquire => trivial
  | fenceRelease => trivial
  | fenceAcqRel => trivial
  | seq s1 s2 ih1 ih2 =>
      have h1 := ih1 h.1
      have h2 := ih2 h.2
      show ConcNoTmp tmp
        (optConcSeqSkip (optConc s1) (optConc s2))
      unfold optConcSeqSkip
      split
      · exact h2
      · exact h1
      · exact ⟨h1, h2⟩
  | ifElse e s1 s2 ih1 ih2 =>
      have he := optFoldExpr_noTmp h.1
      have h1 := ih1 h.2.1
      have h2 := ih2 h.2.2
      show ConcNoTmp tmp
        (optConcIf (optFoldExpr e) (optConc s1)
          (optConc s2))
      unfold optConcIf
      split
      · exact h2
      · exact h1
      · exact ⟨he, h1, h2⟩
  | repeatN n s ih =>
      cases n with
      | zero => trivial
      | succ n => exact ih h
  | spawnJoin child s ih => exact ih h

/-- The optimization pipeline: two passes of
    the concurrent optimizer.  Passes compose;
    each pass's preservation proof is reused. -/
def optPipeline (s : ConcStmt) : ConcStmt :=
  optConc (optConc s)

/-- The pipeline preserves runs exactly. -/
theorem concRun_optPipeline_iff {tid : Nat}
    {s : ConcStmt} {regs regs' : OpRegs}
    {mem mem' : OpMem} {trace : List ConcAccess} :
    ConcRun tid (optPipeline s) regs mem trace
        regs' mem' ↔
      ConcRun tid s regs mem trace regs' mem' :=
  concRun_optConc_iff.trans concRun_optConc_iff

/-- The pipeline preserves the
    never-reads-the-scratch discipline. -/
theorem optPipeline_noTmp {tmp : Nat}
    {s : ConcStmt} (h : ConcNoTmp tmp s) :
    ConcNoTmp tmp (optPipeline s) :=
  optConc_noTmp (optConc_noTmp h)

/-- A concrete program through the pipeline:
    the condition `1 + 2` folds to a literal, so
    the dead plain write of 7 is removed, the
    release fence and the spawn/join keep their
    shape, and the child's acquire read remains.
    The optimized program is exactly the
    expected one, and its run trace is the
    original program's trace. -/
theorem optPipeline_example :
    optPipeline
        (.seq
          (.ifElse (.add (.lit 1) (.lit 2))
            (.base (.plainWrite 0 (.lit 1)))
            (.base (.plainWrite 0 (.lit 7))))
          (.seq .fenceRelease
            (.spawnJoin 1
              (.base (.acquireRead 0 0))))) =
      .seq (.base (.plainWrite 0 (.lit 1)))
        (.seq .fenceRelease
          (.spawnJoin 1
            (.base (.acquireRead 0 0)))) ∧
    ∃ regs' mem',
      ConcRun 0
        (optPipeline
          (.seq
            (.ifElse (.add (.lit 1) (.lit 2))
              (.base (.plainWrite 0 (.lit 1)))
              (.base (.plainWrite 0 (.lit 7))))
            (.seq .fenceRelease
              (.spawnJoin 1
                (.base (.acquireRead 0 0))))))
        (fun _ => 0) (fun _ => 0)
        [.surf (.plainWrite 0 0 1),
          .fenceRelease 0, .spawn 0 1,
          .surf (.acquireRead 1 0 1), .join 0 1]
        regs' mem' ∧ mem' 0 = 1 := by
  refine ⟨rfl, ?_⟩
  have hrun : ConcRun 0
      (.seq (.base (.plainWrite 0 (.lit 1)))
        (.seq .fenceRelease
          (.spawnJoin 1
            (.base (.acquireRead 0 0)))))
      (fun _ => 0) (fun _ => 0)
      [.surf (.plainWrite 0 0 1),
        .fenceRelease 0, .spawn 0 1,
        .surf (.acquireRead 1 0 1), .join 0 1]
      (fun _ => 0)
      (opUpdate (fun _ => 0) 0 1) := by
    refine ConcRun.seq
      (regs1 := fun _ => 0)
      (mem1 := opUpdate (fun _ => 0) 0 1)
      (t1 := [.surf (.plainWrite 0 0 1)])
      (t2 := [.fenceRelease 0, .spawn 0 1,
        .surf (.acquireRead 1 0 1), .join 0 1])
      ?_ ?_
    · exact ConcRun.base OpRun.plainWrite
    · refine ConcRun.seq
        (regs1 := fun _ => 0)
        (mem1 := opUpdate (fun _ => 0) 0 1)
        (t1 := [.fenceRelease 0])
        (t2 := [.spawn 0 1,
          .surf (.acquireRead 1 0 1), .join 0 1])
        ?_ ?_
      · exact ConcRun.fenceRelease
      · refine ConcRun.spawnJoin
          (regsChild := opUpdate (fun _ => 0) 0 1)
          (t := [.surf (.acquireRead 1 0 1)]) ?_
        exact ConcRun.base
          (OpRun.acquireRead (v := 1))
  exact ⟨_, _, hrun, by simp [opUpdate]⟩

/-- The composed pipeline theorem: a raw
    program that elaborates under a reserving
    environment has surface runs exactly when
    the lowering of its optimized form has core
    runs, with the same trace and the same final
    memory.  The whole path raw → surface →
    optimized surface → core adds and removes no
    observable behaviour, and the
    reserved-register hypothesis is discharged
    by elaboration and preserved by the
    optimizer, not assumed of the raw program. -/
theorem frontend_opt_lower_trace_iff
    {tmp tid : Nat} {env : SemaEnv}
    (hres : SemaEnvReserves tmp env)
    {s : RawConc} {s' : ConcStmt}
    (helab : elabConc env s = some s')
    {regs : OpRegs} {mem mem' : OpMem}
    {trace : List ConcAccess} :
    (∃ regs', ConcRun tid s' regs mem trace
      regs' mem') ↔
    (∃ regsC' traceC,
      CoreRun tid (lowerConc tmp (optPipeline s'))
        regs mem traceC regsC' mem' ∧
      traceC.map coreToConc = trace) := by
  have hno := optPipeline_noTmp
    (elabConc_noTmp hres helab)
  constructor
  · rintro ⟨regs', hrun⟩
    exact (lowerConc_trace_iff hno).mp
      ⟨regs', concRun_optPipeline_iff.mpr hrun⟩
  · intro h
    obtain ⟨regs', hrun⟩ :=
      (lowerConc_trace_iff hno).mpr h
    exact ⟨regs', concRun_optPipeline_iff.mp hrun⟩

/- ── Assembling and linking core ──

   Primary sources read for this chunk:
   Stephen Kell, Dominic P. Mulligan & Peter Sewell,
   "The Missing Link: Explaining ELF Static Linking,
   Semantically", OOPSLA 2016: static linking is
   section placement plus symbol resolution plus
   relocation, and the metadata in relocatable
   objects is what controls it.  Jeehoon Kang,
   Yoonseung Kim, Chung-Kil Hur, Derek Dreyer &
   Viktor Vafeiadis, "Lightweight Verification of
   Separate Compilation", POPL 2016: separately
   compiled modules are correct when assembly-level
   linking refines source-level linking, so the
   link step is part of the correctness statement,
   not an unexamined afterthought.  The System V
   gABI ELF specification, symbol-table and
   relocation chapters: a symbol table locates and
   relocates symbolic definitions and references,
   local symbols are invisible outside their object,
   global symbols are visible to every object being
   combined, and a relocation connects a symbolic
   reference with a symbolic definition by an
   expression involving the symbol value and an
   addend, applied at a stated offset.  LLVM's MC
   object-writer documentation was read for the
   assembler side of the same boundary: layout and
   relaxation finish first, symbol indices are bound
   late, and fixups that cannot be resolved in the
   object are recorded as relocations.  The model
   and proofs below are written in this file's own
   style; no code is taken from those works.

   Model.  An object mirrors the shape of XPhage's
   own XCU relocatable format (docs/xcu-format.md)
   at word granularity: sections with a kind, an
   alignment and contents; symbols with a name
   (a natural, as elsewhere in this file), a
   binding (local, global or weak), an optional
   defining section and an offset in it; and
   relocations naming a section, an offset in it,
   a symbol index, a kind (absolute `S + A` or
   PC-relative `S + A - P`, the two XCU forms this
   fragment models) and a signed addend.  The
   assembler turns a list of symbolic items
   (literal words, labels, absolute and
   PC-relative references) into one text section,
   a symbol table holding every label as a
   definition and every otherwise-undefined
   referenced name as an undefined global, and one
   relocation per reference at the reference's
   offset, with a zero placeholder word.  The
   linker lays every section of every object out
   in order at aligned addresses, resolves each
   referenced symbol (locals only inside their own
   object; a unique strong global definition wins;
   duplicate strong definitions are an error, not
   a choice; otherwise the first weak definition;
   an undefined weak resolves to zero; an
   undefined global with no definition is an
   error), and patches each relocation slot with
   `S + A` or `S + A - P`.  Linking fails as a
   whole (`none`) when any relocation is out of
   bounds or names a symbol that does not resolve:
   a hard error, never a silent wrong address.

   What is proved: layout bases are aligned,
   sections are placed in order without overlap,
   and every placed section is the section it
   claims to be; resolution is sound (a resolved
   global address is a strong or weak definition
   address, or zero for an undefined weak),
   duplicate strong definitions and missing
   globals do not resolve, a unique strong
   definition resolves to itself, and locals never
   consult another object; patching preserves
   section lengths and every non-relocated word,
   and a relocation slot holds exactly `S + A`
   resp. `S + A - P`; the assembled-then-linked
   path places a label at base-plus-offset and a
   reference slot at the label's linked address
   plus its addend; appending an empty object
   changes neither resolution nor the linked
   image of the objects before it.  A concrete
   two-object example links a definition in one
   object to absolute and PC-relative references
   in another.

   Honest scope.  This is the assembling/linking
   core of the modelled fragment, not the real
   Lysogen linker: contents are words, not bytes,
   so instruction encoding, relocation field
   widths, overflow checks and the other XCU
   relocation types (PLT/GOT, TLS, AArch64
   page/offset pairs) are absent; there are no
   archives or archive-member pulling, no common
   symbols, no dynamic linking, PLT/GOT synthesis,
   copy relocations, entry/startup synthesis or
   ELF/XCU serialisation, and no section garbage
   collection or linker scripts.  Nothing here
   shows the real backend emits these objects or
   that the real linker implements this resolution
   order; that refinement is future work, as are
   interleaving/scheduling, locks, unbounded
   loops, the real lexer/grammar and ownership
   sema.  No whole-language or Rust-level claim
   is made; the limitations section stays. -/

/-- Section kinds, mirroring the XCU section
    kinds this fragment needs. -/
inductive ObjSectionKind where
  | text | rodata | data | bss
  deriving DecidableEq, Repr

/-- One relocatable section: kind, alignment
    (in words; zero means no constraint) and
    contents as words.  A `bss` section's contents
    are its zero words, already materialised at
    this granularity. -/
structure ObjSection where
  kind : ObjSectionKind
  align : Nat
  words : List Int
  deriving DecidableEq, Repr

/-- Symbol binding: local symbols are invisible
    outside their object, global symbols are
    visible to every object being combined, weak
    definitions yield to a strong one. -/
inductive ObjBinding where
  | local | global | weak
  deriving DecidableEq, Repr

/-- One symbol-table entry.  `sec = none` is
    an undefined symbol; `sec = some i` is a
    definition at `offset` words into section
    `i` of its own object. -/
structure ObjSymbol where
  name : Nat
  binding : ObjBinding
  sec : Option Nat
  offset : Nat
  size : Nat
  deriving DecidableEq, Repr

/-- Relocation kinds modelled: absolute
    `S + A` and PC-relative `S + A - P`, the
    `ABS64` and `PC32` forms of the XCU table at
    word granularity. -/
inductive ObjRelocKind where
  | abs | pc
  deriving DecidableEq, Repr

/-- One relocation entry: patch the word at
    `offset` in section `sec` of this object
    from symbol index `symbol`, with signed
    addend `addend`. -/
structure ObjReloc where
  sec : Nat
  offset : Nat
  symbol : Nat
  kind : ObjRelocKind
  addend : Int
  deriving DecidableEq, Repr

/-- A relocatable object: sections, symbol table
    and relocation table, the XCU shape. -/
structure LinkObject where
  sections : List ObjSection
  symbols : List ObjSymbol
  relocs : List ObjReloc
  deriving DecidableEq, Repr

/-- Round `addr` up to a multiple of `align`;
    alignment zero is no constraint. -/
def alignUp (addr align : Nat) : Nat :=
  if align = 0 then addr
  else ((addr + align - 1) / align) * align

theorem le_alignUp (addr align : Nat) :
    addr ≤ alignUp addr align := by
  unfold alignUp
  split
  · exact Nat.le_refl addr
  · rename_i h
    have hpos : 0 < align := Nat.pos_of_ne_zero h
    have h1 : addr + align - 1 =
        align * ((addr + align - 1) / align) +
          (addr + align - 1) % align :=
      (Nat.div_add_mod _ _).symm
    have h2 : (addr + align - 1) % align < align :=
      Nat.mod_lt _ hpos
    have h3 : align * ((addr + align - 1) / align) =
        ((addr + align - 1) / align) * align :=
      Nat.mul_comm _ _
    omega

theorem alignUp_dvd {addr align : Nat}
    (h : align ≠ 0) : align ∣ alignUp addr align := by
  unfold alignUp
  rw [ite_eq_right h]
  exact ⟨(addr + align - 1) / align, Nat.mul_comm _ _⟩

theorem alignUp_eq_of_dvd {addr align : Nat}
    (h : align ∣ addr) : alignUp addr align = addr := by
  unfold alignUp
  split
  · rfl
  · rename_i hne
    obtain ⟨k, hk⟩ := h
    have hpos : 0 < align := Nat.pos_of_ne_zero hne
    have : (addr + align - 1) / align = k := by
      rw [hk]
      cases k with
      | zero =>
        simp only [Nat.mul_zero, Nat.zero_add]
        exact Nat.div_eq_of_lt (by omega)
      | succ k =>
        have : align * (k + 1) + align - 1 =
            align * (k + 1) + (align - 1) := by omega
        rw [this, Nat.mul_add_div hpos]
        have : (align - 1) / align = 0 :=
          Nat.div_eq_of_lt (by omega)
        omega
    rw [this, hk]
    exact Nat.mul_comm _ _

theorem alignUp_le_of_dvd {addr align bound : Nat}
    (haddr : addr ≤ bound) (hdvd : align ∣ bound) :
    alignUp addr align ≤ bound := by
  unfold alignUp
  split
  · exact haddr
  · rename_i hne
    obtain ⟨k, hk⟩ := hdvd
    have hpos : 0 < align := Nat.pos_of_ne_zero hne
    have hdiv : (addr + align - 1) / align ≤ k := by
      rw [Nat.div_le_iff_le_mul_add_pred hpos]
      omega
    calc ((addr + align - 1) / align) * align
        ≤ k * align := Nat.mul_le_mul_right align hdiv
      _ = bound := by rw [hk]; exact Nat.mul_comm _ _

/-- A section after layout: which object and
    section it came from, its base address, and
    its (possibly patched) contents. -/
structure PlacedSection where
  obj : Nat
  sec : Nat
  base : Nat
  kind : ObjSectionKind
  align : Nat
  words : List Int
  deriving DecidableEq, Repr

/-- The address just past a list of sections laid
    out from `base`, in order, each aligned. -/
def layoutEndFrom (base : Nat) :
    List ObjSection → Nat
  | [] => base
  | s :: ss =>
      layoutEndFrom
        (alignUp base s.align + s.words.length) ss

theorem le_layoutEndFrom (base : Nat)
    (ss : List ObjSection) :
    base ≤ layoutEndFrom base ss := by
  induction ss generalizing base with
  | nil => exact Nat.le_refl base
  | cons s ss ih =>
    exact Nat.le_trans
      (Nat.le_trans (le_alignUp base s.align)
        (Nat.le_add_right _ _))
      (ih _)

/-- Lay out one object's sections from `base`,
    tagging each with its object and section
    index. -/
def placeSectionsFrom (obj sec base : Nat) :
    List ObjSection → List PlacedSection
  | [] => []
  | s :: ss =>
      ⟨obj, sec, alignUp base s.align,
        s.kind, s.align, s.words⟩ ::
        placeSectionsFrom obj (sec + 1)
          (alignUp base s.align + s.words.length) ss

/-- Lay out every object's sections in order:
    object order first, then section order, each
    section aligned, no gaps beyond alignment. -/
def placeObjectsFrom (object base : Nat) :
    List LinkObject → List PlacedSection
  | [] => []
  | o :: os =>
      placeSectionsFrom object 0 base o.sections ++
        placeObjectsFrom (object + 1)
          (layoutEndFrom base o.sections) os

/-- Layout of a whole link: objects placed from
    `base` in the order given. -/
def placeObjects (base : Nat)
    (objs : List LinkObject) : List PlacedSection :=
  placeObjectsFrom 0 base objs

theorem placeSectionsFrom_length
    (obj sec base : Nat)
    (ss : List ObjSection) :
    (placeSectionsFrom obj sec base ss).length =
      ss.length := by
  induction ss generalizing sec base with
  | nil => rfl
  | cons s ss ih =>
    simp [placeSectionsFrom, ih]

theorem placeObjectsFrom_length
    (object base : Nat) (objs : List LinkObject) :
    (placeObjectsFrom object base objs).length =
      (objs.map (fun o => o.sections.length)).sum := by
  induction objs generalizing object base with
  | nil => rfl
  | cons o os ih =>
    simp [placeObjectsFrom, List.length_append,
      placeSectionsFrom_length, ih]

/-- Every placed section lies inside the layout
    span: its base is at or after the start and
    its end at or before the layout end. -/
theorem placeSectionsFrom_bounded
    {obj sec base : Nat}
    {ss : List ObjSection} {p : PlacedSection}
    (hp : p ∈ placeSectionsFrom obj sec base ss) :
    base ≤ p.base ∧
      p.base + p.words.length ≤
        layoutEndFrom base ss := by
  induction ss generalizing sec base with
  | nil => simp [placeSectionsFrom] at hp
  | cons s ss ih =>
    simp only [placeSectionsFrom, List.mem_cons] at hp
    rcases hp with rfl | hp
    · constructor
      · exact le_alignUp base s.align
      · exact le_layoutEndFrom _ ss
    · obtain ⟨h1, h2⟩ := ih hp
      constructor
      · exact Nat.le_trans
          (Nat.le_trans (le_alignUp base s.align)
            (Nat.le_add_right _ _)) h1
      · exact h2

theorem placeObjectsFrom_bounded
    {object base : Nat} {objs : List LinkObject}
    {p : PlacedSection}
    (hp : p ∈ placeObjectsFrom object base objs) :
    base ≤ p.base := by
  induction objs generalizing object base with
  | nil => simp [placeObjectsFrom] at hp
  | cons o os ih =>
    simp only [placeObjectsFrom, List.mem_append] at hp
    rcases hp with hp | hp
    · exact (placeSectionsFrom_bounded hp).1
    · exact Nat.le_trans (le_layoutEndFrom base o.sections)
        (ih hp)

/-- Placed sections are ordered and disjoint:
    in the placed list, every earlier section
    ends at or before every later section starts.
    Stated over list indices. -/
theorem placeSectionsFrom_ordered
    (obj sec base : Nat)
    (ss : List ObjSection)
    {i j : Nat}
    (hi : i < (placeSectionsFrom obj sec base ss).length)
    (hj : j < (placeSectionsFrom obj sec base ss).length)
    (hij : i < j) :
    (placeSectionsFrom obj sec base ss)[i].base +
        (placeSectionsFrom obj sec base ss)[i].words.length ≤
      (placeSectionsFrom obj sec base ss)[j].base := by
  induction ss generalizing sec base i j with
  | nil => simp [placeSectionsFrom] at hi
  | cons s ss ih =>
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j =>
        have hj' : j <
            (placeSectionsFrom obj (sec + 1)
              (alignUp base s.align + s.words.length) ss).length := by
          simpa [placeSectionsFrom] using hj
        have hmem :
            (placeSectionsFrom obj (sec + 1)
              (alignUp base s.align + s.words.length) ss)[j] ∈
              placeSectionsFrom obj (sec + 1)
                (alignUp base s.align + s.words.length) ss :=
          List.getElem_mem hj'
        have hb := (placeSectionsFrom_bounded hmem).1
        simp only [placeSectionsFrom, List.getElem_cons_zero,
          List.getElem_cons_succ]
        exact hb
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        have hi' : i <
            (placeSectionsFrom obj (sec + 1)
              (alignUp base s.align + s.words.length) ss).length := by
          simpa [placeSectionsFrom] using hi
        have hj' : j <
            (placeSectionsFrom obj (sec + 1)
              (alignUp base s.align + s.words.length) ss).length := by
          simpa [placeSectionsFrom] using hj
        simp only [placeSectionsFrom, List.getElem_cons_succ]
        exact ih _ _ hi' hj' (by omega)


/-- Pairwise layout order: every section ends at
    or before every later section starts. -/
def PlacedOrdered : List PlacedSection → Prop
  | [] => True
  | p :: ps =>
      (∀ q ∈ ps, p.base + p.words.length ≤ q.base) ∧
        PlacedOrdered ps

theorem placedOrdered_append {ps qs : List PlacedSection}
    (hps : PlacedOrdered ps) (hqs : PlacedOrdered qs)
    (hcross : ∀ p ∈ ps, ∀ q ∈ qs,
      p.base + p.words.length ≤ q.base) :
    PlacedOrdered (ps ++ qs) := by
  induction ps with
  | nil => exact hqs
  | cons p ps ih =>
    obtain ⟨hhead, htail⟩ := hps
    refine ⟨?_, ih htail (fun a ha b hb =>
      hcross a (List.mem_cons_of_mem p ha) b hb)⟩
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact hhead q hq
    · exact hcross p (List.mem_cons_self) q hq

theorem placeSectionsFrom_placedOrdered
    (obj sec base : Nat) (ss : List ObjSection) :
    PlacedOrdered (placeSectionsFrom obj sec base ss) := by
  induction ss generalizing sec base with
  | nil => trivial
  | cons s ss ih =>
    refine ⟨?_, ih _ _⟩
    intro q hq
    exact (placeSectionsFrom_bounded hq).1

/-- The whole layout is ordered and disjoint,
    across object boundaries as well as inside
    one object. -/
theorem placeObjectsFrom_placedOrdered
    (obj base : Nat) (objs : List LinkObject) :
    PlacedOrdered (placeObjectsFrom obj base objs) := by
  induction objs generalizing obj base with
  | nil => trivial
  | cons o os ih =>
    apply placedOrdered_append
    · exact placeSectionsFrom_placedOrdered _ _ _ _
    · exact ih _ _
    · intro p hp q hq
      exact Nat.le_trans
        (placeSectionsFrom_bounded hp).2
        (placeObjectsFrom_bounded hq)

theorem placeObjects_placedOrdered
    (base : Nat) (objs : List LinkObject) :
    PlacedOrdered (placeObjects base objs) :=
  placeObjectsFrom_placedOrdered 0 base objs

/-- A placed section really is one of the input
    sections, with its kind, alignment and
    contents unchanged and its base aligned. -/
theorem mem_placeSectionsFrom_fields
    {obj sec base : Nat} {ss : List ObjSection}
    {p : PlacedSection}
    (hp : p ∈ placeSectionsFrom obj sec base ss) :
    ∃ s ∈ ss, p.obj = obj ∧ p.kind = s.kind ∧
      p.align = s.align ∧ p.words = s.words ∧
      (s.align = 0 ∨ s.align ∣ p.base) := by
  induction ss generalizing sec base with
  | nil => simp [placeSectionsFrom] at hp
  | cons s ss ih =>
    simp only [placeSectionsFrom, List.mem_cons] at hp
    rcases hp with rfl | hp
    · refine ⟨s, List.mem_cons_self, rfl, rfl,
        rfl, rfl, ?_⟩
      by_cases h : s.align = 0
      · exact Or.inl h
      · exact Or.inr (alignUp_dvd h)
    · obtain ⟨t, ht, h1, h2, h3, h4, h5⟩ := ih hp
      exact ⟨t, List.mem_cons_of_mem s ht, h1, h2,
        h3, h4, h5⟩

theorem mem_placeObjectsFrom_fields
    {obj base : Nat} {objs : List LinkObject}
    {p : PlacedSection}
    (hp : p ∈ placeObjectsFrom obj base objs) :
    ∃ o ∈ objs, ∃ s ∈ o.sections,
      p.kind = s.kind ∧ p.align = s.align ∧
        p.words = s.words ∧
        (s.align = 0 ∨ s.align ∣ p.base) := by
  induction objs generalizing obj base with
  | nil => simp [placeObjectsFrom] at hp
  | cons o os ih =>
    simp only [placeObjectsFrom, List.mem_append] at hp
    rcases hp with hp | hp
    · obtain ⟨s, hs, -, h2, h3, h4, h5⟩ :=
        mem_placeSectionsFrom_fields hp
      exact ⟨o, List.mem_cons_self, s, hs,
        h2, h3, h4, h5⟩
    · obtain ⟨o', ho', s, hs, h2, h3, h4, h5⟩ := ih hp
      exact ⟨o', List.mem_cons_of_mem o ho', s, hs,
        h2, h3, h4, h5⟩


/-- The placed section for one object/section
    pair, if layout produced it. -/
def placedAt (placed : List PlacedSection)
    (obj sec : Nat) : Option PlacedSection :=
  placed.find? (fun p => p.obj == obj && p.sec == sec)

theorem placedAt_mem {placed : List PlacedSection}
    {obj sec : Nat} {p : PlacedSection}
    (h : placedAt placed obj sec = some p) :
    p ∈ placed ∧ p.obj = obj ∧ p.sec = sec := by
  unfold placedAt at h
  have hmem := List.mem_of_find?_eq_some h
  have hcond := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
  exact ⟨hmem, hcond.1, hcond.2⟩

/-- The linked address of a defined symbol: its
    section's base plus its offset in the section.
    Undefined symbols have no address of their
    own; resolution supplies one from another
    object, or fails. -/
def symbolAddress (placed : List PlacedSection)
    (obj : Nat) (sym : ObjSymbol) : Option Nat :=
  match sym.sec with
  | none => none
  | some sec =>
      (placedAt placed obj sec).map
        (fun p => p.base + sym.offset)

theorem symbolAddress_undefined
    (placed : List PlacedSection) (obj : Nat)
    {sym : ObjSymbol} (h : sym.sec = none) :
    symbolAddress placed obj sym = none := by
  unfold symbolAddress
  rw [h]

theorem symbolAddress_defined
    {placed : List PlacedSection} {obj sec : Nat}
    {sym : ObjSymbol} {p : PlacedSection}
    (hsec : sym.sec = some sec)
    (hp : placedAt placed obj sec = some p) :
    symbolAddress placed obj sym =
      some (p.base + sym.offset) := by
  simp [symbolAddress, hsec, hp]

/-- Addresses of every definition of `name` with
    the given binding, in object order then
    symbol-table order, starting object numbering
    at `obj`.  Undefined entries contribute
    nothing: only definitions are collected. -/
def bindingDefinitionsFrom
    (placed : List PlacedSection) (obj : Nat)
    (binding : ObjBinding) (name : Nat) :
    List LinkObject → List Nat
  | [] => []
  | o :: os =>
      (o.symbols.filterMap (fun s =>
        if s.name = name ∧ s.binding = binding then
          symbolAddress placed obj s
        else none)) ++
        bindingDefinitionsFrom placed (obj + 1)
          binding name os

/-- All definition addresses of a name with a
    binding, across the whole link. -/
def bindingDefinitions (placed : List PlacedSection)
    (objs : List LinkObject) (binding : ObjBinding)
    (name : Nat) : List Nat :=
  bindingDefinitionsFrom placed 0 binding name objs

theorem mem_bindingDefinitionsFrom_iff
    {placed : List PlacedSection} {obj : Nat}
    {binding : ObjBinding} {name addr : Nat}
    {objs : List LinkObject} :
    addr ∈ bindingDefinitionsFrom placed obj
        binding name objs ↔
      ∃ oi o s, objs[oi]? = some o ∧
        s ∈ o.symbols ∧ s.name = name ∧
        s.binding = binding ∧
        symbolAddress placed (obj + oi) s =
          some addr := by
  induction objs generalizing obj with
  | nil => simp [bindingDefinitionsFrom]
  | cons o os ih =>
    constructor
    · intro h
      simp only [bindingDefinitionsFrom,
        List.mem_append, List.mem_filterMap] at h
      rcases h with ⟨s, hs, haddr⟩ | h
      · by_cases hcond :
            s.name = name ∧ s.binding = binding
        · rw [ite_eq_left hcond] at haddr
          exact ⟨0, o, s, rfl, hs, hcond.1, hcond.2,
            by simpa using haddr⟩
        · rw [ite_eq_right hcond] at haddr
          simp at haddr
      · obtain ⟨oi, o', s, ho, hs, hn, hb, haddr⟩ :=
          ih.mp h
        refine ⟨oi + 1, o', s, ?_, hs, hn, hb, ?_⟩
        · cases oi <;> simpa using ho
        · have : obj + (oi + 1) = obj + 1 + oi := by
            omega
          rw [this]
          exact haddr
    · rintro ⟨oi, o', s, ho, hs, hn, hb, haddr⟩
      cases oi with
      | zero =>
        simp only [List.getElem?_cons_zero,
          Option.some.injEq] at ho
        subst ho
        simp only [bindingDefinitionsFrom,
          List.mem_append, List.mem_filterMap]
        left
        exact ⟨s, hs, by
          rw [ite_eq_left ⟨hn, hb⟩]
          simpa using haddr⟩
      | succ oi =>
        simp only [List.getElem?_cons_succ] at ho
        simp only [bindingDefinitionsFrom,
          List.mem_append]
        right
        apply ih.mpr
        refine ⟨oi, o', s, ho, hs, hn, hb, ?_⟩
        have : obj + (oi + 1) = obj + 1 + oi := by
          omega
        rw [this] at haddr
        exact haddr

theorem bindingDefinitionsFrom_append
    (placed : List PlacedSection) (obj : Nat)
    (binding : ObjBinding) (name : Nat)
    (objs1 objs2 : List LinkObject) :
    bindingDefinitionsFrom placed obj binding name
        (objs1 ++ objs2) =
      bindingDefinitionsFrom placed obj binding name
          objs1 ++
        bindingDefinitionsFrom placed
          (obj + objs1.length) binding name objs2 := by
  induction objs1 generalizing obj with
  | nil => simp [bindingDefinitionsFrom]
  | cons o os ih =>
    simp only [List.cons_append, bindingDefinitionsFrom,
      List.length_cons, List.append_assoc]
    rw [ih]
    have : obj + (os.length + 1) =
        obj + 1 + os.length := by omega
    rw [this]

/-- Resolution of a global name: a unique strong
    definition wins, duplicate strong definitions
    are an error, otherwise the first weak
    definition, otherwise an error. -/
def resolveGlobalName (placed : List PlacedSection)
    (objs : List LinkObject) (name : Nat) :
    Option Nat :=
  match bindingDefinitions placed objs .global name,
      bindingDefinitions placed objs .weak name with
  | [a], _ => some a
  | [], w :: _ => some w
  | _, _ => none

/-- Resolution of a weak name: as global, except
    a name with no definition at all resolves to
    zero instead of failing. -/
def resolveWeakName (placed : List PlacedSection)
    (objs : List LinkObject) (name : Nat) :
    Option Nat :=
  match bindingDefinitions placed objs .global name,
      bindingDefinitions placed objs .weak name with
  | [a], _ => some a
  | [], w :: _ => some w
  | [], [] => some 0
  | _, _ => none

/-- Resolve one symbol-table entry in its object:
    locals only ever inside their own object,
    globals and weaks by name across the link. -/
def resolveSymbol (placed : List PlacedSection)
    (objs : List LinkObject) (obj : Nat)
    (sym : ObjSymbol) : Option Nat :=
  match sym.binding with
  | .local => symbolAddress placed obj sym
  | .global => resolveGlobalName placed objs sym.name
  | .weak => resolveWeakName placed objs sym.name

/-- A local symbol never consults another object:
    its resolution depends only on the layout and
    its own entry. -/
theorem resolveSymbol_local
    (placed : List PlacedSection)
    (objs : List LinkObject) (obj : Nat)
    {sym : ObjSymbol} (h : sym.binding = .local) :
    resolveSymbol placed objs obj sym =
      symbolAddress placed obj sym := by
  unfold resolveSymbol
  rw [h]

theorem resolveGlobalName_unique
    {placed : List PlacedSection}
    {objs : List LinkObject} {name addr : Nat}
    (h : bindingDefinitions placed objs .global name =
      [addr]) :
    resolveGlobalName placed objs name = some addr := by
  unfold resolveGlobalName
  rw [h]

theorem resolveGlobalName_duplicate
    {placed : List PlacedSection}
    {objs : List LinkObject} {name a b : Nat}
    {rest : List Nat}
    (h : bindingDefinitions placed objs .global name =
      a :: b :: rest) :
    resolveGlobalName placed objs name = none := by
  unfold resolveGlobalName
  rw [h]

theorem resolveGlobalName_missing
    {placed : List PlacedSection}
    {objs : List LinkObject} {name : Nat}
    (hg : bindingDefinitions placed objs .global name =
      [])
    (hw : bindingDefinitions placed objs .weak name =
      []) :
    resolveGlobalName placed objs name = none := by
  unfold resolveGlobalName
  rw [hg, hw]

theorem resolveWeakName_missing
    {placed : List PlacedSection}
    {objs : List LinkObject} {name : Nat}
    (hg : bindingDefinitions placed objs .global name =
      [])
    (hw : bindingDefinitions placed objs .weak name =
      []) :
    resolveWeakName placed objs name = some 0 := by
  unfold resolveWeakName
  rw [hg, hw]

theorem resolveWeakName_duplicate
    {placed : List PlacedSection}
    {objs : List LinkObject} {name a b : Nat}
    {rest : List Nat}
    (h : bindingDefinitions placed objs .global name =
      a :: b :: rest) :
    resolveWeakName placed objs name = none := by
  unfold resolveWeakName
  rw [h]

/-- Resolution is sound: a resolved global
    address is the address of a strong or weak
    definition of that name somewhere in the
    link — never an invented address. -/
theorem resolveGlobalName_sound
    {placed : List PlacedSection}
    {objs : List LinkObject} {name addr : Nat}
    (h : resolveGlobalName placed objs name =
      some addr) :
    addr ∈ bindingDefinitions placed objs .global name ∨
      addr ∈ bindingDefinitions placed objs .weak name := by
  unfold resolveGlobalName at h
  cases hg : bindingDefinitions placed objs .global name with
  | nil =>
    cases hw : bindingDefinitions placed objs .weak name with
    | nil => simp [hg, hw] at h
    | cons w ws =>
      simp [hg, hw] at h
      subst h
      exact Or.inr (by simp)
  | cons a as =>
    cases as with
    | nil =>
      simp [hg] at h
      subst h
      exact Or.inl (by simp)
    | cons b bs =>
      cases hw : bindingDefinitions placed objs .weak name <;>
        simp [hg, hw] at h

theorem resolveWeakName_sound
    {placed : List PlacedSection}
    {objs : List LinkObject} {name addr : Nat}
    (h : resolveWeakName placed objs name =
      some addr) :
    addr = 0 ∨
      addr ∈ bindingDefinitions placed objs .global name ∨
      addr ∈ bindingDefinitions placed objs .weak name := by
  unfold resolveWeakName at h
  cases hg : bindingDefinitions placed objs .global name with
  | nil =>
    cases hw : bindingDefinitions placed objs .weak name with
    | nil =>
      simp [hg, hw] at h
      exact Or.inl h.symm
    | cons w ws =>
      simp [hg, hw] at h
      subst h
      exact Or.inr (Or.inr (by simp))
  | cons a as =>
    cases as with
    | nil =>
      simp [hg] at h
      subst h
      exact Or.inr (Or.inl (by simp))
    | cons b bs =>
      cases hw : bindingDefinitions placed objs .weak name <;>
        simp [hg, hw] at h

/-- The entry symbol of a link resolves exactly
    as a global name: unique strong definition or
    first weak, duplicate or missing is an
    error. -/
def linkEntry (placed : List PlacedSection)
    (objs : List LinkObject) (name : Nat) :
    Option Nat :=
  resolveGlobalName placed objs name


/-- The value a relocation writes: `S + A` for
    absolute, `S + A - P` for PC-relative, where
    `S` is the resolved symbol address and `P`
    the address of the slot being patched. -/
def relocValue (kind : ObjRelocKind) (S : Nat)
    (addend : Int) (P : Nat) : Int :=
  match kind with
  | .abs => (S : Int) + addend
  | .pc => (S : Int) + addend - (P : Int)

theorem relocValue_abs (S : Nat) (addend : Int)
    (P : Nat) :
    relocValue .abs S addend P = (S : Int) + addend :=
  rfl

theorem relocValue_pc (S : Nat) (addend : Int)
    (P : Nat) :
    relocValue .pc S addend P =
      (S : Int) + addend - (P : Int) :=
  rfl

/-- The value one relocation entry writes, if its
    symbol index is in range, its symbol resolves
    and its section was placed. -/
def relocTarget (placed : List PlacedSection)
    (objs : List LinkObject) (obj : Nat)
    (r : ObjReloc) : Option Int := do
  let o ← objs[obj]?
  let sym ← o.symbols[r.symbol]?
  let addr ← resolveSymbol placed objs obj sym
  let p ← placedAt placed obj r.sec
  pure (relocValue r.kind addr r.addend
    (p.base + r.offset))

theorem relocTarget_eq
    {placed : List PlacedSection}
    {objs : List LinkObject} {obj : Nat}
    {o : LinkObject} {r : ObjReloc}
    {sym : ObjSymbol} {addr : Nat}
    {p : PlacedSection}
    (ho : objs[obj]? = some o)
    (hsym : o.symbols[r.symbol]? = some sym)
    (haddr : resolveSymbol placed objs obj sym =
      some addr)
    (hp : placedAt placed obj r.sec = some p) :
    relocTarget placed objs obj r =
      some (relocValue r.kind addr r.addend
        (p.base + r.offset)) := by
  simp [relocTarget, ho, hsym, haddr, hp]

/-- One relocation is linkable: its section and
    offset are in bounds and its symbol resolves.
    Anything else is a hard link error. -/
def relocOk (placed : List PlacedSection)
    (objs : List LinkObject) (obj : Nat)
    (r : ObjReloc) : Bool :=
  match objs[obj]? with
  | none => false
  | some o =>
      match o.sections[r.sec]? with
      | none => false
      | some sec =>
          decide (r.offset < sec.words.length) &&
            (relocTarget placed objs obj r).isSome

def linkOkFrom (placed : List PlacedSection)
    (objs : List LinkObject) (obj : Nat) :
    List LinkObject → Bool
  | [] => true
  | o :: os =>
      o.relocs.all (relocOk placed objs obj) &&
        linkOkFrom placed objs (obj + 1) os

/-- Every relocation in the link is linkable. -/
def linkOk (placed : List PlacedSection)
    (objs : List LinkObject) : Bool :=
  linkOkFrom placed objs 0 objs

theorem linkOkFrom_iff
    {placed : List PlacedSection}
    {objs rest : List LinkObject} {obj : Nat} :
    linkOkFrom placed objs obj rest = true ↔
      ∀ oi o, rest[oi]? = some o →
        ∀ r ∈ o.relocs,
          relocOk placed objs (obj + oi) r = true := by
  induction rest generalizing obj with
  | nil => simp [linkOkFrom]
  | cons o os ih =>
    constructor
    · intro h oi o' ho r hr
      simp only [linkOkFrom, Bool.and_eq_true] at h
      cases oi with
      | zero =>
        simp only [List.getElem?_cons_zero,
          Option.some.injEq] at ho
        subst ho
        have := List.all_eq_true.mp h.1 r hr
        simpa using this
      | succ oi =>
        simp only [List.getElem?_cons_succ] at ho
        have h' := ih.mp h.2 oi o' ho r hr
        have : obj + (oi + 1) = obj + 1 + oi := by
          omega
        rw [this]
        exact h'
    · intro h
      simp only [linkOkFrom, Bool.and_eq_true]
      constructor
      · apply List.all_eq_true.mpr
        intro r hr
        have := h 0 o rfl r hr
        simpa using this
      · apply ih.mpr
        intro oi o' ho r hr
        have h' := h (oi + 1) o' (by
          simpa using ho) r hr
        have : obj + (oi + 1) = obj + 1 + oi := by
          omega
        rw [this] at h'
        exact h'

theorem linkOk_reloc
    {placed : List PlacedSection}
    {objs : List LinkObject} {obj : Nat}
    {o : LinkObject} {r : ObjReloc}
    (hok : linkOk placed objs = true)
    (ho : objs[obj]? = some o) (hr : r ∈ o.relocs) :
    relocOk placed objs obj r = true := by
  have h := linkOkFrom_iff.mp hok obj o ho r hr
  simpa using h

/-- A linkable relocation really is in bounds and
    really resolves: the checker is not vacuous. -/
theorem relocOk_spec
    {placed : List PlacedSection}
    {objs : List LinkObject} {obj : Nat}
    {o : LinkObject} {r : ObjReloc}
    (ho : objs[obj]? = some o)
    (h : relocOk placed objs obj r = true) :
    ∃ sec, o.sections[r.sec]? = some sec ∧
      r.offset < sec.words.length ∧
      ∃ v, relocTarget placed objs obj r = some v := by
  cases hsec : o.sections[r.sec]? with
  | none => simp [relocOk, ho, hsec] at h
  | some sec =>
    simp only [relocOk, ho, hsec] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq,
      Option.isSome_iff_exists] at h
    exact ⟨sec, rfl, h.1, h.2⟩

/-- Patch words from a starting offset: a word
    with a relocation at its offset is replaced
    by that relocation's target value (the first
    such relocation, if several name one slot);
    every other word is untouched. -/
def patchWordsFrom (offset : Nat) :
    List Int → List ObjReloc →
      (ObjReloc → Int) → List Int
  | [], _, _ => []
  | w :: ws, relocs, target =>
      (match relocs.find?
          (fun r => r.offset == offset) with
       | some r => target r
       | none => w) ::
        patchWordsFrom (offset + 1) ws relocs target

def patchWords (words : List Int)
    (relocs : List ObjReloc)
    (target : ObjReloc → Int) : List Int :=
  patchWordsFrom 0 words relocs target

theorem patchWordsFrom_length (offset : Nat)
    (words : List Int) (relocs : List ObjReloc)
    (target : ObjReloc → Int) :
    (patchWordsFrom offset words relocs target).length =
      words.length := by
  induction words generalizing offset with
  | nil => rfl
  | cons w ws ih =>
    simp [patchWordsFrom, ih]

theorem patchWords_length (words : List Int)
    (relocs : List ObjReloc)
    (target : ObjReloc → Int) :
    (patchWords words relocs target).length =
      words.length :=
  patchWordsFrom_length 0 words relocs target

theorem patchWordsFrom_get? (offset i : Nat)
    (words : List Int) (relocs : List ObjReloc)
    (target : ObjReloc → Int) :
    (patchWordsFrom offset words relocs target)[i]? =
      (words[i]?).map (fun w =>
        match relocs.find?
            (fun r => r.offset == offset + i) with
        | some r => target r
        | none => w) := by
  induction words generalizing offset i with
  | nil => rfl
  | cons w ws ih =>
    cases i with
    | zero =>
      simp [patchWordsFrom]
    | succ i =>
      simp only [patchWordsFrom, List.getElem?_cons_succ]
      rw [ih]
      have harg : offset + 1 + i = offset + (i + 1) := by
        omega
      rw [harg]

/-- A word no relocation names is unchanged by
    patching. -/
theorem patchWords_get?_of_no_reloc
    {words : List Int} {relocs : List ObjReloc}
    {target : ObjReloc → Int} {i : Nat} {w : Int}
    (hw : words[i]? = some w)
    (hnone : relocs.find?
      (fun r => r.offset == i) = none) :
    (patchWords words relocs target)[i]? = some w := by
  unfold patchWords
  rw [patchWordsFrom_get?, hw]
  simp [hnone]

/-- A relocated slot holds exactly its
    relocation's target value. -/
theorem patchWords_get?_of_reloc
    {words : List Int} {relocs : List ObjReloc}
    {target : ObjReloc → Int} {r : ObjReloc}
    {w : Int}
    (hw : words[r.offset]? = some w)
    (hfind : relocs.find?
      (fun x => x.offset == r.offset) = some r) :
    (patchWords words relocs target)[r.offset]? =
      some (target r) := by
  unfold patchWords
  rw [patchWordsFrom_get?, hw]
  simp [hfind]

/-- One placed section after patching: same
    object, section, base, kind and alignment;
    contents patched by this object's relocations
    for this section.  Unresolvable targets patch
    to zero here, but `linkImage` refuses the
    whole link in that case, so a linked image
    never contains such a slot. -/
def linkedSection (placed : List PlacedSection)
    (objs : List LinkObject) (p : PlacedSection) :
    PlacedSection :=
  { p with
    words := patchWords p.words
      ((objs[p.obj]?.map (fun o =>
        o.relocs.filter (fun r => r.sec == p.sec))).getD [])
      (fun r => (relocTarget placed objs p.obj r).getD 0) }

theorem linkedSection_fields
    (placed : List PlacedSection)
    (objs : List LinkObject) (p : PlacedSection) :
    (linkedSection placed objs p).obj = p.obj ∧
    (linkedSection placed objs p).sec = p.sec ∧
    (linkedSection placed objs p).base = p.base ∧
    (linkedSection placed objs p).kind = p.kind ∧
    (linkedSection placed objs p).align = p.align ∧
    (linkedSection placed objs p).words.length =
      p.words.length := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  unfold linkedSection
  exact patchWords_length _ _ _

/-- Link objects from `base`: lay out, check
    every relocation, patch.  `none` is the hard
    error — duplicate strong definitions, missing
    globals and out-of-bounds relocations all
    refuse the whole link. -/
def linkImage (base : Nat) (objs : List LinkObject) :
    Option (List PlacedSection) :=
  if linkOk (placeObjects base objs) objs then
    some ((placeObjects base objs).map
      (linkedSection (placeObjects base objs) objs))
  else none

theorem linkImage_eq_some_iff
    {base : Nat} {objs : List LinkObject}
    {image : List PlacedSection} :
    linkImage base objs = some image ↔
      linkOk (placeObjects base objs) objs = true ∧
        image = (placeObjects base objs).map
          (linkedSection (placeObjects base objs) objs) := by
  unfold linkImage
  split
  · rename_i h
    constructor
    · intro himg
      exact ⟨h, by
        simp only [Option.some.injEq] at himg
        exact himg.symm⟩
    · rintro ⟨-, rfl⟩
      rfl
  · rename_i h
    constructor
    · intro himg
      simp at himg
    · rintro ⟨hok, -⟩
      rw [hok] at h
      simp at h

theorem linkImage_none_of_not_ok
    {base : Nat} {objs : List LinkObject}
    (h : linkOk (placeObjects base objs) objs = false) :
    linkImage base objs = none := by
  unfold linkImage
  rw [h]
  rfl

/-- The linked image has exactly the placed
    sections, in order, with bases, kinds,
    alignments and lengths preserved. -/
theorem linkImage_sections
    {base : Nat} {objs : List LinkObject}
    {image : List PlacedSection}
    (h : linkImage base objs = some image) :
    image.length = (placeObjects base objs).length ∧
    ∀ q ∈ image, ∃ p ∈ placeObjects base objs,
      q.obj = p.obj ∧ q.sec = p.sec ∧
      q.base = p.base ∧ q.kind = p.kind ∧
      q.align = p.align ∧
      q.words.length = p.words.length := by
  obtain ⟨-, rfl⟩ := linkImage_eq_some_iff.mp h
  constructor
  · simp
  · intro q hq
    simp only [List.mem_map] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    exact ⟨p, hp, linkedSection_fields _ _ p⟩


/-- A relocated slot in the linked image holds
    exactly its relocation target value: `S + A`
    or `S + A - P` by `relocTarget_eq`. -/
theorem linkImage_reloc_slot
    {base : Nat} {objs : List LinkObject}
    {image : List PlacedSection}
    {p : PlacedSection} {o : LinkObject}
    {r : ObjReloc} {v w : Int}
    (himage : linkImage base objs = some image)
    (hp : p ∈ placeObjects base objs)
    (ho : objs[p.obj]? = some o)
    (_hsec : r.sec = p.sec)
    (hfind : (o.relocs.filter
        (fun x => x.sec == p.sec)).find?
        (fun x => x.offset == r.offset) = some r)
    (htarget : relocTarget (placeObjects base objs)
      objs p.obj r = some v)
    (hw : p.words[r.offset]? = some w) :
    ∃ q ∈ image, q.obj = p.obj ∧ q.sec = p.sec ∧
      q.base = p.base ∧
      q.words[r.offset]? = some v := by
  obtain ⟨-, rfl⟩ := linkImage_eq_some_iff.mp himage
  refine ⟨linkedSection (placeObjects base objs) objs p,
    List.mem_map_of_mem hp, rfl, rfl, rfl, ?_⟩
  unfold linkedSection
  simp only [ho, Option.map_some, Option.getD_some]
  have hslot := patchWords_get?_of_reloc
    (target := fun x =>
      (relocTarget (placeObjects base objs) objs
        p.obj x).getD 0) hw hfind
  simpa [htarget] using hslot

/-- A word no relocation names keeps its object
    contents in the linked image. -/
theorem linkImage_word_of_no_reloc
    {base : Nat} {objs : List LinkObject}
    {image : List PlacedSection}
    {p : PlacedSection} {o : LinkObject}
    {i : Nat} {w : Int}
    (himage : linkImage base objs = some image)
    (hp : p ∈ placeObjects base objs)
    (ho : objs[p.obj]? = some o)
    (hfind : (o.relocs.filter
        (fun x => x.sec == p.sec)).find?
        (fun x => x.offset == i) = none)
    (hw : p.words[i]? = some w) :
    ∃ q ∈ image, q.obj = p.obj ∧ q.sec = p.sec ∧
      q.base = p.base ∧ q.words[i]? = some w := by
  obtain ⟨-, rfl⟩ := linkImage_eq_some_iff.mp himage
  refine ⟨linkedSection (placeObjects base objs) objs p,
    List.mem_map_of_mem hp, rfl, rfl, rfl, ?_⟩
  unfold linkedSection
  simp only [ho, Option.map_some, Option.getD_some]
  exact patchWords_get?_of_no_reloc hw hfind

/-- An unresolvable referenced symbol refuses the
    whole link. -/
theorem linkImage_none_of_unresolvable
    {base : Nat} {objs : List LinkObject}
    {obj : Nat} {o : LinkObject} {r : ObjReloc}
    {sym : ObjSymbol}
    (ho : objs[obj]? = some o) (hr : r ∈ o.relocs)
    (hsym : o.symbols[r.symbol]? = some sym)
    (hres : resolveSymbol (placeObjects base objs)
      objs obj sym = none) :
    linkImage base objs = none := by
  apply linkImage_none_of_not_ok
  cases hok : linkOk (placeObjects base objs) objs with
  | false => rfl
  | true =>
    exfalso
    have hrel := linkOk_reloc hok ho hr
    obtain ⟨sec, -, -, v, hv⟩ := relocOk_spec ho hrel
    simp [relocTarget, ho, hsym, hres] at hv

/-- Duplicate strong definitions of a referenced
    global refuse the whole link: the linker
    errors instead of choosing. -/
theorem linkImage_none_of_duplicate
    {base : Nat} {objs : List LinkObject}
    {obj : Nat} {o : LinkObject} {r : ObjReloc}
    {sym : ObjSymbol} {a b : Nat} {rest : List Nat}
    (ho : objs[obj]? = some o) (hr : r ∈ o.relocs)
    (hsym : o.symbols[r.symbol]? = some sym)
    (hbind : sym.binding = .global)
    (hdup : bindingDefinitions (placeObjects base objs)
      objs .global sym.name = a :: b :: rest) :
    linkImage base objs = none := by
  apply linkImage_none_of_unresolvable ho hr hsym
  unfold resolveSymbol
  rw [hbind]
  exact resolveGlobalName_duplicate hdup

/-- A referenced global with no definition
    anywhere refuses the whole link. -/
theorem linkImage_none_of_missing
    {base : Nat} {objs : List LinkObject}
    {obj : Nat} {o : LinkObject} {r : ObjReloc}
    {sym : ObjSymbol}
    (ho : objs[obj]? = some o) (hr : r ∈ o.relocs)
    (hsym : o.symbols[r.symbol]? = some sym)
    (hbind : sym.binding = .global)
    (hg : bindingDefinitions (placeObjects base objs)
      objs .global sym.name = [])
    (hw : bindingDefinitions (placeObjects base objs)
      objs .weak sym.name = []) :
    linkImage base objs = none := by
  apply linkImage_none_of_unresolvable ho hr hsym
  unfold resolveSymbol
  rw [hbind]
  exact resolveGlobalName_missing hg hw

/-- The empty object: no sections, symbols or
    relocations. -/
def emptyLinkObject : LinkObject :=
  ⟨[], [], []⟩

def layoutEndObjectsFrom (base : Nat) :
    List LinkObject → Nat
  | [] => base
  | o :: os =>
      layoutEndObjectsFrom
        (layoutEndFrom base o.sections) os

theorem placeObjectsFrom_append
    (obj base : Nat) (objs1 objs2 : List LinkObject) :
    placeObjectsFrom obj base (objs1 ++ objs2) =
      placeObjectsFrom obj base objs1 ++
        placeObjectsFrom (obj + objs1.length)
          (layoutEndObjectsFrom base objs1) objs2 := by
  induction objs1 generalizing obj base with
  | nil => simp [placeObjectsFrom, layoutEndObjectsFrom]
  | cons o os ih =>
    simp only [List.cons_append, placeObjectsFrom,
      layoutEndObjectsFrom, List.length_cons,
      List.append_assoc]
    rw [ih]
    have : obj + (os.length + 1) =
        obj + 1 + os.length := by omega
    rw [this]

theorem linkOkFrom_append
    (placed : List PlacedSection)
    (objs : List LinkObject) (obj : Nat)
    (objs1 objs2 : List LinkObject) :
    linkOkFrom placed objs obj (objs1 ++ objs2) =
      (linkOkFrom placed objs obj objs1 &&
        linkOkFrom placed objs (obj + objs1.length)
          objs2) := by
  induction objs1 generalizing obj with
  | nil => simp [linkOkFrom]
  | cons o os ih =>
    simp only [List.cons_append, linkOkFrom,
      List.length_cons]
    rw [ih]
    have : obj + (os.length + 1) =
        obj + 1 + os.length := by omega
    rw [this]
    cases o.relocs.all (relocOk placed objs obj) <;>
      cases linkOkFrom placed objs (obj + 1) os <;>
      cases linkOkFrom placed objs
        (obj + 1 + os.length) objs2 <;> rfl

/-- Appending an empty object changes neither
    layout nor the linked image: separate
    compilation units that contribute nothing do
    not perturb the link. -/
theorem placeObjects_append_empty
    (base : Nat) (objs : List LinkObject) :
    placeObjects base (objs ++ [emptyLinkObject]) =
      placeObjects base objs := by
  unfold placeObjects
  rw [placeObjectsFrom_append]
  simp [placeObjectsFrom, emptyLinkObject,
    placeSectionsFrom]

theorem bindingDefinitions_append_empty
    (placed : List PlacedSection)
    (objs : List LinkObject) (binding : ObjBinding)
    (name : Nat) :
    bindingDefinitions placed
        (objs ++ [emptyLinkObject]) binding name =
      bindingDefinitions placed objs binding name := by
  unfold bindingDefinitions
  rw [bindingDefinitionsFrom_append]
  simp [bindingDefinitionsFrom, emptyLinkObject]


theorem relocTarget_append_empty
    {placed : List PlacedSection}
    {objs : List LinkObject} {obj : Nat}
    {r : ObjReloc} (hobj : obj < objs.length) :
    relocTarget placed (objs ++ [emptyLinkObject])
        obj r =
      relocTarget placed objs obj r := by
  cases ho : objs[obj]? with
  | none =>
    simp [relocTarget, List.getElem?_append_left hobj, ho]
  | some o =>
    cases hsym : o.symbols[r.symbol]? with
    | none =>
      simp [relocTarget, List.getElem?_append_left hobj,
        ho, hsym]
    | some sym =>
      have hres :
          resolveSymbol placed
              (objs ++ [emptyLinkObject]) obj sym =
            resolveSymbol placed objs obj sym := by
        unfold resolveSymbol resolveGlobalName
          resolveWeakName
        cases sym.binding <;>
          simp [bindingDefinitions_append_empty]
      simp [relocTarget, List.getElem?_append_left hobj,
        ho, hsym, hres]

theorem relocOk_append_empty
    {placed : List PlacedSection}
    {objs : List LinkObject} {obj : Nat}
    {r : ObjReloc} (hobj : obj < objs.length) :
    relocOk placed (objs ++ [emptyLinkObject])
        obj r =
      relocOk placed objs obj r := by
  unfold relocOk
  rw [List.getElem?_append_left hobj,
    relocTarget_append_empty hobj]

theorem linkOkFrom_append_empty_left
    {placed : List PlacedSection}
    {objs rest : List LinkObject} {obj : Nat}
    (hbound : obj + rest.length ≤ objs.length) :
    linkOkFrom placed (objs ++ [emptyLinkObject])
        obj rest =
      linkOkFrom placed objs obj rest := by
  induction rest generalizing obj with
  | nil => rfl
  | cons o os ih =>
    simp only [linkOkFrom, List.length_cons] at hbound ⊢
    have hobj : obj < objs.length := by omega
    rw [ih (by omega)]
    have hall :
        o.relocs.all
            (relocOk placed (objs ++ [emptyLinkObject]) obj) =
          o.relocs.all (relocOk placed objs obj) :=
      by
        congr 1
        funext r
        exact relocOk_append_empty hobj
    rw [hall]

theorem linkedSection_append_empty
    {placed : List PlacedSection}
    {objs : List LinkObject} {p : PlacedSection}
    (hobj : p.obj < objs.length) :
    linkedSection placed (objs ++ [emptyLinkObject]) p =
      linkedSection placed objs p := by
  unfold linkedSection
  rw [List.getElem?_append_left hobj]
  congr 2
  funext r
  rw [relocTarget_append_empty hobj]

theorem mem_placeObjectsFrom_obj_bound
    {obj base : Nat} {objs : List LinkObject}
    {p : PlacedSection}
    (hp : p ∈ placeObjectsFrom obj base objs) :
    obj ≤ p.obj ∧ p.obj < obj + objs.length := by
  induction objs generalizing obj base with
  | nil => simp [placeObjectsFrom] at hp
  | cons o os ih =>
    simp only [placeObjectsFrom, List.mem_append,
      List.length_cons] at hp ⊢
    rcases hp with hp | hp
    · obtain ⟨s, -, hobj, -⟩ :=
        mem_placeSectionsFrom_fields hp
      omega
    · obtain ⟨h1, h2⟩ := ih hp
      omega

theorem linkImage_append_empty
    (base : Nat) (objs : List LinkObject) :
    linkImage base (objs ++ [emptyLinkObject]) =
      linkImage base objs := by
  unfold linkImage
  rw [placeObjects_append_empty]
  have hok :
      linkOk (placeObjects base objs)
          (objs ++ [emptyLinkObject]) =
        linkOk (placeObjects base objs) objs := by
    unfold linkOk
    rw [linkOkFrom_append,
      linkOkFrom_append_empty_left (by simp)]
    simp [linkOkFrom, emptyLinkObject]
  rw [hok]
  congr 2
  apply List.map_congr_left
  intro p hp
  apply linkedSection_append_empty
  have hb := mem_placeObjectsFrom_obj_bound hp
  simpa [placeObjects] using hb.2


/-- Symbolic assembly items: a literal word, a
    label definition, or a reference the assembler
    cannot resolve inside the object and therefore
    records as a relocation. -/
inductive AsmItem where
  | word (w : Int)
  | label (name : Nat) (binding : ObjBinding)
  | absRef (name : Nat) (addend : Int)
  | pcRef (name : Nat) (addend : Int)
  deriving DecidableEq, Repr

def asmItemSize : AsmItem → Nat
  | .label _ _ => 0
  | _ => 1

/-- Size of an assembly fragment in words: labels
    occupy no space, everything else one word. -/
def asmSize (items : List AsmItem) : Nat :=
  (items.map asmItemSize).sum

theorem asmSize_nil : asmSize [] = 0 := rfl

theorem asmSize_cons (x : AsmItem)
    (items : List AsmItem) :
    asmSize (x :: items) =
      asmItemSize x + asmSize items := rfl

theorem asmSize_append (items1 items2 : List AsmItem) :
    asmSize (items1 ++ items2) =
      asmSize items1 + asmSize items2 := by
  unfold asmSize
  rw [List.map_append, List.sum_append]

/-- Assembled contents: literal words as written,
    reference slots as zero placeholders for the
    linker to patch, labels contributing nothing. -/
def asmWords : List AsmItem → List Int
  | [] => []
  | .word w :: items => w :: asmWords items
  | .label _ _ :: items => asmWords items
  | .absRef _ _ :: items => 0 :: asmWords items
  | .pcRef _ _ :: items => 0 :: asmWords items

theorem asmWords_length (items : List AsmItem) :
    (asmWords items).length = asmSize items := by
  induction items with
  | nil => rfl
  | cons x items ih =>
    cases x <;> simp [asmWords, asmSize_cons,
      asmItemSize, ih] <;> omega

theorem asmWords_append (items1 items2 : List AsmItem) :
    asmWords (items1 ++ items2) =
      asmWords items1 ++ asmWords items2 := by
  induction items1 with
  | nil => rfl
  | cons x items ih =>
    cases x <;> simp [asmWords, ih]

/-- Label definitions with their offsets, from a
    starting offset. -/
def asmLabelsFrom (offset : Nat) :
    List AsmItem → List ObjSymbol
  | [] => []
  | .label name binding :: items =>
      ⟨name, binding, some 0, offset, 0⟩ ::
        asmLabelsFrom offset items
  | x :: items =>
      asmLabelsFrom (offset + asmItemSize x) items

theorem asmLabelsFrom_append (offset : Nat)
    (items1 items2 : List AsmItem) :
    asmLabelsFrom offset (items1 ++ items2) =
      asmLabelsFrom offset items1 ++
        asmLabelsFrom (offset + asmSize items1) items2 := by
  induction items1 generalizing offset with
  | nil => simp [asmLabelsFrom, asmSize]
  | cons x items ih =>
    cases x with
    | label name binding =>
      simp only [List.cons_append, asmLabelsFrom,
        asmSize_cons, asmItemSize, Nat.zero_add,
        List.cons_append]
      rw [ih]
    | word w =>
      simp only [List.cons_append, asmLabelsFrom,
        asmSize_cons, asmItemSize]
      have harg : offset + 1 + asmSize items =
          offset + (1 + asmSize items) := by omega
      rw [ih, harg]
    | absRef name addend =>
      simp only [List.cons_append, asmLabelsFrom,
        asmSize_cons, asmItemSize]
      have harg : offset + 1 + asmSize items =
          offset + (1 + asmSize items) := by omega
      rw [ih, harg]
    | pcRef name addend =>
      simp only [List.cons_append, asmLabelsFrom,
        asmSize_cons, asmItemSize]
      have harg : offset + 1 + asmSize items =
          offset + (1 + asmSize items) := by omega
      rw [ih, harg]

/-- Names referenced by an assembly fragment, in
    order, duplicates kept. -/
def asmRefNames : List AsmItem → List Nat
  | [] => []
  | .absRef name _ :: items => name :: asmRefNames items
  | .pcRef name _ :: items => name :: asmRefNames items
  | _ :: items => asmRefNames items

theorem asmRefNames_append
    (items1 items2 : List AsmItem) :
    asmRefNames (items1 ++ items2) =
      asmRefNames items1 ++ asmRefNames items2 := by
  induction items1 with
  | nil => rfl
  | cons x items ih =>
    cases x <;> simp [asmRefNames, ih]

/-- Duplicate-free list, first occurrence kept. -/
def dedupNat : List Nat → List Nat
  | [] => []
  | x :: xs =>
      if x ∈ dedupNat xs then dedupNat xs
      else x :: dedupNat xs

theorem mem_dedupNat {x : Nat} {xs : List Nat} :
    x ∈ dedupNat xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [dedupNat]
  | cons y ys ih =>
    unfold dedupNat
    split
    · rename_i h
      constructor
      · intro hx
        exact List.mem_cons_of_mem y (ih.mp hx)
      · intro hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact h
        · exact ih.mpr hx
    · rename_i h
      simp only [List.mem_cons]
      constructor
      · rintro (rfl | hx)
        · exact Or.inl rfl
        · exact Or.inr (ih.mp hx)
      · rintro (rfl | hx)
        · exact Or.inl rfl
        · exact Or.inr (ih.mpr hx)

theorem dedupNat_nodup (xs : List Nat) :
    (dedupNat xs).Nodup := by
  induction xs with
  | nil => simp [dedupNat]
  | cons x xs ih =>
    unfold dedupNat
    split
    · exact ih
    · rename_i h
      exact List.nodup_cons.mpr ⟨h, ih⟩

/-- Index of a name in a symbol-name list; the
    length of the list when absent. -/
def nameIndex : List Nat → Nat → Nat
  | [], _ => 0
  | x :: xs, name =>
      if x = name then 0 else nameIndex xs name + 1

theorem nameIndex_lt_of_mem {names : List Nat}
    {name : Nat} (h : name ∈ names) :
    nameIndex names name < names.length := by
  induction names with
  | nil => simp at h
  | cons x xs ih =>
    unfold nameIndex
    split
    · simp
    · rename_i hne
      have hx : name ∈ xs := by
        rcases List.mem_cons.mp h with hhead | hx
        · exact absurd hhead.symm hne
        · exact hx
      have := ih hx
      simp only [List.length_cons]
      omega

theorem get?_nameIndex_of_mem {names : List Nat}
    {name : Nat} (h : name ∈ names) :
    names[nameIndex names name]? = some name := by
  induction names with
  | nil => simp at h
  | cons x xs ih =>
    unfold nameIndex
    split
    · rename_i hEq
      simp [hEq]
    · rename_i hne
      have hx : name ∈ xs := by
        rcases List.mem_cons.mp h with hhead | hx
        · exact absurd hhead.symm hne
        · exact hx
      simp only [List.getElem?_cons_succ]
      exact ih hx

/-- Names that get an undefined global entry:
    referenced names no label defines. -/
def asmUndefinedNames (items : List AsmItem) :
    List Nat :=
  dedupNat (asmRefNames items |>.filter (fun name =>
    decide (name ∉ (asmLabelsFrom 0 items).map
      ObjSymbol.name)))

/-- Every symbol-table name of the assembled
    object, in table order: labels first, then
    undefined referenced names. -/
def asmSymbolNames (items : List AsmItem) :
    List Nat :=
  (asmLabelsFrom 0 items).map ObjSymbol.name ++
    asmUndefinedNames items

theorem mem_asmSymbolNames_of_ref
    {items : List AsmItem} {name : Nat}
    (h : name ∈ asmRefNames items) :
    name ∈ asmSymbolNames items := by
  unfold asmSymbolNames
  by_cases hlabel :
      name ∈ (asmLabelsFrom 0 items).map ObjSymbol.name
  · exact List.mem_append_left _ hlabel
  · apply List.mem_append_right
    unfold asmUndefinedNames
    rw [mem_dedupNat]
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨h, hlabel⟩

/-- Relocation entries for the references in a
    fragment, from a starting offset, naming
    symbols by index into `names`. -/
def asmRelocsFrom (offset : Nat) (names : List Nat) :
    List AsmItem → List ObjReloc
  | [] => []
  | .absRef name addend :: items =>
      ⟨0, offset, nameIndex names name, .abs, addend⟩ ::
        asmRelocsFrom (offset + 1) names items
  | .pcRef name addend :: items =>
      ⟨0, offset, nameIndex names name, .pc, addend⟩ ::
        asmRelocsFrom (offset + 1) names items
  | .label _ _ :: items =>
      asmRelocsFrom offset names items
  | .word _ :: items =>
      asmRelocsFrom (offset + 1) names items

theorem asmRelocsFrom_append (offset : Nat)
    (names : List Nat)
    (items1 items2 : List AsmItem) :
    asmRelocsFrom offset names (items1 ++ items2) =
      asmRelocsFrom offset names items1 ++
        asmRelocsFrom (offset + asmSize items1)
          names items2 := by
  induction items1 generalizing offset with
  | nil => simp [asmRelocsFrom, asmSize]
  | cons x items ih =>
    cases x with
    | label name binding =>
      simp only [List.cons_append, asmRelocsFrom,
        asmSize_cons, asmItemSize, Nat.zero_add]
      exact ih _
    | word w =>
      simp only [List.cons_append, asmRelocsFrom,
        asmSize_cons, asmItemSize, List.cons_append]
      have harg : offset + 1 + asmSize items =
          offset + (1 + asmSize items) := by omega
      rw [ih, harg]
    | absRef name addend =>
      simp only [List.cons_append, asmRelocsFrom,
        asmSize_cons, asmItemSize, List.cons_append]
      have harg : offset + 1 + asmSize items =
          offset + (1 + asmSize items) := by omega
      rw [ih, harg]
    | pcRef name addend =>
      simp only [List.cons_append, asmRelocsFrom,
        asmSize_cons, asmItemSize, List.cons_append]
      have harg : offset + 1 + asmSize items =
          offset + (1 + asmSize items) := by omega
      rw [ih, harg]

/-- Assemble a fragment into a relocatable
    object: one text section, label definitions
    plus undefined globals for unresolved
    references, one relocation per reference. -/
def assemble (items : List AsmItem) : LinkObject where
  sections := [⟨.text, 1, asmWords items⟩]
  symbols := asmLabelsFrom 0 items ++
    (asmUndefinedNames items).map
      (fun name => ⟨name, .global, none, 0, 0⟩)
  relocs := asmRelocsFrom 0 (asmSymbolNames items) items

theorem assemble_sections (items : List AsmItem) :
    (assemble items).sections =
      [⟨.text, 1, asmWords items⟩] :=
  rfl

theorem assemble_symbols_names (items : List AsmItem) :
    (assemble items).symbols.map ObjSymbol.name =
      asmSymbolNames items := by
  simp [assemble, asmSymbolNames, Function.comp_def]

/-- A label in the fragment is a definition in
    the assembled symbol table, at the offset of
    everything before it. -/
theorem assemble_label_mem
    {pre post : List AsmItem} {name : Nat}
    {binding : ObjBinding} :
    ⟨name, binding, some 0, asmSize pre, 0⟩ ∈
      (assemble (pre ++ .label name binding :: post)).symbols := by
  unfold assemble
  apply List.mem_append_left
  have h := asmLabelsFrom_append 0 pre
    (.label name binding :: post)
  rw [h]
  apply List.mem_append_right
  simp [asmLabelsFrom]

/-- A reference in the fragment is a relocation
    in the assembled object, at the offset of
    everything before it, naming its symbol by
    table index. -/
theorem assemble_absRef_mem
    {pre post : List AsmItem} {name : Nat}
    {addend : Int} :
    ⟨0, asmSize pre,
      nameIndex (asmSymbolNames
        (pre ++ .absRef name addend :: post)) name,
      .abs, addend⟩ ∈
      (assemble (pre ++ .absRef name addend :: post)).relocs := by
  unfold assemble
  have h := asmRelocsFrom_append 0
    (asmSymbolNames (pre ++ .absRef name addend :: post))
    pre (.absRef name addend :: post)
  rw [h]
  apply List.mem_append_right
  simp [asmRelocsFrom]

theorem assemble_pcRef_mem
    {pre post : List AsmItem} {name : Nat}
    {addend : Int} :
    ⟨0, asmSize pre,
      nameIndex (asmSymbolNames
        (pre ++ .pcRef name addend :: post)) name,
      .pc, addend⟩ ∈
      (assemble (pre ++ .pcRef name addend :: post)).relocs := by
  unfold assemble
  have h := asmRelocsFrom_append 0
    (asmSymbolNames (pre ++ .pcRef name addend :: post))
    pre (.pcRef name addend :: post)
  rw [h]
  apply List.mem_append_right
  simp [asmRelocsFrom]

/-- The symbol index a reference relocation
    carries really names the referenced symbol in
    the assembled table. -/
theorem assemble_ref_symbol_name
    {items : List AsmItem} {name : Nat}
    (h : name ∈ asmRefNames items) :
    ∃ sym, (assemble items).symbols[
        nameIndex (asmSymbolNames items) name]? =
        some sym ∧ sym.name = name := by
  have hmem := mem_asmSymbolNames_of_ref h
  have hget := get?_nameIndex_of_mem hmem
  have hlen : nameIndex (asmSymbolNames items) name <
      (assemble items).symbols.length := by
    have h1 := nameIndex_lt_of_mem hmem
    have h2 : (assemble items).symbols.length =
        (asmSymbolNames items).length := by
      have := assemble_symbols_names items
      rw [← List.length_map, this]
    omega
  refine ⟨(assemble items).symbols[
      nameIndex (asmSymbolNames items) name]'hlen,
    List.getElem?_eq_getElem hlen, ?_⟩
  have hmap : ((assemble items).symbols.map
      ObjSymbol.name)[
        nameIndex (asmSymbolNames items) name]? =
      some ((assemble items).symbols[
        nameIndex (asmSymbolNames items) name]'hlen).name := by
    rw [List.getElem?_map, List.getElem?_eq_getElem hlen]
    rfl
  rw [assemble_symbols_names] at hmap
  rw [hget] at hmap
  exact Option.some.inj hmap.symm

/-- Layout of a single assembled object: one text
    section at the base itself. -/
theorem placeObjects_assemble (base : Nat)
    (items : List AsmItem) :
    placeObjects base [assemble items] =
      [⟨0, 0, base, .text, 1, asmWords items⟩] := by
  unfold placeObjects placeObjectsFrom
    placeSectionsFrom assemble
  simp [placeSectionsFrom, placeObjectsFrom,
    alignUp_eq_of_dvd (Nat.one_dvd base)]

/-- A label's linked address in a singleton link
    is the base plus its offset in the fragment. -/
theorem assemble_label_address
    {base : Nat} {pre post : List AsmItem}
    {name : Nat} {binding : ObjBinding} :
    symbolAddress
        (placeObjects base
          [assemble (pre ++ .label name binding :: post)])
        0 ⟨name, binding, some 0, asmSize pre, 0⟩ =
      some (base + asmSize pre) := by
  rw [placeObjects_assemble]
  simp [symbolAddress, placedAt]


/-- An object is well-formed when every defined
    symbol points inside a real section and every
    relocation names a real section, offset and
    symbol index.  Resolution is separate: a
    well-formed object can still fail to link
    against the wrong companions. -/
def LinkObjectWellFormed (o : LinkObject) : Prop :=
  (∀ s ∈ o.symbols, ∀ sec, s.sec = some sec →
    ∃ secObj, o.sections[sec]? = some secObj ∧
      s.offset ≤ secObj.words.length) ∧
  (∀ r ∈ o.relocs,
    r.symbol < o.symbols.length ∧
    ∃ secObj, o.sections[r.sec]? = some secObj ∧
      r.offset < secObj.words.length)

theorem mem_asmLabelsFrom
    {offset : Nat} {items : List AsmItem}
    {s : ObjSymbol}
    (h : s ∈ asmLabelsFrom offset items) :
    s.sec = some 0 ∧ offset ≤ s.offset ∧
      s.offset ≤ offset + asmSize items := by
  induction items generalizing offset with
  | nil => simp [asmLabelsFrom] at h
  | cons x items ih =>
    cases x with
    | label name binding =>
      simp only [asmLabelsFrom, List.mem_cons] at h
      rcases h with rfl | h
      · simp [asmSize_cons, asmItemSize]
      · obtain ⟨h1, h2, h3⟩ := ih h
        refine ⟨h1, h2, ?_⟩
        simp only [asmSize_cons, asmItemSize,
          Nat.zero_add]
        exact h3
    | word w =>
      simp only [asmLabelsFrom, asmItemSize] at h
      obtain ⟨h1, h2, h3⟩ := ih h
      refine ⟨h1, by omega, ?_⟩
      simp only [asmSize_cons, asmItemSize]
      omega
    | absRef name addend =>
      simp only [asmLabelsFrom, asmItemSize] at h
      obtain ⟨h1, h2, h3⟩ := ih h
      refine ⟨h1, by omega, ?_⟩
      simp only [asmSize_cons, asmItemSize]
      omega
    | pcRef name addend =>
      simp only [asmLabelsFrom, asmItemSize] at h
      obtain ⟨h1, h2, h3⟩ := ih h
      refine ⟨h1, by omega, ?_⟩
      simp only [asmSize_cons, asmItemSize]
      omega

theorem mem_asmRelocsFrom
    {offset : Nat} {names : List Nat}
    {items : List AsmItem} {r : ObjReloc}
    (h : r ∈ asmRelocsFrom offset names items) :
    r.sec = 0 ∧ offset ≤ r.offset ∧
      r.offset < offset + asmSize items ∧
      ∃ name ∈ asmRefNames items,
        r.symbol = nameIndex names name := by
  induction items generalizing offset with
  | nil => simp [asmRelocsFrom] at h
  | cons x items ih =>
    cases x with
    | label name binding =>
      simp only [asmRelocsFrom] at h
      obtain ⟨h1, h2, h3, name', hn, hs⟩ := ih h
      refine ⟨h1, h2, ?_, name', ?_, hs⟩
      · simp only [asmSize_cons, asmItemSize,
          Nat.zero_add]
        exact h3
      · simp only [asmRefNames]
        exact hn
    | word w =>
      simp only [asmRelocsFrom] at h
      obtain ⟨h1, h2, h3, name', hn, hs⟩ := ih h
      refine ⟨h1, by omega, ?_, name', ?_, hs⟩
      · simp only [asmSize_cons, asmItemSize]
        omega
      · simp only [asmRefNames]
        exact hn
    | absRef name addend =>
      simp only [asmRelocsFrom, List.mem_cons] at h
      rcases h with rfl | h
      · refine ⟨rfl, Nat.le_refl offset, ?_, name,
          ?_, rfl⟩
        · simp only [asmSize_cons, asmItemSize]
          omega
        · simp [asmRefNames]
      · obtain ⟨h1, h2, h3, name', hn, hs⟩ := ih h
        refine ⟨h1, by omega, ?_, name', ?_, hs⟩
        · simp only [asmSize_cons, asmItemSize]
          omega
        · simp only [asmRefNames, List.mem_cons]
          exact Or.inr hn
    | pcRef name addend =>
      simp only [asmRelocsFrom, List.mem_cons] at h
      rcases h with rfl | h
      · refine ⟨rfl, Nat.le_refl offset, ?_, name,
          ?_, rfl⟩
        · simp only [asmSize_cons, asmItemSize]
          omega
        · simp [asmRefNames]
      · obtain ⟨h1, h2, h3, name', hn, hs⟩ := ih h
        refine ⟨h1, by omega, ?_, name', ?_, hs⟩
        · simp only [asmSize_cons, asmItemSize]
          omega
        · simp only [asmRefNames, List.mem_cons]
          exact Or.inr hn

/-- The assembler only produces well-formed
    objects: labels point inside the text
    section, relocations name real offsets and
    real symbol indices. -/
theorem assemble_wellFormed (items : List AsmItem) :
    LinkObjectWellFormed (assemble items) := by
  constructor
  · intro s hs sec hsec
    unfold assemble at hs
    simp only [List.mem_append, List.mem_map] at hs
    rcases hs with hs | ⟨name, -, rfl⟩
    · obtain ⟨hsec', -, hoff⟩ := mem_asmLabelsFrom hs
      rw [hsec'] at hsec
      simp only [Option.some.injEq] at hsec
      subst hsec
      refine ⟨⟨.text, 1, asmWords items⟩, rfl, ?_⟩
      simp only [asmWords_length]
      simpa using hoff
    · simp at hsec
  · intro r hr
    obtain ⟨hsec, -, hoff, name, hn, hsym⟩ :=
      mem_asmRelocsFrom hr
    constructor
    · rw [hsym]
      have h1 := nameIndex_lt_of_mem
        (mem_asmSymbolNames_of_ref hn)
      have h2 : (assemble items).symbols.length =
          (asmSymbolNames items).length := by
        have hnames := assemble_symbols_names items
        rw [← List.length_map, hnames]
      omega
    · refine ⟨⟨.text, 1, asmWords items⟩, ?_, ?_⟩
      · simp [assemble, hsec]
      · simp only [asmWords_length]
        simpa using hoff

/-- Well-formed objects whose relocations all
    resolve link successfully: the checker's
    conditions are exactly bounds plus
    resolution. -/
theorem linkOk_of_wellFormed_resolves
    {placed : List PlacedSection}
    {objs : List LinkObject}
    (h : ∀ oi o, objs[oi]? = some o →
      LinkObjectWellFormed o ∧
      ∀ r ∈ o.relocs, ∃ v,
        relocTarget placed objs oi r = some v) :
    linkOk placed objs = true := by
  unfold linkOk
  apply linkOkFrom_iff.mpr
  intro oi o ho r hr
  obtain ⟨hwf, hres⟩ := h oi o ho
  obtain ⟨-, secObj, hsec, hoff⟩ := hwf.2 r hr
  obtain ⟨v, hv⟩ := hres r hr
  simp [relocOk, ho, hsec, hoff, hv]


/-- Assembled-then-linked slot: a relocation of
    an assembled object patches its slot in the
    linked image to the relocation target value,
    at the object's base. -/
theorem assemble_link_slot
    {base : Nat} {items : List AsmItem}
    {image : List PlacedSection}
    {r : ObjReloc} {v : Int}
    (himage : linkImage base [assemble items] =
      some image)
    (hr : r ∈ (assemble items).relocs)
    (hfind : ((assemble items).relocs.filter
        (fun x => x.sec == 0)).find?
        (fun x => x.offset == r.offset) = some r)
    (htarget : relocTarget
      (placeObjects base [assemble items])
      [assemble items] 0 r = some v) :
    ∃ q ∈ image, q.base = base ∧
      q.words[r.offset]? = some v := by
  obtain ⟨hsec, -, hoff, -⟩ := mem_asmRelocsFrom hr
  have hw : (asmWords items)[r.offset]? =
      some ((asmWords items)[r.offset]'(by
        rw [asmWords_length]
        simpa using hoff)) :=
    List.getElem?_eq_getElem _
  obtain ⟨q, hq, -, -, hbase, hslot⟩ :=
    linkImage_reloc_slot himage
      (p := ⟨0, 0, base, .text, 1, asmWords items⟩)
      (o := assemble items) (r := r) (v := v)
      (by rw [placeObjects_assemble]; simp)
      rfl hsec hfind htarget hw
  exact ⟨q, hq, hbase, hslot⟩

/-- Concrete two-object link: the first object
    defines name 7 at its base (100) holding 42;
    the second references it absolutely and
    PC-relative from base 101, so its slots patch
    to 100 and to 100 - 102 = -2. -/
theorem linkImage_example :
    linkImage 100
        [assemble [.label 7 .global, .word 42],
         assemble [.absRef 7 0, .pcRef 7 0]] =
      some [⟨0, 0, 100, .text, 1, [42]⟩,
        ⟨1, 0, 101, .text, 1, [100, -2]⟩] := by
  decide

/-- Duplicate strong definitions refuse the link,
    concretely. -/
theorem linkImage_duplicate_example :
    linkImage 100
        [assemble [.label 7 .global, .word 1],
         assemble [.label 7 .global, .word 2],
         assemble [.absRef 7 0]] = none := by
  decide

/-- A missing global refuses the link,
    concretely. -/
theorem linkImage_missing_example :
    linkImage 100 [assemble [.absRef 7 0]] = none := by
  decide

/-- An undefined weak reference patches to zero
    instead of refusing, concretely. -/
theorem linkImage_weak_missing_example :
    linkImage 100
        [⟨[⟨.text, 1, [0]⟩],
          [⟨7, .weak, none, 0, 0⟩],
          [⟨0, 0, 0, .abs, 5⟩]⟩] =
      some [⟨0, 0, 100, .text, 1, [5]⟩] := by
  decide

/-- A weak definition yields to a strong one,
    concretely: name 7 is defined weakly in the
    first object and strongly in the second, and
    the reference patches to the strong address. -/
theorem linkImage_weak_yields_example :
    linkImage 100
        [assemble [.label 7 .weak, .word 1],
         assemble [.label 7 .global, .word 2],
         assemble [.absRef 7 0]] =
      some [⟨0, 0, 100, .text, 1, [1]⟩,
        ⟨1, 0, 101, .text, 1, [2]⟩,
        ⟨2, 0, 102, .text, 1, [101]⟩] := by
  decide



/- ── Interleaving / scheduling core ──
   The spawn/join core above is structured
   fork-join generation only: the child runs to
   completion inside `spawnJoin`, so the parent
   continuation never interleaves with the child.
   This section adds that missing layer: an
   interleaving (shuffle) of two concurrent
   traces, execution under an explicit schedule,
   a round-robin schedule, and the memory effect
   of an interleaved trace.  Primary sources for
   the shape: Lamport, "How to Make a
   Multiprocessor Computer That Correctly
   Executes Multiprocess Programs", IEEE
   Transactions on Computers 28(9), 1979, for
   sequential consistency as one sequential order
   in which each thread's operations appear in
   program order — the shuffle below is exactly
   that order for two traces; Hoare,
   "Communicating Sequential Processes", CACM
   21(8), 1978, for interleaving as the
   composition of concurrent processes; and
   Blumofe & Leiserson, "Scheduling
   Multithreaded Computations by Work Stealing",
   JACM 46(5), 1999 (already cited above), for
   the fork-join shape in which a spawn enables
   both the child and the parent continuation
   and the join waits for the child.  Round-robin
   here is the classical fair policy in miniature:
   turns alternate, so neither thread is offered
   more turns than the other.  The rules below
   are written in this file's own style; no code
   is taken from those works.

   Model.  `Interleave xs ys zs` says `zs` is a
   shuffle of the two traces: each step emits the
   head of one trace, so each trace's internal
   order is preserved exactly.  `schedMerge`
   executes a schedule (a list of thread choices,
   `true` for the left trace) against two traces,
   skipping a choice that names an exhausted
   trace; a schedule offering each trace at least
   as many turns as its length is complete, and
   every interleaving arises from a complete
   schedule with exact turn counts — schedules
   and shuffles are the same thing, stated both
   ways.  `rrSched n` offers `n` alternating
   turns to each side.  `concMemRun` folds a
   trace over memory: surface writes (plain,
   release, acq-rel RMW, initial) update their
   location with the recorded value; reads,
   fences and spawn/join markers leave memory
   unchanged, their ordering force living in the
   graph layer as before.

   What is proved: an interleaving has the summed
   length, contains exactly the two traces'
   entries with summed multiplicities, and has
   each trace as a sublist, so program order
   within a thread survives every schedule; both
   sequential orders are interleavings; a
   complete schedule's merge is an interleaving
   and every interleaving comes from a schedule;
   round-robin with enough turns completes both
   traces and offers equal turns; projecting an
   interleaving onto one thread id recovers that
   thread's trace when the traces carry distinct
   ids; memory after a trace depends only on
   locations the trace writes (frame), a write
   commutes past a trace that never writes its
   location, and when the two traces write
   disjoint locations every interleaving ends in
   the sequential memory — schedule independence
   for the parent-continuation/child pair, not
   just for the action lists of the
   thread-semantics core; the disjointness
   hypothesis is load-bearing, since two writes
   to one location end in different memories
   under the two orders; and a spawn-parallel
   package: given a child run and a parent
   continuation run with disjoint write
   locations, interleavings exist, every one of
   them ends in the same memory, no entry is
   relaxed or SC, and the spawn marker heads and
   the join marker ends the combined trace, so
   nothing of either side escapes the
   spawn/join bracket.

   Honest scope.  Two traces only: there is no
   n-thread scheduler, no dynamic thread
   creation during an interleaving (a nested
   `spawnJoin` inside a trace is already
   sequentialised by generation), no blocking,
   locks, channels or work stealing, and no
   fairness for infinite executions — the traces
   are finite, so fairness is equal offered
   turns and completion, not a liveness claim
   about a running system.  Read values are the
   values recorded in the traces: this layer
   does not generate `rf`/`mo` from an
   interleaving, does not show every consistent
   candidate execution arises from one, and the
   memory fold is sequentially consistent by
   construction, so weak-memory behaviour is
   still judged only by the graph layer above.
   Register files are not interleaved: each
   side's run was generated from its own
   registers, and a read observing a value the
   other side wrote must already be recorded in
   its trace.  No claim is made that the real
   runtime scheduler is round-robin or that the
   compiler emits this shape. -/

/-- An interleaving (shuffle) of two concurrent
    traces: each step emits the head of one
    trace, preserving each trace's order. -/
inductive Interleave :
    List ConcAccess → List ConcAccess →
      List ConcAccess → Prop where
  | nil : Interleave [] [] []
  | left {a : ConcAccess}
      {xs ys zs : List ConcAccess} :
      Interleave xs ys zs →
      Interleave (a :: xs) ys (a :: zs)
  | right {b : ConcAccess}
      {xs ys zs : List ConcAccess} :
      Interleave xs ys zs →
      Interleave xs (b :: ys) (b :: zs)

/-- The empty trace interleaves with any trace
    as itself. -/
theorem interleave_nil_left
    (ys : List ConcAccess) :
    Interleave [] ys ys := by
  induction ys with
  | nil => exact Interleave.nil
  | cons b ys ih => exact Interleave.right ih

/-- Any trace interleaves with the empty trace
    as itself. -/
theorem interleave_nil_right
    (xs : List ConcAccess) :
    Interleave xs [] xs := by
  induction xs with
  | nil => exact Interleave.nil
  | cons a xs ih => exact Interleave.left ih

/-- Sequential order is an interleaving: running
    the left trace to completion first is one
    schedule among many. -/
theorem interleave_sequential_left
    (xs ys : List ConcAccess) :
    Interleave xs ys (xs ++ ys) := by
  induction xs with
  | nil =>
      simpa using interleave_nil_left ys
  | cons a xs ih =>
      exact Interleave.left ih

/-- The other sequential order is an
    interleaving too. -/
theorem interleave_sequential_right
    (xs ys : List ConcAccess) :
    Interleave xs ys (ys ++ xs) := by
  induction ys with
  | nil =>
      simpa using interleave_nil_right xs
  | cons b ys ih =>
      exact Interleave.right ih

/-- An interleaving emits every entry of both
    traces exactly once: lengths add. -/
theorem interleave_length
    {xs ys zs : List ConcAccess}
    (h : Interleave xs ys zs) :
    zs.length = xs.length + ys.length := by
  induction h with
  | nil => rfl
  | left _ ih => simp [ih]; omega
  | right _ ih => simp [ih]; omega

/-- Membership in an interleaving is membership
    in one of the two traces: nothing is created
    or lost by scheduling. -/
theorem interleave_mem_iff
    {xs ys zs : List ConcAccess}
    (h : Interleave xs ys zs) (a : ConcAccess) :
    a ∈ zs ↔ a ∈ xs ∨ a ∈ ys := by
  induction h with
  | nil => simp
  | left _ ih =>
      simp only [List.mem_cons, ih, or_assoc]
  | right _ ih =>
      simp only [List.mem_cons, ih]
      constructor <;> intro h <;>
        rcases h with h | h | h <;> simp [h]

/-- Multiplicities add: scheduling neither
    duplicates nor drops an entry. -/
theorem interleave_count
    {xs ys zs : List ConcAccess}
    (h : Interleave xs ys zs) (a : ConcAccess) :
    zs.count a = xs.count a + ys.count a := by
  induction h with
  | nil => rfl
  | left _ ih =>
      simp only [List.count_cons, ih]
      omega
  | right _ ih =>
      simp only [List.count_cons, ih]
      omega

/-- The left trace is a sublist of every
    interleaving: its program order survives
    every schedule. -/
theorem interleave_sublist_left
    {xs ys zs : List ConcAccess}
    (h : Interleave xs ys zs) :
    List.Sublist xs zs := by
  induction h with
  | nil => exact List.Sublist.refl []
  | left _ ih => exact List.Sublist.cons_cons _ ih
  | right _ ih => exact List.Sublist.cons _ ih

/-- The right trace is a sublist of every
    interleaving too. -/
theorem interleave_sublist_right
    {xs ys zs : List ConcAccess}
    (h : Interleave xs ys zs) :
    List.Sublist ys zs := by
  induction h with
  | nil => exact List.Sublist.refl []
  | left _ ih => exact List.Sublist.cons _ ih
  | right _ ih => exact List.Sublist.cons_cons _ ih

/-- Projecting an interleaving onto the left
    thread id recovers the left trace, when the
    two traces carry distinct thread ids: a
    scheduler cannot reorder or hide a thread's
    own accesses. -/
theorem interleave_filter_left
    {xs ys zs : List ConcAccess} {t1 t2 : Nat}
    (h : Interleave xs ys zs)
    (hx : ∀ a ∈ xs, concTid a = t1)
    (hy : ∀ b ∈ ys, concTid b = t2)
    (hne : t1 ≠ t2) :
    zs.filter (fun a => concTid a == t1) = xs := by
  induction h with
  | nil => rfl
  | left h ih =>
      rename_i a xs ys zs
      have ha : concTid a = t1 :=
        hx a (by simp)
      have hx' : ∀ x ∈ xs, concTid x = t1 :=
        fun x hxm => hx x (List.mem_cons_of_mem a hxm)
      simp [List.filter_cons, ha, ih hx' hy]
  | right h ih =>
      rename_i b xs ys zs
      have hb : concTid b = t2 :=
        hy b (by simp)
      have hy' : ∀ y ∈ ys, concTid y = t2 :=
        fun y hym => hy y (List.mem_cons_of_mem b hym)
      have hbt : (concTid b == t1) = false := by
        rw [hb]
        simp [Ne.symm hne]
      simp [List.filter_cons, hbt, ih hx hy']

/-- Projecting onto the right thread id recovers
    the right trace, symmetrically. -/
theorem interleave_filter_right
    {xs ys zs : List ConcAccess} {t1 t2 : Nat}
    (h : Interleave xs ys zs)
    (hx : ∀ a ∈ xs, concTid a = t1)
    (hy : ∀ b ∈ ys, concTid b = t2)
    (hne : t1 ≠ t2) :
    zs.filter (fun a => concTid a == t2) = ys := by
  induction h with
  | nil => rfl
  | left h ih =>
      rename_i a xs ys zs
      have ha : concTid a = t1 :=
        hx a (by simp)
      have hx' : ∀ x ∈ xs, concTid x = t1 :=
        fun x hxm => hx x (List.mem_cons_of_mem a hxm)
      have hat : (concTid a == t2) = false := by
        rw [ha]
        simp [hne]
      simp [List.filter_cons, hat, ih hx' hy]
  | right h ih =>
      rename_i b xs ys zs
      have hb : concTid b = t2 :=
        hy b (by simp)
      have hy' : ∀ y ∈ ys, concTid y = t2 :=
        fun y hym => hy y (List.mem_cons_of_mem b hym)
      simp [List.filter_cons, hb, ih hx hy']

/-- Execution under an explicit schedule: `true`
    steps the left trace, `false` the right.  A
    schedule that names an exhausted trace
    skips, as in the thread-semantics core. -/
def schedMerge : List Bool → List ConcAccess →
    List ConcAccess → List ConcAccess
  | [], _, _ => []
  | true :: sched, a :: xs, ys =>
      a :: schedMerge sched xs ys
  | true :: sched, [], ys =>
      schedMerge sched [] ys
  | false :: sched, xs, b :: ys =>
      b :: schedMerge sched xs ys
  | false :: sched, xs, [] =>
      schedMerge sched xs []

/-- A complete schedule — at least as many turns
    for each trace as its length — merges the two
    traces into an interleaving of them: both
    run to completion, in order. -/
theorem schedMerge_interleave :
    ∀ (sched : List Bool) (xs ys : List ConcAccess),
      xs.length ≤ sched.count true →
      ys.length ≤ sched.count false →
      Interleave xs ys (schedMerge sched xs ys) := by
  intro sched
  induction sched with
  | nil =>
      intro xs ys hx hy
      simp at hx hy
      subst hx
      subst hy
      exact Interleave.nil
  | cons step sched ih =>
      intro xs ys hx hy
      cases step with
      | true =>
          cases xs with
          | nil =>
              have hy' : ys.length ≤
                  (true :: sched).count false := hy
              simp at hy'
              show Interleave [] ys
                (schedMerge sched [] ys)
              exact ih [] ys (by simp) hy'
          | cons a xs =>
              simp at hx
              have hy' : ys.length ≤ sched.count false := by
                simpa using hy
              show Interleave (a :: xs) ys
                (a :: schedMerge sched xs ys)
              exact Interleave.left
                (ih xs ys (by omega) hy')
      | false =>
          cases ys with
          | nil =>
              have hx' : xs.length ≤
                  (false :: sched).count true := hx
              simp at hx'
              show Interleave xs []
                (schedMerge sched xs [])
              exact ih xs [] hx' (by simp)
          | cons b ys =>
              simp at hy
              have hx' : xs.length ≤ sched.count true := by
                simpa using hx
              show Interleave xs (b :: ys)
                (b :: schedMerge sched xs ys)
              exact Interleave.right
                (ih xs ys hx' (by omega))

/-- Every interleaving arises from a schedule
    with exact turn counts: the scheduler's
    choices and the shuffle are the same data,
    so no interleaving is unschedulable and no
    schedule produces a non-interleaving. -/
theorem interleave_sched
    {xs ys zs : List ConcAccess}
    (h : Interleave xs ys zs) :
    ∃ sched : List Bool,
      sched.count true = xs.length ∧
      sched.count false = ys.length ∧
      schedMerge sched xs ys = zs := by
  induction h with
  | nil => exact ⟨[], rfl, rfl, rfl⟩
  | left _ ih =>
      obtain ⟨sched, ht, hf, hm⟩ := ih
      refine ⟨true :: sched, ?_, ?_, ?_⟩
      · simp [ht]
      · simpa using hf
      · show _ :: schedMerge sched _ _ = _ :: _
        rw [hm]
  | right _ ih =>
      obtain ⟨sched, ht, hf, hm⟩ := ih
      refine ⟨false :: sched, ?_, ?_, ?_⟩
      · simpa using ht
      · simp [hf]
      · show _ :: schedMerge sched _ _ = _ :: _
        rw [hm]

/-- The round-robin schedule: `n` alternating
    turns, left first.  Neither side is offered
    more turns than the other — the classical
    fair policy, in miniature. -/
def rrSched : Nat → List Bool
  | 0 => []
  | n + 1 => true :: false :: rrSched n

/-- Round-robin offers exactly `n` turns to each
    side. -/
theorem rrSched_counts (n : Nat) :
    (rrSched n).count true = n ∧
    (rrSched n).count false = n := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
      constructor <;> simp [rrSched, ih.1, ih.2]

/-- Round-robin with enough turns completes both
    traces: the merge is an interleaving, so
    neither thread starves and neither is
    reordered. -/
theorem rrSched_interleave
    {xs ys : List ConcAccess} {n : Nat}
    (hx : xs.length ≤ n) (hy : ys.length ≤ n) :
    Interleave xs ys (schedMerge (rrSched n) xs ys) := by
  apply schedMerge_interleave
  · rw [(rrSched_counts n).1]; exact hx
  · rw [(rrSched_counts n).2]; exact hy

/-- The location a trace entry writes, when it
    writes one: plain, release and acq-rel RMW
    surface writes and initial writes.  Reads,
    fences and markers write nothing. -/
def concWriteLoc : ConcAccess → Option Nat
  | .surf (.plainWrite _ loc _) => some loc
  | .surf (.releaseWrite _ loc _) => some loc
  | .surf (.acqRelRmw _ loc _) => some loc
  | .surf (.initWrite _ loc) => some loc
  | _ => none

/-- Locations a trace writes, in trace order. -/
def concWriteLocs (t : List ConcAccess) :
    List Nat :=
  t.filterMap concWriteLoc

/-- A location written by a tail is written by
    the whole trace. -/
theorem concWriteLocs_cons_of_mem
    {a : ConcAccess} {t : List ConcAccess}
    {loc : Nat} (h : loc ∈ concWriteLocs t) :
    loc ∈ concWriteLocs (a :: t) := by
  obtain ⟨x, hx, hw⟩ := List.mem_filterMap.mp h
  exact List.mem_filterMap.mpr
    ⟨x, List.mem_cons_of_mem a hx, hw⟩

/-- A location the head writes is written by the
    whole trace. -/
theorem concWriteLocs_cons_of_write
    {a : ConcAccess} {t : List ConcAccess}
    {loc : Nat} (hw : concWriteLoc a = some loc) :
    loc ∈ concWriteLocs (a :: t) :=
  List.mem_filterMap.mpr ⟨a, by simp, hw⟩

/-- One trace entry's effect on memory: a write
    updates its location with the recorded
    value; reads, fences and markers leave
    memory unchanged. -/
def concMemStep (mem : OpMem) : ConcAccess → OpMem
  | .surf (.plainWrite _ loc v) =>
      opUpdate mem loc v
  | .surf (.releaseWrite _ loc v) =>
      opUpdate mem loc v
  | .surf (.acqRelRmw _ loc v) =>
      opUpdate mem loc v
  | .surf (.initWrite _ loc) =>
      opUpdate mem loc 0
  | _ => mem

/-- Memory after running a whole trace. -/
def concMemRun (mem : OpMem) :
    List ConcAccess → OpMem
  | [] => mem
  | a :: t => concMemRun (concMemStep mem a) t

/-- Running concatenated traces is running one
    then the other. -/
theorem concMemRun_append (mem : OpMem)
    (xs ys : List ConcAccess) :
    concMemRun mem (xs ++ ys) =
    concMemRun (concMemRun mem xs) ys := by
  induction xs generalizing mem with
  | nil => rfl
  | cons a xs ih => exact ih _

/-- An entry that writes nothing changes no
    memory. -/
theorem concMemStep_of_no_write
    {a : ConcAccess} {mem : OpMem}
    (h : concWriteLoc a = none) :
    concMemStep mem a = mem := by
  cases a with
  | surf s =>
      cases s <;> simp_all [concWriteLoc, concMemStep]
  | fenceAcquire t => rfl
  | fenceRelease t => rfl
  | fenceAcqRel t => rfl
  | spawn p c => rfl
  | join p c => rfl

/-- A writing entry updates exactly its
    location, with its recorded value. -/
theorem concMemStep_write
    {a : ConcAccess} {loc : Nat}
    (h : concWriteLoc a = some loc) :
    ∃ v, ∀ mem : OpMem,
      concMemStep mem a = opUpdate mem loc v := by
  cases a with
  | surf s =>
      cases s <;>
        simp_all [concWriteLoc, concMemStep] <;>
        exact ⟨_, fun _ => rfl⟩
  | fenceAcquire t => simp [concWriteLoc] at h
  | fenceRelease t => simp [concWriteLoc] at h
  | fenceAcqRel t => simp [concWriteLoc] at h
  | spawn p c => simp [concWriteLoc] at h
  | join p c => simp [concWriteLoc] at h

/-- Frame: a trace changes only locations it
    writes.  Everything else in memory is
    untouched, whatever the trace does. -/
theorem concMemRun_frame {mem : OpMem}
    {t : List ConcAccess} {loc : Nat}
    (h : loc ∉ concWriteLocs t) :
    concMemRun mem t loc = mem loc := by
  induction t generalizing mem with
  | nil => rfl
  | cons a t ih =>
      have hloc : concWriteLoc a ≠ some loc := by
        intro hw
        apply h
        simp [concWriteLocs, hw]
      have ht : loc ∉ concWriteLocs t :=
        fun hm => h (concWriteLocs_cons_of_mem hm)
      show concMemRun (concMemStep mem a) t loc = _
      rw [ih ht]
      cases hw : concWriteLoc a with
      | none => rw [concMemStep_of_no_write hw]
      | some l =>
          obtain ⟨v, hv⟩ := concMemStep_write hw
          rw [hv mem]
          exact opUpdate_ne (fun he => hloc (by rw [hw, he]))

/-- Congruence away from one location: if two
    memories agree everywhere except possibly
    `d`, and a trace never writes `d`, its runs
    agree everywhere except possibly `d` — a
    trace cannot observe a difference in a
    location it does not write through the
    locations it does. -/
theorem concMemRun_congr_except
    {m1 m2 : OpMem} {d : Nat}
    (hagree : ∀ x, x ≠ d → m1 x = m2 x)
    {t : List ConcAccess}
    (hd : d ∉ concWriteLocs t) :
    ∀ x, x ≠ d →
      concMemRun m1 t x = concMemRun m2 t x := by
  induction t generalizing m1 m2 with
  | nil => intro x hx; exact hagree x hx
  | cons a t ih =>
      intro x hx
      have ht : d ∉ concWriteLocs t :=
        fun hm => hd (concWriteLocs_cons_of_mem hm)
      apply ih _ ht x hx
      intro y hy
      cases hw : concWriteLoc a with
      | none =>
          rw [concMemStep_of_no_write hw,
            concMemStep_of_no_write hw]
          exact hagree y hy
      | some l =>
          have hld : l ≠ d := by
            intro he
            apply hd
            rw [← he]
            exact concWriteLocs_cons_of_write hw
          obtain ⟨v, hv⟩ := concMemStep_write hw
          rw [hv m1, hv m2]
          by_cases hyl : y = l
          · subst hyl
            rw [opUpdate_self, opUpdate_self]
          · rw [opUpdate_ne hyl, opUpdate_ne hyl]
            exact hagree y hy

/-- One entry commutes past a whole trace that
    never writes its location: scheduling the
    entry before or after that trace ends in the
    same memory. -/
theorem concMemStep_run_comm
    {a : ConcAccess} {t : List ConcAccess}
    (h : ∀ loc, concWriteLoc a = some loc →
      loc ∉ concWriteLocs t)
    (mem : OpMem) :
    concMemRun (concMemStep mem a) t =
    concMemStep (concMemRun mem t) a := by
  cases hw : concWriteLoc a with
  | none =>
      rw [concMemStep_of_no_write hw,
        concMemStep_of_no_write hw]
  | some loc =>
      obtain ⟨v, hv⟩ := concMemStep_write hw
      have hloc : loc ∉ concWriteLocs t := h loc hw
      funext x
      by_cases hx : x = loc
      · subst hx
        rw [concMemRun_frame hloc, hv mem,
          opUpdate_self, hv _, opUpdate_self]
      · have hstep :
            concMemStep (concMemRun mem t) a x =
            concMemRun mem t x := by
          rw [hv _]
          exact opUpdate_ne hx
        rw [hstep]
        apply concMemRun_congr_except _ hloc x hx
        intro y hy
        rw [hv mem]
        exact opUpdate_ne hy

/-- Disjoint write locations, the hypothesis
    schedule independence needs. -/
def concDisjointWrites
    (xs ys : List ConcAccess) : Prop :=
  ∀ loc ∈ concWriteLocs xs,
    loc ∉ concWriteLocs ys

/-- Disjointness is symmetric. -/
theorem concDisjointWrites_symm
    {xs ys : List ConcAccess}
    (h : concDisjointWrites xs ys) :
    concDisjointWrites ys xs := by
  intro loc hloc hmem
  exact h loc hmem hloc

/-- Schedule independence for disjoint writers:
    every interleaving of two traces writing
    disjoint locations ends in the sequential
    memory.  The scheduler's choices are
    unobservable — the operational content of
    ownership transfer, now for generated
    concurrent traces. -/
theorem interleave_mem_eq_sequential
    {xs ys zs : List ConcAccess}
    (h : Interleave xs ys zs)
    (hdisj : concDisjointWrites xs ys)
    (mem : OpMem) :
    concMemRun mem zs =
    concMemRun (concMemRun mem xs) ys := by
  induction h generalizing mem with
  | nil => rfl
  | left h ih =>
      rename_i a xs ys zs
      have hdisj' : concDisjointWrites xs ys :=
        fun loc hloc =>
          hdisj loc (concWriteLocs_cons_of_mem hloc)
      show concMemRun (concMemStep mem a) zs = _
      rw [ih hdisj']
      rfl
  | right h ih =>
      rename_i b xs ys zs
      have hdisj' : concDisjointWrites xs ys :=
        fun loc hloc hmem =>
          hdisj loc hloc
            (concWriteLocs_cons_of_mem hmem)
      have hb : ∀ loc, concWriteLoc b = some loc →
          loc ∉ concWriteLocs xs := by
        intro loc hw
        exact concDisjointWrites_symm hdisj loc
          (concWriteLocs_cons_of_write hw)
      show concMemRun (concMemStep mem b) zs = _
      rw [ih hdisj', concMemStep_run_comm hb]
      rfl

/-- Any two schedules of disjoint-writing traces
    agree on final memory. -/
theorem interleave_mem_schedule_independent
    {xs ys zs1 zs2 : List ConcAccess}
    (h1 : Interleave xs ys zs1)
    (h2 : Interleave xs ys zs2)
    (hdisj : concDisjointWrites xs ys)
    (mem : OpMem) :
    concMemRun mem zs1 = concMemRun mem zs2 := by
  rw [interleave_mem_eq_sequential h1 hdisj,
    interleave_mem_eq_sequential h2 hdisj]

/-- The disjointness hypothesis is load-bearing:
    two writes to one location race, and the two
    orders end in different memories.  Scheduling
    is observable exactly where ownership
    discipline forbids sharing. -/
theorem interleave_racy_example :
    Interleave
        [.surf (.plainWrite 0 0 1)]
        [.surf (.plainWrite 1 0 2)]
        [.surf (.plainWrite 0 0 1),
         .surf (.plainWrite 1 0 2)] ∧
    Interleave
        [.surf (.plainWrite 0 0 1)]
        [.surf (.plainWrite 1 0 2)]
        [.surf (.plainWrite 1 0 2),
         .surf (.plainWrite 0 0 1)] ∧
    concMemRun (fun _ => 0)
        [.surf (.plainWrite 0 0 1),
         .surf (.plainWrite 1 0 2)] 0 = 2 ∧
    concMemRun (fun _ => 0)
        [.surf (.plainWrite 1 0 2),
         .surf (.plainWrite 0 0 1)] 0 = 1 := by
  refine ⟨?_, ?_, rfl, rfl⟩
  · exact Interleave.left
      (Interleave.right Interleave.nil)
  · exact Interleave.right
      (Interleave.left Interleave.nil)

/-- Disjoint writers concretely: parent writes
    location 0, child writes location 1, and
    both orders — and so every schedule — end
    with both writes landed. -/
theorem interleave_disjoint_example :
    concDisjointWrites
        [.surf (.plainWrite 0 0 1)]
        [.surf (.plainWrite 1 1 2)] ∧
    concMemRun (fun _ => 0)
        [.surf (.plainWrite 1 1 2),
         .surf (.plainWrite 0 0 1)] 0 = 1 ∧
    concMemRun (fun _ => 0)
        [.surf (.plainWrite 1 1 2),
         .surf (.plainWrite 0 0 1)] 1 = 2 := by
  refine ⟨?_, rfl, rfl⟩
  intro loc hloc
  simp [concWriteLocs, concWriteLoc] at hloc ⊢
  omega

/-- Spawn-parallel package: a child run and a
    parent continuation run, generated
    independently from the same memory, can be
    interleaved under the spawn/join bracket.
    Interleavings exist (either sequential order,
    or round-robin), every interleaving ends in
    the same memory when the two sides write
    disjoint locations, no interleaved entry is
    relaxed or SC, and the spawn marker heads
    and the join marker ends the combined trace,
    so neither side escapes the bracket. -/
theorem spawnPar_interleave_package
    {tid child : Nat} {sChild sParent : ConcStmt}
    {regs regsChild regsParent : OpRegs}
    {mem memChild memParent : OpMem}
    {tChild tParent : List ConcAccess}
    (hchild : ConcRun child sChild regs mem
      tChild regsChild memChild)
    (hparent : ConcRun tid sParent regs mem
      tParent regsParent memParent)
    (hdisj : concDisjointWrites tChild tParent) :
    ∃ zs, Interleave tChild tParent zs ∧
      (∀ zs', Interleave tChild tParent zs' →
        concMemRun mem zs' =
          concMemRun (concMemRun mem tChild) tParent) ∧
      (∀ a ∈ zs, ∀ e, concEv a = some e →
        e.mode ≠ .relaxed ∧ e.mode ≠ .sc) ∧
      (ConcAccess.spawn tid child :: zs ++
        [ConcAccess.join tid child]).head? =
        some (ConcAccess.spawn tid child) ∧
      ∃ pre, ConcAccess.spawn tid child :: zs ++
          [ConcAccess.join tid child] =
        pre ++ [ConcAccess.join tid child] := by
  refine ⟨tChild ++ tParent,
    interleave_sequential_left _ _, ?_, ?_, rfl, ?_⟩
  · intro zs' hz'
    exact interleave_mem_eq_sequential hz' hdisj mem
  · intro a ha e he
    rcases List.mem_append.mp ha with ha | ha
    · exact ⟨(concRun_trace_modes hchild a ha e he).1,
        (concRun_trace_modes hchild a ha e he).2.1⟩
    · exact ⟨(concRun_trace_modes hparent a ha e he).1,
        (concRun_trace_modes hparent a ha e he).2.1⟩
  · exact ⟨ConcAccess.spawn tid child ::
        (tChild ++ tParent), rfl⟩

/-- Round-robin spawn-parallel execution: with
    enough turns, the round-robin merge of a
    child trace and a parent continuation trace
    is an interleaving ending in the sequential
    memory under disjoint writes — a concrete
    fair schedule, not just existence. -/
theorem spawnPar_roundRobin
    {tChild tParent : List ConcAccess} {n : Nat}
    (hdisj : concDisjointWrites tChild tParent)
    (hc : tChild.length ≤ n)
    (hp : tParent.length ≤ n)
    (mem : OpMem) :
    Interleave tChild tParent
        (schedMerge (rrSched n) tChild tParent) ∧
    concMemRun mem
        (schedMerge (rrSched n) tChild tParent) =
      concMemRun (concMemRun mem tChild) tParent := by
  have h := rrSched_interleave hc hp
  exact ⟨h, interleave_mem_eq_sequential h hdisj mem⟩

/- ── Locks core ──
   The interleaving core above schedules two
   traces, but nothing in it can block: every
   entry of both traces eventually runs, so two
   critical sections can still overlap.  This
   section adds locks as trace events over the
   concurrent accesses: a lock event may occur
   only when the lock is free, an unlock only
   by its holder, so an admissible trace is
   exactly one a blocking mutex could have
   produced — a waiting thread simply has no
   event until it acquires.  Primary sources
   for the shape: Dijkstra, "Cooperating
   Sequential Processes", EWD 123, 1965, for
   the critical-section problem and the
   semaphore P/V operations (indivisible test-
   and-decrement, indivisible increment) of
   which a mutex is the one-permit case;
   Hoare, "Monitors: An Operating System
   Structuring Concept", CACM 17(10), 1974,
   for mutual exclusion as a structuring
   discipline rather than a coding pattern;
   and the C++ standard's mutex requirements
   ([thread.mutex.requirements], summarised
   at cppreference "Mutex"): `lock()` blocks
   until exclusive ownership is obtained,
   prior `unlock()` operations on the same
   mutex synchronize-with the lock operation
   (release-acquire), `unlock()` by a thread
   that does not own the mutex is undefined,
   and re-locking by the owner is undefined
   for a non-recursive mutex — the three
   rules `LockRun` encodes as admissibility,
   and the unlock-to-next-lock edge
   `lockHbEdge` records.  Lahav, Vafeiadis,
   Kang, Hur & Dreyer, PLDI 2017 (RC11, cited
   above), give the graph side: a release
   operation synchronizes-with an acquire
   operation that observes it, which is the
   shape the unlock/lock edge takes here.
   The rules below are written in this file's
   own style; no code is taken from those
   works.

   Model.  `LockEv` is a concurrent access
   lifted unchanged, or a lock/unlock marker
   naming thread and lock.  `LockState` maps
   each lock to its holder, if any.
   `LockRun s trace s'` is trace admissibility
   from state `s`: accesses leave the state
   unchanged, a lock event requires the lock
   free and installs the acquirer as holder,
   an unlock requires the caller to be the
   holder and frees the lock.  `lockTry` is
   the non-blocking form: success exactly
   when free.  `lockHbEdge`/`lockHb` record
   the happens-before shape: program order
   within a thread, and the synchronizes-with
   edge from an unlock to the next lock of
   the same mutex.  `lockMemRun` folds the
   access entries over memory as in the
   interleaving core, lock markers changing
   no memory.  A counting semaphore in
   miniature (`SemRun`) closes the section:
   P blocks at zero permits, V returns one.

   What is proved: admissibility composes and
   decomposes over trace append, and the final
   state is determined by the initial state
   and trace; a holder persists across any
   trace containing no unlock of its lock, and
   a free lock stays free across any trace
   containing no lock of it, with a frame
   lemma for untouched locks; mutual
   exclusion — no admissible trace locks a
   mutex a second time before an unlock of
   it intervenes, so critical sections of one
   mutex cannot overlap, and re-locking by
   the holder is likewise inadmissible;
   unlock by a non-holder and lock of a held
   mutex are inadmissible by inversion;
   `lockTry` succeeds exactly when the lock
   is free and then installs the holder;
   deadlock is reachable and real — two
   threads holding one lock each can acquire
   neither other's; fairness is not provided
   — one thread may lock and unlock forever
   while another never acquires, an
   admissible trace for every repetition
   count; the unlock-to-next-lock edge
   composes with program order, so in the
   lock-protected message-passing trace the
   writer's data write happens-before the
   reader's data read; two lock-protected
   increments end at 2 while the same
   increments unprotected and interleaved
   end at 1, the lost update the lock
   exists to prevent; and the semaphore
   permit invariant — final permits plus P
   operations equals initial permits plus V
   operations, P at zero permits is
   inadmissible, and a one-permit semaphore
   admits no second P without a V, the
   mutex case.

   Honest scope.  This is trace admissibility
   for blocking mutexes, not a scheduler with
   wait queues: who wakes on unlock, and in
   what order, is not modelled, and no
   fairness or starvation-freedom is claimed
   — the opposite is exhibited.  Locks are
   non-recursive and exclusive only: no
   shared/read locks, condition variables,
   timed or try-lock waiting, lock ordering
   enforcement or deadlock detection, and
   deadlock is shown reachable, not ruled
   out.  The happens-before relation here is
   not yet merged into `rcHb` of a translated
   graph, read values are those recorded in
   the trace, and nothing shows the real
   runtime implements locks this way or that
   the compiler emits lock events.  Unbounded
   loops, the real lexer/grammar and
   ownership sema remain unmodelled.  No
   whole-language or Rust-level claim is
   made. -/

/-- One entry of a lock trace: a concurrent
    access, or a lock/unlock marker naming
    thread and lock. -/
inductive LockEv where
  | act (a : ConcAccess)
  | lock (tid m : Nat)
  | unlock (tid m : Nat)
  deriving DecidableEq, Repr

/-- Thread an entry belongs to. -/
def lockTid : LockEv → Nat
  | .act a => concTid a
  | .lock t _ => t
  | .unlock t _ => t

/-- Holder of each lock, if any. -/
abbrev LockState := Nat → Option Nat

/-- Every lock free. -/
def lockFree : LockState := fun _ => none

/-- Point update of a lock state. -/
def lockSet (s : LockState) (m : Nat)
    (v : Option Nat) : LockState :=
  fun x => if x = m then v else s x

theorem lockSet_self (s : LockState) (m : Nat)
    (v : Option Nat) :
    lockSet s m v m = v := by
  simp [lockSet]

theorem lockSet_ne {s : LockState} {m x : Nat}
    (v : Option Nat) (h : x ≠ m) :
    lockSet s m v x = s x := by
  simp [lockSet, h]

/-- Trace admissibility for blocking mutexes:
    accesses leave the state unchanged, a lock
    event requires the lock free and installs
    the holder, an unlock requires the caller
    to hold the lock and frees it.  A waiting
    thread has no event until it acquires. -/
inductive LockRun :
    LockState → List LockEv → LockState → Prop where
  | nil {s : LockState} : LockRun s [] s
  | act {s s' : LockState} {a : ConcAccess}
      {t : List LockEv} :
      LockRun s t s' → LockRun s (.act a :: t) s'
  | lock {s s' : LockState} {tid m : Nat}
      {t : List LockEv} :
      s m = none →
      LockRun (lockSet s m (some tid)) t s' →
      LockRun s (.lock tid m :: t) s'
  | unlock {s s' : LockState} {tid m : Nat}
      {t : List LockEv} :
      s m = some tid →
      LockRun (lockSet s m none) t s' →
      LockRun s (.unlock tid m :: t) s'

/-- Admissibility composes over append. -/
theorem lockRun_append {s s1 s2 : LockState}
    {xs ys : List LockEv}
    (h1 : LockRun s xs s1)
    (h2 : LockRun s1 ys s2) :
    LockRun s (xs ++ ys) s2 := by
  induction h1 with
  | nil => exact h2
  | act _ ih => exact LockRun.act (ih h2)
  | lock hfree _ ih => exact LockRun.lock hfree (ih h2)
  | unlock hhold _ ih =>
      exact LockRun.unlock hhold (ih h2)

/-- Admissibility decomposes over append: an
    admissible concatenated trace passes
    through an intermediate state. -/
theorem lockRun_append_inv {s s2 : LockState}
    {xs ys : List LockEv}
    (h : LockRun s (xs ++ ys) s2) :
    ∃ s1, LockRun s xs s1 ∧ LockRun s1 ys s2 := by
  induction xs generalizing s with
  | nil => exact ⟨s, LockRun.nil, h⟩
  | cons e xs ih =>
      cases e with
      | act a =>
          cases h with
          | act h' =>
              obtain ⟨s1, h1, h2⟩ := ih h'
              exact ⟨s1, LockRun.act h1, h2⟩
      | lock tid m =>
          cases h with
          | lock hfree h' =>
              obtain ⟨s1, h1, h2⟩ := ih h'
              exact ⟨s1, LockRun.lock hfree h1, h2⟩
      | unlock tid m =>
          cases h with
          | unlock hhold h' =>
              obtain ⟨s1, h1, h2⟩ := ih h'
              exact ⟨s1, LockRun.unlock hhold h1, h2⟩

/-- The final state is determined by the
    initial state and the trace: admissibility
    is a function, not a choice. -/
theorem lockRun_det {s s1 s2 : LockState}
    {t : List LockEv}
    (h1 : LockRun s t s1) (h2 : LockRun s t s2) :
    s1 = s2 := by
  induction h1 generalizing s2 with
  | nil => cases h2; rfl
  | act _ ih =>
      cases h2 with
      | act h2' => exact ih h2'
  | lock _ _ ih =>
      cases h2 with
      | lock _ h2' => exact ih h2'
  | unlock _ _ ih =>
      cases h2 with
      | unlock _ h2' => exact ih h2'

/-- A lock event is admissible only when the
    lock is free. -/
theorem lockRun_lock_inv {s s' : LockState}
    {tid m : Nat} {t : List LockEv}
    (h : LockRun s (.lock tid m :: t) s') :
    s m = none ∧
    LockRun (lockSet s m (some tid)) t s' := by
  cases h with
  | lock hfree h' => exact ⟨hfree, h'⟩

/-- An unlock event is admissible only by the
    holder: unlock by a non-holder, or of a
    free lock, has no admissible trace. -/
theorem lockRun_unlock_inv {s s' : LockState}
    {tid m : Nat} {t : List LockEv}
    (h : LockRun s (.unlock tid m :: t) s') :
    s m = some tid ∧
    LockRun (lockSet s m none) t s' := by
  cases h with
  | unlock hhold h' => exact ⟨hhold, h'⟩

/-- Holder persistence: across a trace with no
    unlock of `m`, the holder of `m` is
    unchanged — in particular no other thread
    acquires it in between. -/
theorem lockRun_holder_persists
    {s s' : LockState} {t : List LockEv}
    {m tid : Nat}
    (h : LockRun s t s') (hs : s m = some tid)
    (hno : ∀ u, LockEv.unlock u m ∉ t) :
    s' m = some tid := by
  induction h with
  | nil => exact hs
  | act _ ih =>
      exact ih hs (fun u hu =>
        hno u (List.mem_cons_of_mem _ hu))
  | lock hfree _ ih =>
      by_cases hm : m = ‹Nat›
      · subst hm; rw [hs] at hfree; cases hfree
      · exact ih (by
          rw [lockSet_ne _ hm]; exact hs)
          (fun u hu =>
            hno u (List.mem_cons_of_mem _ hu))
  | unlock hhold _ ih =>
      by_cases hm : m = ‹Nat›
      · subst hm
        exact absurd List.mem_cons_self (hno _)
      · exact ih (by
          rw [lockSet_ne _ hm]; exact hs)
          (fun u hu =>
            hno u (List.mem_cons_of_mem _ hu))

/-- Free persistence: across a trace with no
    lock of `m`, a free `m` stays free. -/
theorem lockRun_free_persists
    {s s' : LockState} {t : List LockEv}
    {m : Nat}
    (h : LockRun s t s') (hs : s m = none)
    (hno : ∀ u, LockEv.lock u m ∉ t) :
    s' m = none := by
  induction h with
  | nil => exact hs
  | act _ ih =>
      exact ih hs (fun u hu =>
        hno u (List.mem_cons_of_mem _ hu))
  | lock hfree _ ih =>
      by_cases hm : m = ‹Nat›
      · subst hm
        exact absurd List.mem_cons_self (hno _)
      · exact ih (by
          rw [lockSet_ne _ hm]; exact hs)
          (fun u hu =>
            hno u (List.mem_cons_of_mem _ hu))
  | unlock hhold _ ih =>
      by_cases hm : m = ‹Nat›
      · subst hm; rw [hs] at hhold; cases hhold
      · exact ih (by
          rw [lockSet_ne _ hm]; exact hs)
          (fun u hu =>
            hno u (List.mem_cons_of_mem _ hu))

/-- Frame: a lock untouched by a trace keeps
    its holder state across the trace. -/
theorem lockRun_frame
    {s s' : LockState} {t : List LockEv}
    {m : Nat}
    (h : LockRun s t s')
    (hno : ∀ u, LockEv.lock u m ∉ t ∧
      LockEv.unlock u m ∉ t) :
    s' m = s m := by
  induction h with
  | nil => rfl
  | act _ ih =>
      exact ih (fun u =>
        ⟨fun hu => (hno u).1
            (List.mem_cons_of_mem _ hu),
         fun hu => (hno u).2
            (List.mem_cons_of_mem _ hu)⟩)
  | lock hfree _ ih =>
      by_cases hm : m = ‹Nat›
      · subst hm
        exact absurd List.mem_cons_self
          (hno _).1
      · have := ih (fun u =>
          ⟨fun hu => (hno u).1
              (List.mem_cons_of_mem _ hu),
           fun hu => (hno u).2
              (List.mem_cons_of_mem _ hu)⟩)
        rwa [lockSet_ne _ hm] at this
  | unlock hhold _ ih =>
      by_cases hm : m = ‹Nat›
      · subst hm
        exact absurd List.mem_cons_self
          (hno _).2
      · have := ih (fun u =>
          ⟨fun hu => (hno u).1
              (List.mem_cons_of_mem _ hu),
           fun hu => (hno u).2
              (List.mem_cons_of_mem _ hu)⟩)
        rwa [lockSet_ne _ hm] at this

/-- Mutual exclusion: no admissible trace locks
    a mutex a second time before an unlock of
    it intervenes.  Critical sections of one
    mutex cannot overlap, whoever asks. -/
theorem lockRun_no_second_lock
    {s s' : LockState}
    {pre mid post : List LockEv}
    {t1 t2 m : Nat}
    (h : LockRun s
      (pre ++ (.lock t1 m ::
        (mid ++ (.lock t2 m :: post)))) s')
    (hno : ∀ u, LockEv.unlock u m ∉ mid) :
    False := by
  obtain ⟨s1, -, h1⟩ :=
    lockRun_append_inv (xs := pre)
      (ys := .lock t1 m ::
        (mid ++ (.lock t2 m :: post))) h
  obtain ⟨hfree, h2⟩ := lockRun_lock_inv h1
  obtain ⟨s2, hmid, h3⟩ :=
    lockRun_append_inv (xs := mid)
      (ys := .lock t2 m :: post) h2
  have hhold : s2 m = some t1 :=
    lockRun_holder_persists hmid
      (lockSet_self s1 m (some t1)) hno
  obtain ⟨hfree2, -⟩ := lockRun_lock_inv h3
  rw [hhold] at hfree2
  cases hfree2

/-- Non-recursive: the holder itself cannot
    re-lock before unlocking. -/
theorem lockRun_no_relock
    {s s' : LockState}
    {mid post : List LockEv} {tid m : Nat}
    (h : LockRun s
      (.lock tid m ::
        (mid ++ (.lock tid m :: post))) s')
    (hno : ∀ u, LockEv.unlock u m ∉ mid) :
    False :=
  lockRun_no_second_lock (pre := []) h hno

/-- Non-blocking acquisition: succeeds exactly
    when the lock is free. -/
def lockTry (s : LockState) (tid m : Nat) :
    Option LockState :=
  if s m = none then
    some (lockSet s m (some tid))
  else none

theorem lockTry_some_iff {s : LockState}
    {tid m : Nat} {s' : LockState} :
    lockTry s tid m = some s' ↔
    s m = none ∧ s' = lockSet s m (some tid) := by
  unfold lockTry
  by_cases h : s m = none
  · simp [h, eq_comm]
  · simp [h]

theorem lockTry_none_iff {s : LockState}
    {tid m : Nat} :
    lockTry s tid m = none ↔ s m ≠ none := by
  unfold lockTry
  by_cases h : s m = none <;> simp [h]

/-- A successful try-lock installs the holder
    and touches no other lock. -/
theorem lockTry_holder {s s' : LockState}
    {tid m : Nat}
    (h : lockTry s tid m = some s') :
    s' m = some tid ∧
    ∀ x, x ≠ m → s' x = s x := by
  obtain ⟨-, rfl⟩ := lockTry_some_iff.mp h
  exact ⟨lockSet_self s m (some tid),
    fun x hx => lockSet_ne _ hx⟩

/-- The two-lock deadlock trace prefix: thread
    0 holds lock 0, thread 1 holds lock 1. -/
theorem lockDeadlock_prefix :
    ∃ s, LockRun lockFree
        [.lock 0 0, .lock 1 1] s ∧
      s 0 = some 0 ∧ s 1 = some 1 := by
  refine ⟨lockSet (lockSet lockFree 0 (some 0))
    1 (some 1), ?_, ?_, ?_⟩
  · apply LockRun.lock rfl
    apply LockRun.lock
    · simp [lockSet, lockFree]
    · exact LockRun.nil
  · simp [lockSet]
  · simp [lockSet]

/-- Deadlock is real: from the prefix state,
    neither thread can acquire the other's
    lock — no admissible continuation starts
    with either acquisition. -/
theorem lockDeadlock_stuck
    {s : LockState} {t : List LockEv} {s' : LockState}
    (h0 : s 0 = some 0) (h1 : s 1 = some 1) :
    ¬ LockRun s (.lock 0 1 :: t) s' ∧
    ¬ LockRun s (.lock 1 0 :: t) s' := by
  constructor <;> intro h
  · obtain ⟨hfree, -⟩ := lockRun_lock_inv h
    rw [h1] at hfree; cases hfree
  · obtain ⟨hfree, -⟩ := lockRun_lock_inv h
    rw [h0] at hfree; cases hfree

/-- One thread locking and unlocking `n` times
    while no other thread ever acquires:
    starvation is admissible, fairness is not
    provided. -/
def lockCycle : Nat → List LockEv
  | 0 => []
  | n + 1 => .lock 0 0 :: .unlock 0 0 :: lockCycle n

theorem lockCycle_run (n : Nat) :
    LockRun lockFree (lockCycle n) lockFree := by
  induction n with
  | zero => exact LockRun.nil
  | succ n ih =>
      show LockRun lockFree
        (.lock 0 0 :: .unlock 0 0 :: lockCycle n)
        lockFree
      apply LockRun.lock rfl
      apply LockRun.unlock (lockSet_self _ _ _)
      have hset : lockSet (lockSet lockFree 0
          (some 0)) 0 none = lockFree := by
        funext x
        by_cases hx : x = 0
        · subst hx; simp [lockSet, lockFree]
        · simp [lockSet, lockFree, hx]
      rw [hset]
      exact ih

theorem lockCycle_no_other (n : Nat) :
    ∀ e ∈ lockCycle n, e ≠ .lock 1 0 := by
  induction n with
  | zero => intro e he; simp [lockCycle] at he
  | succ n ih =>
      intro e he
      simp only [lockCycle, List.mem_cons] at he
      rcases he with rfl | rfl | he
      · simp
      · simp
      · exact ih e he

/-- Default entry for out-of-bounds indices. -/
def lockDefault : LockEv := .lock 0 0

/-- Happens-before edges of a lock trace:
    program order within a thread, and the
    synchronizes-with edge from an unlock to
    the next lock of the same mutex (no lock
    or unlock of it in between). -/
def lockHbEdge (trace : List LockEv)
    (i j : Nat) : Prop :=
  (i < j ∧ i < trace.length ∧
    j < trace.length ∧
    lockTid (trace.getD i lockDefault) =
      lockTid (trace.getD j lockDefault)) ∨
  (∃ t1 t2 m,
    trace.getD i lockDefault = .unlock t1 m ∧
    trace.getD j lockDefault = .lock t2 m ∧
    i < j ∧
    ∀ k, i < k → k < j → ∀ u,
      trace.getD k lockDefault ≠ .lock u m ∧
      trace.getD k lockDefault ≠ .unlock u m)

/-- Happens-before of a lock trace: transitive
    closure of its edges. -/
def lockHb (trace : List LockEv) :
    Nat → Nat → Prop :=
  RCClos (lockHbEdge trace)

theorem lockHb_of_po {trace : List LockEv}
    {i j : Nat} (hij : i < j)
    (hi : i < trace.length)
    (hj : j < trace.length)
    (htid : lockTid (trace.getD i lockDefault) =
      lockTid (trace.getD j lockDefault)) :
    lockHb trace i j :=
  .base (Or.inl ⟨hij, hi, hj, htid⟩)

theorem lockHb_unlock_lock {trace : List LockEv}
    {i j t1 t2 m : Nat}
    (hi : trace.getD i lockDefault = .unlock t1 m)
    (hj : trace.getD j lockDefault = .lock t2 m)
    (hij : i < j)
    (hnext : ∀ k, i < k → k < j → ∀ u,
      trace.getD k lockDefault ≠ .lock u m ∧
      trace.getD k lockDefault ≠ .unlock u m) :
    lockHb trace i j :=
  .base (Or.inr ⟨t1, t2, m, hi, hj, hij, hnext⟩)

theorem lockHb_trans {trace : List LockEv}
    {i j k : Nat}
    (h1 : lockHb trace i j) (h2 : lockHb trace j k) :
    lockHb trace i k :=
  .trans h1 h2

/-- Lock-protected message passing: writer
    locks, writes data, unlocks; reader locks,
    reads data, unlocks.  The data write
    happens-before the data read — program
    order, the unlock/lock synchronizes-with
    edge, program order. -/
theorem lockMp_hb :
    let trace : List LockEv :=
      [.lock 0 0,
       .act (.surf (.plainWrite 0 0 1)),
       .unlock 0 0,
       .lock 1 0,
       .act (.surf (.plainRead 1 0 1)),
       .unlock 1 0]
    lockHb trace 1 4 ∧
    LockRun lockFree trace lockFree := by
  refine ⟨?_, ?_⟩
  · apply lockHb_trans
      (lockHb_of_po (i := 1) (j := 2)
        (by decide) (by decide) (by decide) rfl)
    apply lockHb_trans
      (lockHb_unlock_lock (i := 2) (j := 3)
        (t1 := 0) (t2 := 1) (m := 0) rfl rfl
        (by decide) (by
          intro k hk1 hk2
          omega))
    exact lockHb_of_po (i := 3) (j := 4)
      (by decide) (by decide) (by decide) rfl
  · apply LockRun.lock rfl
    apply LockRun.act
    apply LockRun.unlock (lockSet_self _ _ _)
    have hset : lockSet (lockSet lockFree 0
        (some 0)) 0 none = lockFree := by
      funext x
      by_cases hx : x = 0
      · subst hx; simp [lockSet, lockFree]
      · simp [lockSet, lockFree, hx]
    rw [hset]
    apply LockRun.lock rfl
    apply LockRun.act
    apply LockRun.unlock (lockSet_self _ _ _)
    have hset2 : lockSet (lockSet lockFree 0
        (some 1)) 0 none = lockFree := by
      funext x
      by_cases hx : x = 0
      · subst hx; simp [lockSet, lockFree]
      · simp [lockSet, lockFree, hx]
    rw [hset2]
    exact LockRun.nil

/-- Access entries of a lock trace, in order. -/
def lockActs (trace : List LockEv) :
    List ConcAccess :=
  trace.filterMap fun e =>
    match e with
    | .act a => some a
    | _ => none

/-- Memory after a lock trace: accesses fold
    over memory, lock markers change none. -/
def lockMemRun (mem : OpMem)
    (trace : List LockEv) : OpMem :=
  concMemRun mem (lockActs trace)

theorem lockActs_append (xs ys : List LockEv) :
    lockActs (xs ++ ys) =
      lockActs xs ++ lockActs ys := by
  simp [lockActs, List.filterMap_append]

theorem lockMemRun_append (mem : OpMem)
    (xs ys : List LockEv) :
    lockMemRun mem (xs ++ ys) =
      lockMemRun (lockMemRun mem xs) ys := by
  simp [lockMemRun, lockActs_append,
    concMemRun_append]

theorem lockMemRun_lock_unlock (mem : OpMem)
    (tid m : Nat) :
    lockMemRun mem [.lock tid m] = mem ∧
    lockMemRun mem [.unlock tid m] = mem := by
  simp [lockMemRun, lockActs, concMemRun]

/-- Two lock-protected increments of location
    0, each reading then writing inside the
    critical section, end at 2 — and the trace
    is admissible. -/
theorem lockCounter_protected :
    let trace : List LockEv :=
      [.lock 0 0,
       .act (.surf (.plainRead 0 0 0)),
       .act (.surf (.plainWrite 0 0 1)),
       .unlock 0 0,
       .lock 1 0,
       .act (.surf (.plainRead 1 0 1)),
       .act (.surf (.plainWrite 1 0 2)),
       .unlock 1 0]
    LockRun lockFree trace lockFree ∧
    lockMemRun (fun _ => 0) trace 0 = 2 := by
  refine ⟨?_, rfl⟩
  apply LockRun.lock rfl
  apply LockRun.act
  apply LockRun.act
  apply LockRun.unlock (lockSet_self _ _ _)
  have hset : lockSet (lockSet lockFree 0
      (some 0)) 0 none = lockFree := by
    funext x
    by_cases hx : x = 0
    · subst hx; simp [lockSet, lockFree]
    · simp [lockSet, lockFree, hx]
  rw [hset]
  apply LockRun.lock rfl
  apply LockRun.act
  apply LockRun.act
  apply LockRun.unlock (lockSet_self _ _ _)
  have hset2 : lockSet (lockSet lockFree 0
      (some 1)) 0 none = lockFree := by
    funext x
    by_cases hx : x = 0
    · subst hx; simp [lockSet, lockFree]
    · simp [lockSet, lockFree, hx]
  rw [hset2]
  exact LockRun.nil

/-- The same increments unprotected and
    interleaved — both read 0, both write 1 —
    end at 1: the lost update. -/
theorem lockCounter_racy :
    lockMemRun (fun _ => 0)
      [.act (.surf (.plainRead 0 0 0)),
       .act (.surf (.plainRead 1 0 0)),
       .act (.surf (.plainWrite 0 0 1)),
       .act (.surf (.plainWrite 1 0 1))] 0 = 1 :=
  rfl

/-- Counting-semaphore events: P acquires a
    permit, V returns one. -/
inductive SemEv where
  | p (tid : Nat)
  | v (tid : Nat)
  deriving DecidableEq, Repr

/-- Semaphore trace admissibility: P requires
    a permit available and consumes it, V
    returns one.  At zero permits P blocks —
    it has no event until a V. -/
inductive SemRun :
    Nat → List SemEv → Nat → Prop where
  | nil {n : Nat} : SemRun n [] n
  | p {n n' tid : Nat} {t : List SemEv} :
      0 < n → SemRun (n - 1) t n' →
      SemRun n (.p tid :: t) n'
  | v {n n' tid : Nat} {t : List SemEv} :
      SemRun (n + 1) t n' →
      SemRun n (.v tid :: t) n'

/-- Number of P operations in a trace. -/
def semPCount : List SemEv → Nat
  | [] => 0
  | .p _ :: t => semPCount t + 1
  | .v _ :: t => semPCount t

/-- Number of V operations in a trace. -/
def semVCount : List SemEv → Nat
  | [] => 0
  | .p _ :: t => semVCount t
  | .v _ :: t => semVCount t + 1

/-- Permit invariant: final permits plus P
    operations equals initial permits plus V
    operations — permits are neither created
    nor destroyed except by V and P. -/
theorem semRun_invariant {n n' : Nat}
    {t : List SemEv}
    (h : SemRun n t n') :
    n' + semPCount t = n + semVCount t := by
  induction h with
  | nil => simp [semPCount, semVCount]
  | p hpos _ ih =>
      simp only [semPCount, semVCount]
      omega
  | v _ ih =>
      simp only [semPCount, semVCount]
      omega

/-- P at zero permits blocks: no admissible
    trace starts with it. -/
theorem semRun_p_blocked {tid n' : Nat}
    {t : List SemEv} :
    ¬ SemRun 0 (.p tid :: t) n' := by
  intro h
  cases h with
  | p hpos _ => omega

/-- A one-permit semaphore is a mutex: no
    second P is admissible without a V
    between. -/
theorem semRun_one_permit {a b n' : Nat} :
    ¬ SemRun 1 [.p a, .p b] n' := by
  intro h
  cases h with
  | p _ h1 =>
      cases h1 with
      | p hpos _ => omega

/- ── Unbounded loops + divergence core ──

   The operational section above has only the
   bounded `repeatN`: every statement there has
   runs, and there is no notion of a program
   that never finishes.  This section adds the
   unbounded `while` over the same fragment and
   the divergence judgement that goes with it.

   Primary sources for the shape.  Xavier Leroy
   & Hervé Grall, "Coinductive big-step
   operational semantics", Information and
   Computation 207(2), 2009: big-step semantics
   describe diverging evaluations by reading
   the rules coinductively, complementing the
   inductive terminating judgement; the two
   judgements together are equivalent to the
   small-step account.  Patrick Cousot & Radhia
   Cousot, "Inductive definitions, semantics
   and abstract interpretation", POPL 1992, for
   the inductive/coinductive pair itself: least
   fixpoint for termination, greatest for
   divergence.  Sandrine Blazy & Xavier Leroy,
   "Mechanized semantics for the Clight subset
   of the C language", Journal of Automated
   Reasoning 43, 2009: a realistic verified
   compiler's big-step semantics observes both
   terminating and diverging executions, with
   the loop rules in exactly the exit/step form
   used below.  C. A. R. Hoare, "An axiomatic
   basis for computer programming", CACM
   12(10), 1969, and Edsger W. Dijkstra, "A
   Discipline of Programming", 1976, for the
   variant: a loop terminates when a natural
   measure strictly decreases on every
   iteration.  The rules and proofs are written
   in this file's own style; no code is taken
   from those works.  One honest deviation:
   Lean 4 has no general coinductive predicate,
   so divergence is stated in the approximation
   form — arbitrarily long finite prefixes,
   each ending with the condition still true —
   which is the fuel/bounded-interpreter face
   of the same judgement, not the coinductive
   derivation itself.

   Model.  `LoopStmt` wraps the operational
   fragment (`op`), sequencing and if/else, and
   adds `while e body`.  `LoopRun` is the
   inductive terminating judgement: exit when
   the condition evaluates to 0, step by running
   the body and then the loop again when it does
   not.  `WhileIter n` counts iterations: a
   terminating run is exactly some finite
   iteration count followed by exit.
   `WhilePrefix n` is `n` iterations performed
   with the condition still true at the head;
   `WhileDiverges` says prefixes of every
   length exist.  Reads still observe arbitrary
   values (candidate generation), so a loop
   whose body reads can both terminate and
   diverge as different candidates; exclusivity
   is proved only for deterministic bodies
   (`LoopDet`: no reads anywhere), where runs
   are proved deterministic first.

   What is proved: terminating while runs are
   exactly finite iteration counts, in both
   directions; exit and step inversion; every
   access in a loop trace carries the thread id
   and is never a fence, relaxed or SC access
   (reusing `opRun_trace_tid`); divergence from
   an invariant (condition always true, body
   always runnable preserving the invariant),
   with `while 1 skip` diverging; prefixes
   truncate to any smaller length and compose
   with a terminating continuation; variant
   termination from a strictly decreasing
   natural measure; determinism of read-free
   operational and loop statements; for a
   deterministic body, divergence and
   termination exclude each other; the
   flag-clearing loop terminates in at most one
   iteration and does not diverge; and the
   flag-reading loop both terminates and
   diverges as candidates, so the determinism
   hypothesis is really needed.

   Honest scope.  This is the modelled fragment
   only: divergence is the approximation form,
   not a coinductive derivation, and no infinite
   trace is constructed — prefixes are finite
   lists, so nothing here characterises the
   infinite observable behaviour of a diverging
   program.  There is no break/continue, no
   loop over the concurrent layer (fences,
   spawn/join and locks inside a loop body are
   not modelled), no interleaving of a diverging
   thread with others, and no fairness or
   progress claim.  The real lexer/grammar,
   ownership semantic analysis and fuller
   optimization (copy propagation, SCCP through
   joins, LICM, scheduling) remain unmodelled.
   No whole-language or Rust-level claim is
   made; the limitations section stays. -/

/-- Loop statements: the operational fragment
    plus sequencing, if/else and unbounded
    `while`. -/
inductive LoopStmt where
  | op (s : OpStmt)
  | seq (s1 s2 : LoopStmt)
  | ifElse (e : OpExpr) (s1 s2 : LoopStmt)
  | while (e : OpExpr) (body : LoopStmt)
  deriving DecidableEq, Repr

/-- Terminating runs of loop statements, the
    inductive big-step judgement. -/
inductive LoopRun (tid : Nat) :
    LoopStmt → OpRegs → OpMem → List SurfAccess → OpRegs → OpMem → Prop where
  | op {s : OpStmt} {regs regs' : OpRegs} {mem mem' : OpMem}
      {trace : List SurfAccess} :
      OpRun tid s regs mem trace regs' mem' →
      LoopRun tid (.op s) regs mem trace regs' mem'
  | seq {s1 s2 : LoopStmt} {regs regs1 regs2 : OpRegs}
      {mem mem1 mem2 : OpMem} {t1 t2 : List SurfAccess} :
      LoopRun tid s1 regs mem t1 regs1 mem1 →
      LoopRun tid s2 regs1 mem1 t2 regs2 mem2 →
      LoopRun tid (.seq s1 s2) regs mem (t1 ++ t2) regs2 mem2
  | ifThen {e : OpExpr} {s1 s2 : LoopStmt}
      {regs regs' : OpRegs} {mem mem' : OpMem} {trace : List SurfAccess} :
      opEval regs e ≠ 0 → LoopRun tid s1 regs mem trace regs' mem' →
      LoopRun tid (.ifElse e s1 s2) regs mem trace regs' mem'
  | ifElseBranch {e : OpExpr} {s1 s2 : LoopStmt}
      {regs regs' : OpRegs} {mem mem' : OpMem} {trace : List SurfAccess} :
      opEval regs e = 0 → LoopRun tid s2 regs mem trace regs' mem' →
      LoopRun tid (.ifElse e s1 s2) regs mem trace regs' mem'
  | whileExit {e : OpExpr} {body : LoopStmt}
      {regs : OpRegs} {mem : OpMem} :
      opEval regs e = 0 →
      LoopRun tid (.while e body) regs mem [] regs mem
  | whileStep {e : OpExpr} {body : LoopStmt}
      {regs regs1 regs2 : OpRegs} {mem mem1 mem2 : OpMem}
      {t1 t2 : List SurfAccess} :
      opEval regs e ≠ 0 →
      LoopRun tid body regs mem t1 regs1 mem1 →
      LoopRun tid (.while e body) regs1 mem1 t2 regs2 mem2 →
      LoopRun tid (.while e body) regs mem (t1 ++ t2) regs2 mem2

/-- Exactly `n` iterations, then exit. -/
inductive WhileIter (tid : Nat) (e : OpExpr) (body : LoopStmt) :
    Nat → OpRegs → OpMem → List SurfAccess → OpRegs → OpMem → Prop where
  | zero {regs : OpRegs} {mem : OpMem} :
      opEval regs e = 0 → WhileIter tid e body 0 regs mem [] regs mem
  | succ {n : Nat} {regs regs1 regs2 : OpRegs}
      {mem mem1 mem2 : OpMem} {t1 t2 : List SurfAccess} :
      opEval regs e ≠ 0 →
      LoopRun tid body regs mem t1 regs1 mem1 →
      WhileIter tid e body n regs1 mem1 t2 regs2 mem2 →
      WhileIter tid e body (n + 1) regs mem (t1 ++ t2) regs2 mem2

theorem whileIter_to_loopRun {tid : Nat} {e : OpExpr} {body : LoopStmt}
    {n : Nat} {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List SurfAccess}
    (h : WhileIter tid e body n regs mem trace regs' mem') :
    LoopRun tid (.while e body) regs mem trace regs' mem' := by
  induction h with
  | zero h0 => exact .whileExit h0
  | succ hne hbody _ ih => exact .whileStep hne hbody ih

theorem loopRun_while_to_iter {tid : Nat} {e : OpExpr} {body : LoopStmt}
    {regs regs' : OpRegs} {mem mem' : OpMem} {trace : List SurfAccess}
    (h : LoopRun tid (.while e body) regs mem trace regs' mem') :
    ∃ n, WhileIter tid e body n regs mem trace regs' mem' := by
  obtain ⟨s, hs, h'⟩ : ∃ s, s = .while e body ∧
      LoopRun tid s regs mem trace regs' mem' := ⟨_, rfl, h⟩
  induction h' with
  | op h => cases hs
  | seq h1 h2 ih1 ih2 => cases hs
  | ifThen hne h ih => cases hs
  | ifElseBranch h0 h ih => cases hs
  | whileExit h0 =>
      injection hs with he hb; subst he; subst hb
      exact ⟨0, .zero h0⟩
  | whileStep hne hbody hrest ihbody ihrest =>
      injection hs with he hb; subst he; subst hb
      obtain ⟨n, hn⟩ := ihrest hrest rfl
      exact ⟨n + 1, .succ hne hbody hn⟩

theorem loopRun_while_iff_iter {tid : Nat} {e : OpExpr} {body : LoopStmt}
    {regs regs' : OpRegs} {mem mem' : OpMem} {trace : List SurfAccess} :
    LoopRun tid (.while e body) regs mem trace regs' mem' ↔
    ∃ n, WhileIter tid e body n regs mem trace regs' mem' :=
  ⟨loopRun_while_to_iter, fun ⟨_, h⟩ => whileIter_to_loopRun h⟩

/-- Every access a loop run emits belongs to the
    running thread and is never a fence, relaxed
    or SC access, as for operational runs. -/
theorem loopRun_trace_tid {tid : Nat} {s : LoopStmt}
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List SurfAccess}
    (h : LoopRun tid s regs mem trace regs' mem') :
    ∀ a ∈ trace,
      surfTid a = tid ∧ surfKind a ≠ .fence ∧
      surfMode a ≠ .relaxed ∧ surfMode a ≠ .sc := by
  induction h with
  | op ha => exact opRun_trace_tid ha
  | seq _ _ ih1 ih2 =>
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact ih1 a ha
      · exact ih2 a ha
  | ifThen _ _ ih => exact ih
  | ifElseBranch _ _ ih => exact ih
  | whileExit _ => intro a ha; simp at ha
  | whileStep _ _ _ ih1 ih2 =>
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact ih1 a ha
      · exact ih2 a ha

theorem loopRun_while_exit_inv {tid : Nat} {e : OpExpr} {body : LoopStmt}
    {regs regs' : OpRegs} {mem mem' : OpMem} {trace : List SurfAccess}
    (h0 : opEval regs e = 0)
    (h : LoopRun tid (.while e body) regs mem trace regs' mem') :
    trace = [] ∧ regs' = regs ∧ mem' = mem := by
  cases h with
  | whileExit _ => exact ⟨rfl, rfl, rfl⟩
  | whileStep hne _ _ => exact absurd h0 hne

theorem loopRun_while_step_inv {tid : Nat} {e : OpExpr} {body : LoopStmt}
    {regs regs' : OpRegs} {mem mem' : OpMem} {trace : List SurfAccess}
    (hne : opEval regs e ≠ 0)
    (h : LoopRun tid (.while e body) regs mem trace regs' mem') :
    ∃ t1 regs1 mem1 t2,
      trace = t1 ++ t2 ∧
      LoopRun tid body regs mem t1 regs1 mem1 ∧
      LoopRun tid (.while e body) regs1 mem1 t2 regs' mem' := by
  cases h with
  | whileExit h0 => exact absurd h0 hne
  | whileStep _ hbody hrest => exact ⟨_, _, _, _, rfl, hbody, hrest⟩

/-- `n` iterations performed and the condition
    still true at the loop head: a finite prefix
    of a possibly diverging execution. -/
inductive WhilePrefix (tid : Nat) (e : OpExpr) (body : LoopStmt) :
    Nat → OpRegs → OpMem → List SurfAccess → OpRegs → OpMem → Prop where
  | zero {regs : OpRegs} {mem : OpMem} :
      opEval regs e ≠ 0 → WhilePrefix tid e body 0 regs mem [] regs mem
  | succ {n : Nat} {regs regs1 regs2 : OpRegs}
      {mem mem1 mem2 : OpMem} {t1 t2 : List SurfAccess} :
      opEval regs e ≠ 0 →
      LoopRun tid body regs mem t1 regs1 mem1 →
      WhilePrefix tid e body n regs1 mem1 t2 regs2 mem2 →
      WhilePrefix tid e body (n + 1) regs mem (t1 ++ t2) regs2 mem2

/-- Divergence, approximation form: arbitrarily
    long finite prefixes, each ending with the
    condition still true. -/
def WhileDiverges (tid : Nat) (e : OpExpr) (body : LoopStmt)
    (regs : OpRegs) (mem : OpMem) : Prop :=
  ∀ n, ∃ trace regs' mem',
    WhilePrefix tid e body n regs mem trace regs' mem'

theorem whilePrefix_cond {tid : Nat} {e : OpExpr} {body : LoopStmt}
    {n : Nat} {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List SurfAccess}
    (h : WhilePrefix tid e body n regs mem trace regs' mem') :
    opEval regs' e ≠ 0 := by
  induction h with
  | zero hne => exact hne
  | succ _ _ _ ih => exact ih

theorem whileDiverges_of_invariant {tid : Nat} {e : OpExpr} {body : LoopStmt}
    (P : OpRegs → OpMem → Prop) {regs : OpRegs} {mem : OpMem}
    (hP : P regs mem)
    (hcond : ∀ r m, P r m → opEval r e ≠ 0)
    (hstep : ∀ r m, P r m → ∃ trace r' m',
      LoopRun tid body r m trace r' m' ∧ P r' m') :
    WhileDiverges tid e body regs mem := by
  intro n
  induction n generalizing regs mem with
  | zero => exact ⟨[], regs, mem, .zero (hcond regs mem hP)⟩
  | succ n ih =>
      obtain ⟨t1, r1, m1, hbody, hP1⟩ := hstep regs mem hP
      obtain ⟨t2, r2, m2, hpre⟩ := ih hP1
      exact ⟨t1 ++ t2, r2, m2,
        .succ (hcond regs mem hP) hbody hpre⟩

theorem while_true_skip_diverges {tid : Nat} {regs : OpRegs} {mem : OpMem} :
    WhileDiverges tid (.lit 1) (.op .skip) regs mem := by
  apply whileDiverges_of_invariant (fun _ _ => True) trivial
  · intro r m _; simp [opEval]
  · intro r m _
    exact ⟨[], r, m, .op .skip, trivial⟩

/-- A statement with no reads: its runs cannot
    observe arbitrary values, so they are
    deterministic. -/
inductive OpDet : OpStmt → Prop where
  | skip : OpDet .skip
  | assign {r : Nat} {e : OpExpr} : OpDet (.assign r e)
  | plainWrite {loc : Nat} {e : OpExpr} : OpDet (.plainWrite loc e)
  | releaseWrite {loc : Nat} {e : OpExpr} : OpDet (.releaseWrite loc e)
  | seq {s1 s2 : OpStmt} : OpDet s1 → OpDet s2 → OpDet (.seq s1 s2)
  | ifElse {e : OpExpr} {s1 s2 : OpStmt} :
      OpDet s1 → OpDet s2 → OpDet (.ifElse e s1 s2)
  | repeatN {n : Nat} {s : OpStmt} : OpDet s → OpDet (.repeatN n s)

theorem opRun_det {tid : Nat} {s : OpStmt} (hdet : OpDet s)
    {regs : OpRegs} {mem : OpMem}
    {t1 t2 : List SurfAccess} {regs1 regs2 : OpRegs} {mem1 mem2 : OpMem}
    (h1 : OpRun tid s regs mem t1 regs1 mem1)
    (h2 : OpRun tid s regs mem t2 regs2 mem2) :
    t1 = t2 ∧ regs1 = regs2 ∧ mem1 = mem2 := by
  induction h1 generalizing t2 regs2 mem2 with
  | skip => cases h2; exact ⟨rfl, rfl, rfl⟩
  | assign => cases h2; exact ⟨rfl, rfl, rfl⟩
  | plainWrite => cases h2; exact ⟨rfl, rfl, rfl⟩
  | plainRead => cases hdet
  | acquireRead => cases hdet
  | releaseWrite => cases h2; exact ⟨rfl, rfl, rfl⟩
  | seq ha hb iha ihb =>
      cases hdet with
      | seq hd1 hd2 =>
          cases h2 with
          | seq hc hd =>
              obtain ⟨rfl, rfl, rfl⟩ := iha hd1 hc
              obtain ⟨rfl, rfl, rfl⟩ := ihb hd2 hd
              exact ⟨rfl, rfl, rfl⟩
  | ifThen hne ha iha =>
      cases hdet with
      | ifElse hd1 hd2 =>
          cases h2 with
          | ifThen _ hc =>
              exact iha hd1 hc
          | ifElseBranch h0 _ => exact absurd h0 hne
  | ifElseBranch h0 ha iha =>
      cases hdet with
      | ifElse hd1 hd2 =>
          cases h2 with
          | ifThen hne _ => exact absurd h0 hne
          | ifElseBranch _ hc =>
              exact iha hd2 hc
  | repeatZero => cases h2; exact ⟨rfl, rfl, rfl⟩
  | repeatSucc ha hb iha ihb =>
      cases hdet with
      | repeatN hd =>
          cases h2 with
          | repeatSucc hc hd' =>
              obtain ⟨rfl, rfl, rfl⟩ := iha hd hc
              obtain ⟨rfl, rfl, rfl⟩ := ihb (OpDet.repeatN hd) hd'
              exact ⟨rfl, rfl, rfl⟩

inductive LoopDet : LoopStmt → Prop where
  | op {s : OpStmt} : OpDet s → LoopDet (.op s)
  | seq {s1 s2 : LoopStmt} : LoopDet s1 → LoopDet s2 → LoopDet (.seq s1 s2)
  | ifElse {e : OpExpr} {s1 s2 : LoopStmt} :
      LoopDet s1 → LoopDet s2 → LoopDet (.ifElse e s1 s2)
  | while {e : OpExpr} {body : LoopStmt} :
      LoopDet body → LoopDet (.while e body)

theorem loopRun_det {tid : Nat} {s : LoopStmt} (hdet : LoopDet s)
    {regs : OpRegs} {mem : OpMem}
    {t1 t2 : List SurfAccess} {regs1 regs2 : OpRegs} {mem1 mem2 : OpMem}
    (h1 : LoopRun tid s regs mem t1 regs1 mem1)
    (h2 : LoopRun tid s regs mem t2 regs2 mem2) :
    t1 = t2 ∧ regs1 = regs2 ∧ mem1 = mem2 := by
  induction h1 generalizing t2 regs2 mem2 with
  | op ha =>
      cases hdet with
      | op hd =>
          cases h2 with
          | op hb => exact opRun_det hd ha hb
  | seq ha hb iha ihb =>
      cases hdet with
      | seq hd1 hd2 =>
          cases h2 with
          | seq hc hd =>
              obtain ⟨rfl, rfl, rfl⟩ := iha hd1 hc
              obtain ⟨rfl, rfl, rfl⟩ := ihb hd2 hd
              exact ⟨rfl, rfl, rfl⟩
  | ifThen hne ha iha =>
      cases hdet with
      | ifElse hd1 hd2 =>
          cases h2 with
          | ifThen _ hc => exact iha hd1 hc
          | ifElseBranch h0 _ => exact absurd h0 hne
  | ifElseBranch h0 ha iha =>
      cases hdet with
      | ifElse hd1 hd2 =>
          cases h2 with
          | ifThen hne _ => exact absurd h0 hne
          | ifElseBranch _ hc => exact iha hd2 hc
  | whileExit h0 =>
      cases h2 with
      | whileExit _ => exact ⟨rfl, rfl, rfl⟩
      | whileStep hne _ _ => exact absurd h0 hne
  | whileStep hne ha hb iha ihb =>
      cases hdet with
      | «while» hd =>
          cases h2 with
          | whileExit h0 => exact absurd h0 hne
          | whileStep _ hc hd' =>
              obtain ⟨rfl, rfl, rfl⟩ := iha hd hc
              obtain ⟨rfl, rfl, rfl⟩ :=
                ihb (LoopDet.while hd) hd'
              exact ⟨rfl, rfl, rfl⟩

/-- For a deterministic body, divergence and
    termination exclude each other: a prefix
    longer than the terminating iteration count
    cannot exist. -/
theorem while_not_diverges_of_iter_det {tid : Nat}
    {e : OpExpr} {body : LoopStmt} (hdet : LoopDet body)
    {n : Nat} {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List SurfAccess}
    (hiter : WhileIter tid e body n regs mem trace regs' mem') :
    ¬ WhileDiverges tid e body regs mem := by
  induction hiter with
  | zero h0 =>
      intro hdiv
      obtain ⟨t, r, m, hpre⟩ := hdiv 1
      cases hpre with
      | succ hne _ _ => exact hne h0
  | succ hne hbody _ ih =>
      intro hdiv
      apply ih
      intro k
      obtain ⟨t, r, m, hpre⟩ := hdiv (k + 1)
      cases hpre with
      | succ _ hbody' hpre' =>
          obtain ⟨rfl, rfl, rfl⟩ := loopRun_det hdet hbody hbody'
          exact ⟨_, _, _, hpre'⟩

theorem while_diverges_not_terminates_det {tid : Nat}
    {e : OpExpr} {body : LoopStmt} (hdet : LoopDet body)
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List SurfAccess}
    (hdiv : WhileDiverges tid e body regs mem) :
    ¬ LoopRun tid (.while e body) regs mem trace regs' mem' := by
  intro hrun
  obtain ⟨n, hiter⟩ := loopRun_while_to_iter hrun
  exact while_not_diverges_of_iter_det hdet hiter hdiv

/-- Variant termination: if every iteration from
    a condition-true state can run the body to a
    strictly smaller measure, the loop terminates. -/
theorem while_terminates_of_variant {tid : Nat}
    {e : OpExpr} {body : LoopStmt}
    (measure : OpRegs → OpMem → Nat)
    (hstep : ∀ r m, opEval r e ≠ 0 →
      ∃ trace r' m', LoopRun tid body r m trace r' m' ∧
        measure r' m' < measure r m)
    (regs : OpRegs) (mem : OpMem) :
    ∃ trace regs' mem',
      LoopRun tid (.while e body) regs mem trace regs' mem' := by
  induction h : measure regs mem using Nat.strongRecOn
      generalizing regs mem with
  | _ k ih =>
      by_cases hcond : opEval regs e = 0
      · exact ⟨[], regs, mem, .whileExit hcond⟩
      · obtain ⟨t1, r1, m1, hbody, hlt⟩ := hstep regs mem hcond
        obtain ⟨t2, r2, m2, hrest⟩ :=
          ih (measure r1 m1) (by omega) r1 m1 rfl
        exact ⟨t1 ++ t2, r2, m2, .whileStep hcond hbody hrest⟩

/-- Prefixes truncate: a prefix of length `n`
    contains a prefix of every smaller length. -/
theorem whilePrefix_truncate {tid : Nat} {e : OpExpr} {body : LoopStmt}
    {n : Nat} {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List SurfAccess}
    (h : WhilePrefix tid e body n regs mem trace regs' mem')
    {k : Nat} (hk : k ≤ n) :
    ∃ trace' regs'' mem'',
      WhilePrefix tid e body k regs mem trace' regs'' mem'' := by
  induction h generalizing k with
  | zero hne =>
      have : k = 0 := by omega
      subst this
      exact ⟨[], _, _, .zero hne⟩
  | succ hne hbody _ ih =>
      cases k with
      | zero => exact ⟨[], _, _, .zero hne⟩
      | succ k =>
          obtain ⟨t2, r2, m2, hpre⟩ := ih (k := k) (by omega)
          exact ⟨_, r2, m2, .succ hne hbody hpre⟩

/-- Iteration counts add: `n` iterations followed
    by a terminating run compose. -/
theorem whileIter_append_run {tid : Nat} {e : OpExpr} {body : LoopStmt}
    {n : Nat} {regs regs1 regs2 : OpRegs}
    {mem mem1 mem2 : OpMem} {t1 t2 : List SurfAccess}
    (hpre : WhilePrefix tid e body n regs mem t1 regs1 mem1)
    (hrun : LoopRun tid (.while e body) regs1 mem1 t2 regs2 mem2) :
    LoopRun tid (.while e body) regs mem (t1 ++ t2) regs2 mem2 := by
  induction hpre generalizing t2 regs2 mem2 with
  | zero _ =>
      simpa using hrun
  | succ hne hbody _ ih =>
      have hrest := ih hrun
      rw [List.append_assoc]
      exact .whileStep hne hbody hrest

/-- Concrete loop: clear the flag register and
    the loop exits after one iteration, from any
    starting flag value. -/
theorem while_clear_flag_terminates {tid : Nat}
    {regs : OpRegs} {mem : OpMem} :
    LoopRun tid
      (.while (.reg 0) (.op (.assign 0 (.lit 0))))
      regs mem [] (opUpdate regs 0 0) mem := by
  by_cases h : regs 0 = 0
  · have hupd : opUpdate regs 0 0 = regs := by
      funext x
      by_cases hx : x = 0
      · subst hx; simp [opUpdate, h]
      · simp [opUpdate, hx]
    rw [hupd]
    exact .whileExit (by simp [opEval, h])
  · have hstep : LoopRun tid (.while (.reg 0)
        (.op (.assign 0 (.lit 0)))) regs mem
        ([] ++ []) (opUpdate regs 0 0) mem := by
      apply LoopRun.whileStep
      · simp [opEval, h]
      · exact .op .assign
      · apply LoopRun.whileExit
        simp [opEval, opUpdate]
    simpa using hstep

/-- The flag-clearing loop does not diverge: its
    body is deterministic and it terminates. -/
theorem while_clear_flag_not_diverges {tid : Nat}
    {regs : OpRegs} {mem : OpMem} :
    ¬ WhileDiverges tid (.reg 0) (.op (.assign 0 (.lit 0)))
      regs mem :=
  fun hdiv =>
    while_diverges_not_terminates_det (.op .assign) hdiv
      while_clear_flag_terminates

/-- With a reading body, termination and
    divergence coexist as candidates: the flag
    read may observe 0 (exit after one iteration)
    or keep observing 1 (diverge).  Exclusivity
    above really needs determinism. -/
theorem while_flag_read_both {tid : Nat}
    {regs : OpRegs} {mem : OpMem} (h : regs 0 ≠ 0) :
    (∃ trace regs' mem',
      LoopRun tid (.while (.reg 0) (.op (.acquireRead 7 0)))
        regs mem trace regs' mem') ∧
    WhileDiverges tid (.reg 0) (.op (.acquireRead 7 0))
      regs mem := by
  constructor
  · refine ⟨[.acquireRead tid 7 0] ++ [], opUpdate regs 0 0, mem, ?_⟩
    apply LoopRun.whileStep
    · simp [opEval, h]
    · exact .op .acquireRead
    · apply LoopRun.whileExit
      simp [opEval, opUpdate]
  · apply whileDiverges_of_invariant
      (fun r _ => r 0 ≠ 0) h
    · intro r m hr; simp [opEval, hr]
    · intro r m _
      refine ⟨[.acquireRead tid 7 1], opUpdate r 0 1, m,
        .op .acquireRead, ?_⟩
      simp [opUpdate]

/- ── Constant propagation across statements ──

   The optimization section above folds constants
   already present inside one expression; its
   honest-scope note names the gap: no dataflow
   analysis propagates constants across
   statements.  This section adds that pass for
   the single-thread fragment: a forward
   known-constant environment threaded through
   sequencing, branches and bounded repeats.

   Primary sources for the shape.  Mark N.
   Wegman & F. Kenneth Zadeck, "Constant
   propagation with conditional branches", ACM
   Transactions on Programming Languages and
   Systems 13(2), 1991: discover values constant
   on all executions and propagate them forward;
   a branch whose condition is a known constant
   has one executable edge, so the other branch
   is dead.  The pass below is that idea without
   SSA: the environment is the flat lattice
   collapsed to known/unknown per register, the
   join at a merge keeps a constant only when
   both arms agree on it, and a folded literal
   condition selects its branch exactly as in
   SCCP's executable-edge pruning.  Patrick
   Cousot & Radhia Cousot, "Abstract
   interpretation: a unified lattice model for
   static analysis of programs by construction
   or approximation of fixpoints", POPL 1977:
   the analysis is sound when the abstract state
   over-approximates every concrete state it
   reaches — here `ConstAgree`, every known
   constant is the register's actual value, is
   that soundness relation, proved preserved by
   every statement.  Ron Cytron et al., TOPLAS
   1991 (SSA), cited above, for what is still
   not modelled: no SSA form, no sparse
   worklist, no phi nodes.  Xavier Leroy, CACM
   2009, for passes proved semantics-preserving
   and composed.  The rules and proofs are
   written in this file's own style; no code is
   taken from those works.

   Model.  `ConstEnv` maps a register to the
   constant it provably holds, or `none`.
   `cpExpr` substitutes known constants and
   folds with the existing `optFoldAdd`/
   `optFoldEq`.  `cpOp env s` returns the
   transformed statement and the outgoing
   environment: assignment records the constant
   its folded right-hand side produces, a read
   kills its target's constant (the observed
   value is a candidate choice, unknown at
   compile time), writes propagate into the
   written expression, sequencing threads the
   environment, a literal folded condition
   keeps only the selected branch and its
   outgoing environment, a non-literal condition
   transforms both arms and joins their
   environments, and `repeatN` unrolls one
   analysed iteration at a time so each
   iteration is propagated with the constants
   known at its entry.

   What is proved: substitution preserves every
   expression value under an agreeing
   environment; the join keeps exactly the
   constants both arms agree on; the pass
   preserves runs exactly in both directions —
   same trace, same final registers, same final
   memory — and the outgoing environment agrees
   with the final register file, so propagation
   is sound at every program point it reaches;
   from the empty environment agreement is free;
   and concrete examples: a constant propagated
   through arithmetic into a write with the dead
   branch removed, a read killing a known
   constant, and joins keeping agreed constants
   and losing disagreed ones.

   Honest scope.  This is a modelled pass for
   the modelled fragment, not the real
   optimizer: no SSA construction, sparse
   worklist or phi nodes (the full Wegman–Zadeck
   SCCP over a CFG), no copy propagation of
   register-to-register copies as copies (a
   copy of a known constant propagates, a copy
   of an unknown register does not), no
   dead-assignment elimination (final registers
   are observable in this model), no inlining,
   loop-invariant code motion, strength
   reduction or instruction scheduling, no
   propagation over the concurrent layer
   (fences, spawn/join, locks) or into the
   unbounded-loop layer, and `repeatN` is
   unrolled in the transformed program, which a
   real pass would not do for large counts.
   The real lexer/grammar and ownership sema
   remain unmodelled.  No whole-language or
   Rust-level claim is made; the limitations
   section stays. -/

/-- Known-constant environment: `some n` means
    the register provably holds `n` here. -/
abbrev ConstEnv := Nat → Option Nat

/-- The environment agrees with a register file:
    every known constant is the actual value. -/
def ConstAgree (env : ConstEnv) (regs : OpRegs) : Prop :=
  ∀ r n, env r = some n → regs r = n

def constUpdate (env : ConstEnv) (r : Nat)
    (v : Option Nat) : ConstEnv :=
  fun x => if x = r then v else env x

theorem constUpdate_self (env : ConstEnv) (r : Nat)
    (v : Option Nat) : constUpdate env r v r = v := by
  simp [constUpdate]

theorem constUpdate_ne {env : ConstEnv} {r x : Nat}
    (h : x ≠ r) (v : Option Nat) :
    constUpdate env r v x = env x := by
  simp [constUpdate, h]

/-- Join at a control-flow merge: a register is
    known only when both sides know the same
    constant. -/
def constJoin (a b : ConstEnv) : ConstEnv :=
  fun r => if a r = b r then a r else none

theorem constJoin_agree {a b : ConstEnv} {regs : OpRegs}
    (ha : ConstAgree a regs) (_hb : ConstAgree b regs) :
    ConstAgree (constJoin a b) regs := by
  intro r n h
  simp only [constJoin] at h
  split at h
  · exact ha r n h
  · cases h

theorem constJoin_some_iff {a b : ConstEnv} {r n : Nat} :
    constJoin a b r = some n ↔
      a r = some n ∧ b r = some n := by
  simp only [constJoin]
  split
  · rename_i h
    constructor
    · intro h1; exact ⟨h1, by rw [← h]; exact h1⟩
    · intro h1; exact h1.1
  · rename_i h
    constructor
    · intro h1; cases h1
    · intro ⟨h1, h2⟩; exact absurd (h1.trans h2.symm) h

/-- Substitute known constants, then fold. -/
def cpExpr (env : ConstEnv) : OpExpr → OpExpr
  | .lit n => .lit n
  | .reg r =>
      match env r with
      | some n => .lit n
      | none => .reg r
  | .add a b => optFoldAdd (cpExpr env a) (cpExpr env b)
  | .eq a b => optFoldEq (cpExpr env a) (cpExpr env b)

theorem opEval_cpExpr {env : ConstEnv} {regs : OpRegs}
    (hagree : ConstAgree env regs) (e : OpExpr) :
    opEval regs (cpExpr env e) = opEval regs e := by
  induction e with
  | lit n => rfl
  | reg r =>
      simp only [cpExpr]
      split
      · rename_i n h
        simp [opEval, hagree r n h]
      · rfl
  | add a b iha ihb =>
      simp only [cpExpr, opEval_optFoldAdd, iha, ihb, opEval]
  | eq a b iha ihb =>
      simp only [cpExpr, opEval_optFoldEq, opEval, iha, ihb]

/-- The constant an expression is known to
    produce, if it folded to a literal. -/
def exprConst : OpExpr → Option Nat
  | .lit n => some n
  | _ => none

theorem exprConst_sound {regs : OpRegs} {e : OpExpr}
    {n : Nat} (h : exprConst e = some n) :
    opEval regs e = n := by
  cases e <;> simp_all [exprConst, opEval]

/-- One forward constant-propagation pass:
    transform the statement and compute the
    outgoing known-constant environment. -/
def cpOp (env : ConstEnv) : OpStmt → OpStmt × ConstEnv
  | .skip => (.skip, env)
  | .assign r e =>
      let e' := cpExpr env e
      (.assign r e', constUpdate env r (exprConst e'))
  | .plainWrite loc e => (.plainWrite loc (cpExpr env e), env)
  | .plainRead loc r =>
      (.plainRead loc r, constUpdate env r none)
  | .acquireRead loc r =>
      (.acquireRead loc r, constUpdate env r none)
  | .releaseWrite loc e =>
      (.releaseWrite loc (cpExpr env e), env)
  | .seq s1 s2 =>
      let (s1', env1) := cpOp env s1
      let (s2', env2) := cpOp env1 s2
      (.seq s1' s2', env2)
  | .ifElse e s1 s2 =>
      let e' := cpExpr env e
      match e' with
      | .lit 0 => cpOp env s2
      | .lit (_ + 1) => cpOp env s1
      | _ =>
          let (s1', env1) := cpOp env s1
          let (s2', env2) := cpOp env s2
          (.ifElse e' s1' s2', constJoin env1 env2)
  | .repeatN 0 _ => (.skip, env)
  | .repeatN (n + 1) s =>
      -- unroll one analysed iteration at a time:
      -- each iteration is propagated with the
      -- constants actually known at its entry
      let (s', env1) := cpOp env s
      let (rest, env2) := cpOp env1 (.repeatN n s)
      (.seq s' rest, env2)

theorem constJoin_agree_left {a b : ConstEnv} {regs : OpRegs}
    (ha : ConstAgree a regs) :
    ConstAgree (constJoin a b) regs := by
  intro r n h
  exact ha r n (constJoin_some_iff.mp h).1

theorem constAgree_update_assign {env : ConstEnv}
    {regs : OpRegs} (hagree : ConstAgree env regs)
    {r : Nat} {e : OpExpr} :
    ConstAgree
      (constUpdate env r (exprConst (cpExpr env e)))
      (opUpdate regs r (opEval regs e)) := by
  intro x n h
  by_cases hx : x = r
  · subst hx
    rw [constUpdate_self] at h
    have hval := exprConst_sound (regs := regs) h
    rw [opEval_cpExpr hagree] at hval
    simp [opUpdate, hval]
  · rw [constUpdate_ne hx] at h
    have := hagree x n h
    simp [opUpdate, hx, this]

theorem constAgree_update_none {env : ConstEnv}
    {regs : OpRegs} (hagree : ConstAgree env regs)
    {r v : Nat} :
    ConstAgree (constUpdate env r none)
      (opUpdate regs r v) := by
  intro x n h
  by_cases hx : x = r
  · subst hx
    rw [constUpdate_self] at h
    cases h
  · rw [constUpdate_ne hx] at h
    have := hagree x n h
    simp [opUpdate, hx, this]



theorem cpOp_skip (env : ConstEnv) :
    cpOp env .skip = (.skip, env) := by simp [cpOp]

theorem cpOp_assign (env : ConstEnv) (r : Nat) (e : OpExpr) :
    cpOp env (.assign r e) =
      (.assign r (cpExpr env e),
       constUpdate env r (exprConst (cpExpr env e))) := by
  simp [cpOp]

theorem cpOp_plainWrite (env : ConstEnv) (loc : Nat) (e : OpExpr) :
    cpOp env (.plainWrite loc e) =
      (.plainWrite loc (cpExpr env e), env) := by simp [cpOp]

theorem cpOp_plainRead (env : ConstEnv) (loc r : Nat) :
    cpOp env (.plainRead loc r) =
      (.plainRead loc r, constUpdate env r none) := by simp [cpOp]

theorem cpOp_acquireRead (env : ConstEnv) (loc r : Nat) :
    cpOp env (.acquireRead loc r) =
      (.acquireRead loc r, constUpdate env r none) := by simp [cpOp]

theorem cpOp_releaseWrite (env : ConstEnv) (loc : Nat) (e : OpExpr) :
    cpOp env (.releaseWrite loc e) =
      (.releaseWrite loc (cpExpr env e), env) := by simp [cpOp]

theorem cpOp_seq (env : ConstEnv) (s1 s2 : OpStmt) :
    cpOp env (.seq s1 s2) =
      (.seq (cpOp env s1).1 (cpOp (cpOp env s1).2 s2).1,
       (cpOp (cpOp env s1).2 s2).2) := by simp [cpOp]

theorem cpOp_ifElse (env : ConstEnv) (e : OpExpr)
    (s1 s2 : OpStmt) :
    cpOp env (.ifElse e s1 s2) =
      match cpExpr env e with
      | .lit 0 => cpOp env s2
      | .lit (_ + 1) => cpOp env s1
      | _ => (.ifElse (cpExpr env e) (cpOp env s1).1
                (cpOp env s2).1,
              constJoin (cpOp env s1).2 (cpOp env s2).2) := by
  simp [cpOp]

theorem cpOp_repeatZero (env : ConstEnv) (s : OpStmt) :
    cpOp env (.repeatN 0 s) = (.skip, env) := by simp [cpOp]

theorem cpOp_repeatSucc (env : ConstEnv) (n : Nat) (s : OpStmt) :
    cpOp env (.repeatN (n + 1) s) =
      (.seq (cpOp env s).1
          (cpOp (cpOp env s).2 (.repeatN n s)).1,
       (cpOp (cpOp env s).2 (.repeatN n s)).2) := by simp [cpOp]

theorem cpOp_sound {tid : Nat} {s : OpStmt}
    {env : ConstEnv} {regs regs' : OpRegs}
    {mem mem' : OpMem} {trace : List SurfAccess}
    (hagree : ConstAgree env regs)
    (h : OpRun tid s regs mem trace regs' mem') :
    OpRun tid (cpOp env s).1 regs mem trace regs' mem' ∧
    ConstAgree (cpOp env s).2 regs' := by
  induction s generalizing env regs mem trace regs' mem' with
  | skip =>
      cases h
      rw [cpOp_skip]
      exact ⟨.skip, hagree⟩
  | assign r e =>
      cases h
      rw [cpOp_assign]
      constructor
      · show OpRun tid (.assign r (cpExpr env e)) _ _ _ _ _
        rw [← opEval_cpExpr hagree e]
        exact .assign
      · exact constAgree_update_assign hagree
  | plainWrite loc e =>
      cases h
      rw [cpOp_plainWrite]
      constructor
      · show OpRun tid (.plainWrite loc (cpExpr env e)) _ _ _ _ _
        rw [← opEval_cpExpr hagree e]
        exact .plainWrite
      · exact hagree
  | plainRead loc r =>
      cases h
      rw [cpOp_plainRead]
      exact ⟨.plainRead, constAgree_update_none hagree⟩
  | acquireRead loc r =>
      cases h
      rw [cpOp_acquireRead]
      exact ⟨.acquireRead, constAgree_update_none hagree⟩
  | releaseWrite loc e =>
      cases h
      rw [cpOp_releaseWrite]
      constructor
      · show OpRun tid (.releaseWrite loc (cpExpr env e)) _ _ _ _ _
        rw [← opEval_cpExpr hagree e]
        exact .releaseWrite
      · exact hagree
  | seq s1 s2 ih1 ih2 =>
      cases h with
      | seq h1 h2 =>
          rw [cpOp_seq]
          obtain ⟨h1', hagree1⟩ := ih1 hagree h1
          obtain ⟨h2', hagree2⟩ := ih2 hagree1 h2
          exact ⟨.seq h1' h2', hagree2⟩
  | ifElse e s1 s2 ih1 ih2 =>
      rw [cpOp_ifElse]
      have hval : opEval regs (cpExpr env e) = opEval regs e :=
        opEval_cpExpr hagree e
      match he : cpExpr env e with
      | .lit 0 =>
          have h0 : opEval regs e = 0 := by
            rw [← hval, he]; rfl
          cases h with
          | ifThen hne _ => exact absurd h0 hne
          | ifElseBranch _ h2 => exact ih2 hagree h2
      | .lit (n + 1) =>
          have hne : opEval regs e ≠ 0 := by
            rw [← hval, he]; simp [opEval]
          cases h with
          | ifThen _ h1 => exact ih1 hagree h1
          | ifElseBranch h0 _ => exact absurd h0 hne
      | .reg r =>
          cases h with
          | ifThen hne h1 =>
              obtain ⟨h1', hagree1⟩ := ih1 hagree h1
              refine ⟨.ifThen ?_ h1', constJoin_agree_left hagree1⟩
              rw [← he, hval]; exact hne
          | ifElseBranch h0 h2 =>
              obtain ⟨h2', hagree2⟩ := ih2 hagree h2
              refine ⟨.ifElseBranch ?_ h2', ?_⟩
              · rw [← he, hval]; exact h0
              · intro x n hx
                exact hagree2 x n (constJoin_some_iff.mp hx).2
      | .add a b =>
          cases h with
          | ifThen hne h1 =>
              obtain ⟨h1', hagree1⟩ := ih1 hagree h1
              refine ⟨.ifThen ?_ h1', constJoin_agree_left hagree1⟩
              rw [← he, hval]; exact hne
          | ifElseBranch h0 h2 =>
              obtain ⟨h2', hagree2⟩ := ih2 hagree h2
              refine ⟨.ifElseBranch ?_ h2', ?_⟩
              · rw [← he, hval]; exact h0
              · intro x n hx
                exact hagree2 x n (constJoin_some_iff.mp hx).2
      | .eq a b =>
          cases h with
          | ifThen hne h1 =>
              obtain ⟨h1', hagree1⟩ := ih1 hagree h1
              refine ⟨.ifThen ?_ h1', constJoin_agree_left hagree1⟩
              rw [← he, hval]; exact hne
          | ifElseBranch h0 h2 =>
              obtain ⟨h2', hagree2⟩ := ih2 hagree h2
              refine ⟨.ifElseBranch ?_ h2', ?_⟩
              · rw [← he, hval]; exact h0
              · intro x n hx
                exact hagree2 x n (constJoin_some_iff.mp hx).2
  | repeatN n s ih =>
      induction n generalizing env regs mem trace regs' mem' with
      | zero =>
          cases h
          rw [cpOp_repeatZero]
          exact ⟨.skip, hagree⟩
      | succ n ihn =>
          cases h with
          | repeatSucc h1 h2 =>
              rw [cpOp_repeatSucc]
              obtain ⟨h1', hagree1⟩ := ih hagree h1
              obtain ⟨h2', hagree2⟩ := ihn hagree1 h2
              exact ⟨.seq h1' h2', hagree2⟩

theorem cpOp_complete {tid : Nat} {s : OpStmt}
    {env : ConstEnv} {regs regs' : OpRegs}
    {mem mem' : OpMem} {trace : List SurfAccess}
    (hagree : ConstAgree env regs)
    (h : OpRun tid (cpOp env s).1 regs mem trace regs' mem') :
    OpRun tid s regs mem trace regs' mem' ∧
    ConstAgree (cpOp env s).2 regs' := by
  induction s generalizing env regs mem trace regs' mem' with
  | skip =>
      rw [cpOp_skip] at h
      rw [cpOp_skip]
      cases h
      exact ⟨.skip, hagree⟩
  | assign r e =>
      rw [cpOp_assign] at h
      rw [cpOp_assign]
      cases h
      rw [opEval_cpExpr hagree e]
      constructor
      · show OpRun tid (.assign r e) _ _ _ _ _
        exact .assign
      · exact constAgree_update_assign hagree
  | plainWrite loc e =>
      rw [cpOp_plainWrite] at h
      rw [cpOp_plainWrite]
      cases h
      rw [opEval_cpExpr hagree e]
      constructor
      · show OpRun tid (.plainWrite loc e) _ _ _ _ _
        exact .plainWrite
      · exact hagree
  | plainRead loc r =>
      rw [cpOp_plainRead] at h
      rw [cpOp_plainRead]
      cases h
      exact ⟨.plainRead, constAgree_update_none hagree⟩
  | acquireRead loc r =>
      rw [cpOp_acquireRead] at h
      rw [cpOp_acquireRead]
      cases h
      exact ⟨.acquireRead, constAgree_update_none hagree⟩
  | releaseWrite loc e =>
      rw [cpOp_releaseWrite] at h
      rw [cpOp_releaseWrite]
      cases h
      rw [opEval_cpExpr hagree e]
      constructor
      · show OpRun tid (.releaseWrite loc e) _ _ _ _ _
        exact .releaseWrite
      · exact hagree
  | seq s1 s2 ih1 ih2 =>
      rw [cpOp_seq] at h
      rw [cpOp_seq]
      cases h with
      | seq h1 h2 =>
          obtain ⟨h1', hagree1⟩ := ih1 hagree h1
          obtain ⟨h2', hagree2⟩ := ih2 hagree1 h2
          exact ⟨.seq h1' h2', hagree2⟩
  | ifElse e s1 s2 ih1 ih2 =>
      rw [cpOp_ifElse] at h
      have hval : opEval regs (cpExpr env e) = opEval regs e :=
        opEval_cpExpr hagree e
      match he : cpExpr env e with
      | .lit 0 =>
          have h0 : opEval regs e = 0 := by
            rw [← hval, he]; rfl
          rw [he] at h
          rw [cpOp_ifElse, he]
          obtain ⟨h2, hagree2⟩ := ih2 hagree h
          exact ⟨.ifElseBranch h0 h2, hagree2⟩
      | .lit (n + 1) =>
          have hne : opEval regs e ≠ 0 := by
            rw [← hval, he]; simp [opEval]
          rw [he] at h
          rw [cpOp_ifElse, he]
          obtain ⟨h1, hagree1⟩ := ih1 hagree h
          exact ⟨.ifThen hne h1, hagree1⟩
      | .reg r =>
          rw [he] at h
          rw [cpOp_ifElse, he]
          cases h with
          | ifThen hne h1 =>
              obtain ⟨h1', hagree1⟩ := ih1 hagree h1
              refine ⟨.ifThen ?_ h1', constJoin_agree_left hagree1⟩
              rw [← hval, he]; exact hne
          | ifElseBranch h0 h2 =>
              obtain ⟨h2', hagree2⟩ := ih2 hagree h2
              refine ⟨.ifElseBranch ?_ h2', ?_⟩
              · rw [← hval, he]; exact h0
              · intro x n hx
                exact hagree2 x n (constJoin_some_iff.mp hx).2
      | .add a b =>
          rw [he] at h
          rw [cpOp_ifElse, he]
          cases h with
          | ifThen hne h1 =>
              obtain ⟨h1', hagree1⟩ := ih1 hagree h1
              refine ⟨.ifThen ?_ h1', constJoin_agree_left hagree1⟩
              rw [← hval, he]; exact hne
          | ifElseBranch h0 h2 =>
              obtain ⟨h2', hagree2⟩ := ih2 hagree h2
              refine ⟨.ifElseBranch ?_ h2', ?_⟩
              · rw [← hval, he]; exact h0
              · intro x n hx
                exact hagree2 x n (constJoin_some_iff.mp hx).2
      | .eq a b =>
          rw [he] at h
          rw [cpOp_ifElse, he]
          cases h with
          | ifThen hne h1 =>
              obtain ⟨h1', hagree1⟩ := ih1 hagree h1
              refine ⟨.ifThen ?_ h1', constJoin_agree_left hagree1⟩
              rw [← hval, he]; exact hne
          | ifElseBranch h0 h2 =>
              obtain ⟨h2', hagree2⟩ := ih2 hagree h2
              refine ⟨.ifElseBranch ?_ h2', ?_⟩
              · rw [← hval, he]; exact h0
              · intro x n hx
                exact hagree2 x n (constJoin_some_iff.mp hx).2
  | repeatN n s ih =>
      induction n generalizing env regs mem trace regs' mem' with
      | zero =>
          rw [cpOp_repeatZero] at h
          rw [cpOp_repeatZero]
          cases h
          exact ⟨.repeatZero, hagree⟩
      | succ n ihn =>
          rw [cpOp_repeatSucc] at h
          rw [cpOp_repeatSucc]
          cases h with
          | seq h1 h2 =>
              obtain ⟨h1', hagree1⟩ := ih hagree h1
              obtain ⟨h2', hagree2⟩ := ihn hagree1 h2
              exact ⟨.repeatSucc h1' h2', hagree2⟩

/-- Constant propagation preserves runs exactly,
    from any agreeing environment. -/
theorem cpOp_run_iff {tid : Nat} {s : OpStmt}
    {env : ConstEnv} {regs regs' : OpRegs}
    {mem mem' : OpMem} {trace : List SurfAccess}
    (hagree : ConstAgree env regs) :
    OpRun tid (cpOp env s).1 regs mem trace regs' mem' ↔
    OpRun tid s regs mem trace regs' mem' :=
  ⟨fun h => (cpOp_complete hagree h).1,
   fun h => (cpOp_sound hagree h).1⟩

/-- From the empty environment every register is
    unknown, so agreement is free. -/
theorem constAgree_empty (regs : OpRegs) :
    ConstAgree (fun _ => none) regs := by
  intro r n h; cases h

/-- Example: a constant assigned, propagated
    through arithmetic into a write and a branch,
    with the dead branch removed. -/
example :
    (cpOp (fun _ => none)
      (.seq (.assign 0 (.lit 2))
        (.seq (.assign 1 (.add (.reg 0) (.lit 3)))
          (.ifElse (.eq (.reg 1) (.lit 5))
            (.plainWrite 9 (.reg 1))
            (.plainWrite 9 (.lit 0)))))).1 =
    .seq (.assign 0 (.lit 2))
      (.seq (.assign 1 (.lit 5)) (.plainWrite 9 (.lit 5))) := by
  simp [cpOp, cpExpr, constJoin, constUpdate, exprConst,
    optFoldAdd, optFoldEq]

/-- Example: a read kills the known constant, so
    the later use is not folded. -/
example :
    (cpOp (fun _ => none)
      (.seq (.assign 0 (.lit 2))
        (.seq (.plainRead 7 0)
          (.assign 1 (.add (.reg 0) (.lit 3)))))).2 0 =
      none := by
  simp [cpOp, cpExpr, constJoin, constUpdate, exprConst]

/-- Example: branches that agree on a constant
    keep it at the join; branches that disagree
    lose it. -/
example :
    (cpOp (fun _ => none)
      (.ifElse (.reg 3)
        (.assign 0 (.lit 4)) (.assign 0 (.lit 4)))).2 0 =
      some 4 ∧
    (cpOp (fun _ => none)
      (.ifElse (.reg 3)
        (.assign 0 (.lit 4)) (.assign 0 (.lit 5)))).2 0 =
      none := by
  simp [cpOp, cpExpr, constJoin, constUpdate, exprConst]



end XPhageCore
