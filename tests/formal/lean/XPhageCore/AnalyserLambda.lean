/- XPhage formal core — AnalyserLambda: lambda
   capture regions.
   New layer module; imports the analyser summary
   layer (callee summaries) above it. -/

import XPhageCore.AnalyserSummary

namespace XPhageCore

/- ── Analyser lambda core: capture regions ──────────

   Research grounding (ideas in XPhage's own form, no
   code copied): Tofte & Talpin, "Implementation of
   the Typed Call-by-Value λ-calculus using a Stack
   of Regions", POPL 1994 — all runtime values,
   including function closures, live in regions, and
   region/effect inference decides where they may be
   allocated and when a region may be deallocated;
   a closure is a first-class region value, so what
   its body stores beyond the call and what region
   its result lives in are part of its summary,
   exactly the `LambdaRegion` vocabulary
   (`stores_params`, `return_params`,
   `return_fresh`) `lambda_region_summary` infers.
   Talpin & Jouvelot, "Polymorphic Type, Region and
   Effect Inference", JFP 1992 — a function's effect
   is polymorphic in the closures supplied to it;
   here a pulse that passes a parameter to its
   closure parameter records the conditional
   `stores_params_via_closure`, and the closure
   supplied at the call site decides.  Minamide,
   Morrisett & Harper, "Typed Closure Conversion",
   POPL 1996 — closure conversion separates code
   from data: a function with free variables becomes
   code abstracted over an environment holding
   exactly those free variables, which is the
   capture analysis `collect_free_vars` and
   `check_lambda` perform (snapshot order, by
   value, qualifiers stripped so the environment
   owns copies, never references into the caller's
   storage).  Pnueli, Siegel & Singerman, TACAS
   1998, grounds the linkage table below, as in the
   join, loan, placeholder, scope and summary
   layers.

   Why this gap, and why it is honestly provable:
   the summary layer left the non-monotone summary
   fields — the closure-return, parameter-field,
   self-field and returned-receiver summaries and
   `stores_params_via_closure` — to this layer,
   because they are built on the pulse summary
   vocabulary.  Reading `lambda_summaries.cpp`, the
   lambda half of the analyser is three pure
   computations over a visible body.  Capture
   analysis is free-variable collection with
   lexical scope: parameters, sequential
   declarations, `for`/`probe`/`vortex` bindings
   bind, a member access reads only its root, a
   nested closure contributes its own captures as
   references here, and a pulse/`absorb` boundary
   contributes nothing; the collected names are
   then classified against the symbol table — only
   a variable of known type from the same boundary
   (or global storage) is captured, a forge field
   default may capture only globals, and the
   failures are XP2062/XP2060.  The region summary
   is an alias scan: each name may hold a set of
   parameter indices, a declaration or rebinding
   replaces the alias with the value flow of its
   initializer, and storing, calling, capturing or
   returning records exactly the parameter indices
   that flow into that position — anything
   unprovable (an unknown callee, an unresolvable
   supplied closure, a non-builtin method) marks
   the parameter stored, never guessed safe.  The
   capsule decision then reads the summary: a
   capsule aggregate handed to a storing or unknown
   closure, or forwarded through a closure
   parameter to a storing or unresolvable closure,
   escapes (XP3009); a reading closure, a scalar,
   an outer-region value and a call outside a
   capsule do not.  Those three computations are
   what this layer mechanizes.

   What this layer adds: the capture fragment
   (`CapExpr`, binary-encoded children so concrete
   examples compute), free-variable collection
   (`freeVars`) with its exact inductive reading
   (`FreeIn`, `mem_freeVars_iff`), duplicate-free
   snapshot order (`capturesOf`), and the capture
   classification (`classifyCapture`) with its
   exact verdict conditions and codes; the value
   flow of a lambda body (`ValExpr`, `valueIdx`,
   `selectFlow` — scalar reads flow nothing, member
   reads flow their root, a summarised call flows
   exactly its returned-parameter arguments) and
   the alias scan (`LamStmt`, `scanLam`,
   `lambdaRegion`) with exact store/return
   conditions per action, alias-through-declaration
   and rebinding-kills-alias; the conditional
   store through a closure parameter
   (`viaClosureBad`: safe exactly when every
   supplied closure is visible and non-storing at
   the forwarded position); visible-lambda
   resolution (`LamSource`, `visibleId` — literal,
   let-bound, spawn-field and returned closures
   resolve, a parameter-forwarded closure and a
   forge field default do not), the closure-return
   summary (`returnLambdaId`: known exactly when
   every return path yields the same visible
   lambda) and the element-field merge by
   intersection (`mergeElem`); and the capsule
   escape decision (`capsuleEscape`) with its
   exact conditions.

   Headline facts, proved for every fragment body:
   a name is collected exactly when it is free in
   the inductive reading, a bound name is never
   free, enlarging the bound set only shrinks the
   free set, and a nested closure's captures are
   references in the enclosing body exactly when
   they are free in the inner body and unbound
   outside — capture is transitive and shadowing
   is exact.  A name is captured exactly when it
   is free, resolves to a variable of known type,
   and is global or same-boundary outside a field
   default; no parameter is ever captured.  In the
   region scan, a parameter is stored exactly when
   its index flows into a store, an unknown or
   storing call, a nested capture, a mutating or
   non-builtin method, or a conditional
   via-closure forward whose supplied closure is
   storing or unresolvable; rebinding a name to a
   fresh value kills its alias, and a field store
   into a tracked root stores nothing beyond the
   call.  The capsule decision is exact: escape
   exactly for an aggregate allocated at or inside
   the capsule handed to a storing, unknown or
   conditionally-storing closure.

   Honest scope: the fragment bodies, the symbol
   resolution behind `classifyCapture`, which
   callees are known, builtin or scalar-reading,
   and which closure a binding, field or call
   visibly holds are inputs from the C++ front
   half, as direct facts and call sites were the
   summary layer's inputs.  Type inference for
   closure parameters and returns (XP2060/XP2065
   beyond the capture verdicts), the
   `thread_share` class, Send/Sync capture checks
   (XP3016/XP3019), `stores_params_into` region
   targets, and place-suffix construction remain
   unmechanized.  A forge field default closure is
   not tracked as a visible lambda by the C++
   analyser, so calling one in a capsule is
   conservative (XP3009) even when it only reads;
   the linkage table pins that behaviour as it
   stands.  The linkage is a corpus differential
   over generated shapes, not a refinement proof
   over all programs.  Not a whole-language or
   Rust-level claim; the limitations section
   stays. -/

/-- The capture fragment: the expression shapes
    `collect_free_vars` distinguishes.  Children are
    binary-encoded (`both`) so concrete examples
    compute by `decide`; a statement sequence is a
    `both` of its statements, a block is its
    statements with declarations nested as `letE`
    (a declaration binds for the rest of its block
    only, which the nesting makes structural), and
    probe arms are `arm` nodes under a `both`.
    `lam` is a nested closure: it contributes its
    own captures as references here.  `boundary` is
    a pulse/`absorb` boundary, whose free variables
    are not this closure's captures. -/
inductive CapExpr where
  | var (name : String)
  | lit
  | both (a b : CapExpr)
  | member (e : CapExpr)
  | letE (name : String) (init rest : CapExpr)
  | letTup (names : List String) (init rest : CapExpr)
  | forE (name : String) (iter body : CapExpr)
  | probe (scrut arms : CapExpr)
  | arm (names : List String) (body : CapExpr)
  | vortex (name : String) (scrut body : CapExpr)
  | scan (name : String)
  | lam (params : List String) (body : CapExpr)
  | boundary
  deriving DecidableEq, Repr

/-- Free-variable collection, as `collect_free_vars`
    walks the body with its scope stack (flattened
    to the bound-name list; membership is the same):
    an identifier or `scan` target is a candidate
    when unbound, a member access reads only its
    root, a declaration's initializer is walked
    before the name binds, `for`/`probe`/`vortex`
    bindings bind in their bodies only, a nested
    closure contributes its captures that are
    unbound here, and a boundary contributes
    nothing. -/
def freeVars (bound : List String) : CapExpr → List String
  | .var x => if x ∈ bound then [] else [x]
  | .lit => []
  | .both a b => freeVars bound a ++ freeVars bound b
  | .member e => freeVars bound e
  | .letE x init rest =>
      freeVars bound init ++ freeVars (x :: bound) rest
  | .letTup xs init rest =>
      freeVars bound init ++ freeVars (xs ++ bound) rest
  | .forE x iter body =>
      freeVars bound iter ++ freeVars (x :: bound) body
  | .probe scrut arms =>
      freeVars bound scrut ++ freeVars bound arms
  | .arm xs body => freeVars (xs ++ bound) body
  | .vortex x scrut body =>
      freeVars bound scrut ++ freeVars (x :: bound) body
  | .scan x => if x ∈ bound then [] else [x]
  | .lam params body =>
      (freeVars params body).filter
        (fun x => decide (x ∉ bound))
  | .boundary => []

/-- The inductive reading of freeness: `FreeIn bound
    e x` says `x` occurs free in `e` under the bound
    names, rule by rule as `collect_free_vars`
    walks. -/
inductive FreeIn : List String → CapExpr → String → Prop where
  | var {bound : List String} {x : String}
      (h : x ∉ bound) : FreeIn bound (.var x) x
  | bothL {bound : List String} {a b : CapExpr} {x : String}
      (h : FreeIn bound a x) : FreeIn bound (.both a b) x
  | bothR {bound : List String} {a b : CapExpr} {x : String}
      (h : FreeIn bound b x) : FreeIn bound (.both a b) x
  | member {bound : List String} {e : CapExpr} {x : String}
      (h : FreeIn bound e x) : FreeIn bound (.member e) x
  | letInit {bound : List String} {y : String}
      {init rest : CapExpr} {x : String}
      (h : FreeIn bound init x) :
      FreeIn bound (.letE y init rest) x
  | letRest {bound : List String} {y : String}
      {init rest : CapExpr} {x : String}
      (h : FreeIn (y :: bound) rest x) :
      FreeIn bound (.letE y init rest) x
  | letTupInit {bound : List String} {ys : List String}
      {init rest : CapExpr} {x : String}
      (h : FreeIn bound init x) :
      FreeIn bound (.letTup ys init rest) x
  | letTupRest {bound : List String} {ys : List String}
      {init rest : CapExpr} {x : String}
      (h : FreeIn (ys ++ bound) rest x) :
      FreeIn bound (.letTup ys init rest) x
  | forIter {bound : List String} {y : String}
      {iter body : CapExpr} {x : String}
      (h : FreeIn bound iter x) :
      FreeIn bound (.forE y iter body) x
  | forBody {bound : List String} {y : String}
      {iter body : CapExpr} {x : String}
      (h : FreeIn (y :: bound) body x) :
      FreeIn bound (.forE y iter body) x
  | probeScrut {bound : List String} {scrut arms : CapExpr}
      {x : String} (h : FreeIn bound scrut x) :
      FreeIn bound (.probe scrut arms) x
  | probeArms {bound : List String} {scrut arms : CapExpr}
      {x : String} (h : FreeIn bound arms x) :
      FreeIn bound (.probe scrut arms) x
  | arm {bound : List String} {ys : List String}
      {body : CapExpr} {x : String}
      (h : FreeIn (ys ++ bound) body x) :
      FreeIn bound (.arm ys body) x
  | vortexScrut {bound : List String} {y : String}
      {scrut body : CapExpr} {x : String}
      (h : FreeIn bound scrut x) :
      FreeIn bound (.vortex y scrut body) x
  | vortexBody {bound : List String} {y : String}
      {scrut body : CapExpr} {x : String}
      (h : FreeIn (y :: bound) body x) :
      FreeIn bound (.vortex y scrut body) x
  | scan {bound : List String} {x : String}
      (h : x ∉ bound) : FreeIn bound (.scan x) x
  | lam {bound params : List String} {body : CapExpr}
      {x : String} (hfree : FreeIn params body x)
      (hbound : x ∉ bound) :
      FreeIn bound (.lam params body) x

/-- Collection is exact: a name is collected exactly
    when it is free in the inductive reading. -/
theorem mem_freeVars_iff {bound : List String}
    {e : CapExpr} {x : String} :
    x ∈ freeVars bound e ↔ FreeIn bound e x := by
  induction e generalizing bound with
  | var y =>
      by_cases h : y ∈ bound
      · simp [freeVars, h]
        intro hf
        cases hf with
        | var hnot => exact absurd h hnot
      · simp only [freeVars, if_neg h, List.mem_singleton]
        constructor
        · intro heq
          subst heq
          exact .var h
        · intro hf
          cases hf with
          | var _ => rfl
  | lit =>
      simp [freeVars]
      intro hf
      cases hf
  | both a b iha ihb =>
      simp only [freeVars, List.mem_append, iha, ihb]
      constructor
      · rintro (h | h)
        · exact .bothL h
        · exact .bothR h
      · intro hf
        cases hf with
        | bothL h => exact Or.inl h
        | bothR h => exact Or.inr h
  | member e ih =>
      simp only [freeVars, ih]
      constructor
      · exact .member
      · intro hf
        cases hf with
        | member h => exact h
  | letE y init rest ihinit ihrest =>
      simp only [freeVars, List.mem_append, ihinit, ihrest]
      constructor
      · rintro (h | h)
        · exact .letInit h
        · exact .letRest h
      · intro hf
        cases hf with
        | letInit h => exact Or.inl h
        | letRest h => exact Or.inr h
  | letTup ys init rest ihinit ihrest =>
      simp only [freeVars, List.mem_append, ihinit, ihrest]
      constructor
      · rintro (h | h)
        · exact .letTupInit h
        · exact .letTupRest h
      · intro hf
        cases hf with
        | letTupInit h => exact Or.inl h
        | letTupRest h => exact Or.inr h
  | forE y iter body ihiter ihbody =>
      simp only [freeVars, List.mem_append, ihiter, ihbody]
      constructor
      · rintro (h | h)
        · exact .forIter h
        · exact .forBody h
      · intro hf
        cases hf with
        | forIter h => exact Or.inl h
        | forBody h => exact Or.inr h
  | probe scrut arms ihscrut iharms =>
      simp only [freeVars, List.mem_append, ihscrut, iharms]
      constructor
      · rintro (h | h)
        · exact .probeScrut h
        · exact .probeArms h
      · intro hf
        cases hf with
        | probeScrut h => exact Or.inl h
        | probeArms h => exact Or.inr h
  | arm ys body ih =>
      simp only [freeVars, ih]
      constructor
      · exact .arm
      · intro hf
        cases hf with
        | arm h => exact h
  | vortex y scrut body ihscrut ihbody =>
      simp only [freeVars, List.mem_append, ihscrut, ihbody]
      constructor
      · rintro (h | h)
        · exact .vortexScrut h
        · exact .vortexBody h
      · intro hf
        cases hf with
        | vortexScrut h => exact Or.inl h
        | vortexBody h => exact Or.inr h
  | scan y =>
      by_cases h : y ∈ bound
      · simp [freeVars, h]
        intro hf
        cases hf with
        | scan hnot => exact absurd h hnot
      · simp only [freeVars, if_neg h, List.mem_singleton]
        constructor
        · intro heq
          subst heq
          exact .scan h
        · intro hf
          cases hf with
          | scan _ => rfl
  | lam params body ih =>
      simp only [freeVars, List.mem_filter,
        decide_eq_true_eq, ih]
      constructor
      · rintro ⟨hfree, hbound⟩
        exact .lam hfree hbound
      · intro hf
        cases hf with
        | lam hfree hbound => exact ⟨hfree, hbound⟩
  | boundary =>
      simp [freeVars]
      intro hf
      cases hf

/-- A bound name is never free: shadowing by a
    parameter, declaration or pattern binding is
    exact, at every nesting depth. -/
theorem not_freeIn_of_mem {bound : List String}
    {e : CapExpr} {x : String} (h : x ∈ bound) :
    ¬ FreeIn bound e x := by
  induction e generalizing bound with
  | var y =>
      intro hf
      cases hf with
      | var hnot => exact hnot h
  | lit => intro hf; cases hf
  | both a b iha ihb =>
      intro hf
      cases hf with
      | bothL hf => exact iha h hf
      | bothR hf => exact ihb h hf
  | member e ih =>
      intro hf
      cases hf with
      | member hf => exact ih h hf
  | letE y init rest ihinit ihrest =>
      intro hf
      cases hf with
      | letInit hf => exact ihinit h hf
      | letRest hf =>
          exact ihrest (List.mem_cons_of_mem y h) hf
  | letTup ys init rest ihinit ihrest =>
      intro hf
      cases hf with
      | letTupInit hf => exact ihinit h hf
      | letTupRest hf =>
          exact ihrest
            (List.mem_append_right ys h) hf
  | forE y iter body ihiter ihbody =>
      intro hf
      cases hf with
      | forIter hf => exact ihiter h hf
      | forBody hf =>
          exact ihbody (List.mem_cons_of_mem y h) hf
  | probe scrut arms ihscrut iharms =>
      intro hf
      cases hf with
      | probeScrut hf => exact ihscrut h hf
      | probeArms hf => exact iharms h hf
  | arm ys body ih =>
      intro hf
      cases hf with
      | arm hf =>
          exact ih (List.mem_append_right ys h) hf
  | vortex y scrut body ihscrut ihbody =>
      intro hf
      cases hf with
      | vortexScrut hf => exact ihscrut h hf
      | vortexBody hf =>
          exact ihbody (List.mem_cons_of_mem y h) hf
  | scan y =>
      intro hf
      cases hf with
      | scan hnot => exact hnot h
  | lam params body _ =>
      intro hf
      cases hf with
      | lam _ hbound => exact hbound h
  | boundary => intro hf; cases hf

/-- Appending the same names preserves subset. -/
theorem subset_append_left {bound bound' : List String}
    (ys : List String) (hsub : bound ⊆ bound') :
    ys ++ bound ⊆ ys ++ bound' := by
  intro x hx
  rw [List.mem_append] at hx ⊢
  cases hx with
  | inl h => exact Or.inl h
  | inr h => exact Or.inr (hsub h)

/-- Freeness is antitone in the bound set: binding
    more names can only remove free occurrences. -/
theorem freeIn_of_subset {bound bound' : List String}
    {e : CapExpr} {x : String}
    (hsub : bound ⊆ bound') (hf : FreeIn bound' e x) :
    FreeIn bound e x := by
  induction e generalizing bound bound' with
  | var y =>
      cases hf with
      | var hnot => exact .var (fun h => hnot (hsub h))
  | lit => cases hf
  | both a b iha ihb =>
      cases hf with
      | bothL hf => exact .bothL (iha hsub hf)
      | bothR hf => exact .bothR (ihb hsub hf)
  | member e ih =>
      cases hf with
      | member hf => exact .member (ih hsub hf)
  | letE y init rest ihinit ihrest =>
      cases hf with
      | letInit hf => exact .letInit (ihinit hsub hf)
      | letRest hf =>
          exact .letRest
            (ihrest (List.cons_subset_cons y hsub) hf)
  | letTup ys init rest ihinit ihrest =>
      cases hf with
      | letTupInit hf =>
          exact .letTupInit (ihinit hsub hf)
      | letTupRest hf =>
          exact .letTupRest
            (ihrest (subset_append_left ys hsub) hf)
  | forE y iter body ihiter ihbody =>
      cases hf with
      | forIter hf => exact .forIter (ihiter hsub hf)
      | forBody hf =>
          exact .forBody
            (ihbody (List.cons_subset_cons y hsub) hf)
  | probe scrut arms ihscrut iharms =>
      cases hf with
      | probeScrut hf =>
          exact .probeScrut (ihscrut hsub hf)
      | probeArms hf =>
          exact .probeArms (iharms hsub hf)
  | arm ys body ih =>
      cases hf with
      | arm hf =>
          exact .arm
            (ih (subset_append_left ys hsub) hf)
  | vortex y scrut body ihscrut ihbody =>
      cases hf with
      | vortexScrut hf =>
          exact .vortexScrut (ihscrut hsub hf)
      | vortexBody hf =>
          exact .vortexBody
            (ihbody (List.cons_subset_cons y hsub) hf)
  | scan y =>
      cases hf with
      | scan hnot => exact .scan (fun h => hnot (hsub h))
  | lam params body _ =>
      cases hf with
      | lam hfree hbound =>
          exact .lam hfree (fun h => hbound (hsub h))
  | boundary => cases hf

/-- Enlarging the bound set only shrinks the
    collected free variables. -/
theorem freeVars_subset_of_subset
    {bound bound' : List String} {e : CapExpr}
    (hsub : bound ⊆ bound') :
    freeVars bound' e ⊆ freeVars bound e := by
  intro x hx
  rw [mem_freeVars_iff] at hx ⊢
  exact freeIn_of_subset hsub hx

/-- A nested closure's captures are references in
    the enclosing body exactly when they are free in
    the inner body and unbound outside: capture is
    transitive through nesting. -/
theorem mem_freeVars_lam {bound params : List String}
    {body : CapExpr} {x : String} :
    x ∈ freeVars bound (.lam params body) ↔
      FreeIn params body x ∧ x ∉ bound := by
  rw [mem_freeVars_iff]
  constructor
  · intro hf
    cases hf with
    | lam hfree hbound => exact ⟨hfree, hbound⟩
  · rintro ⟨hfree, hbound⟩
    exact .lam hfree hbound

/-- A declaration binds for its rest only: its
    initializer sees the outer binding, and the name
    does not leak past the declaration. -/
theorem freeVars_letE_self {bound : List String}
    {x : String} (h : x ∉ bound) :
    x ∈ freeVars bound (.letE x (.var x) (.var x)) ∧
      x ∉ freeVars (x :: bound) (.var x) := by
  constructor
  · rw [mem_freeVars_iff]
    exact .letInit (.var h)
  · simp [freeVars]

/-- Concrete capture shapes, by computation: a
    parameter shadows the outer name, a nested
    closure captures transitively, a `for` variable
    and a probe binding are not captures, and a
    boundary contributes nothing. -/
theorem captureShapes :
    freeVars [] (.lam ["n"] (.var "n")) = [] ∧
    freeVars [] (.lam ["x"]
      (.both (.var "n") (.var "x"))) = ["n"] ∧
    freeVars ["n"] (.lam ["x"]
      (.lam ["y"] (.both (.var "n") (.var "y")))) = [] ∧
    freeVars [] (.lam ["x"]
      (.lam ["y"] (.var "n"))) = ["n"] ∧
    freeVars [] (.forE "x" (.var "xs") (.var "x")) =
      ["xs"] ∧
    freeVars [] (.probe (.var "o")
      (.arm ["v"] (.var "v"))) = ["o"] ∧
    freeVars [] (.both (.var "a") .boundary) = ["a"] := by
  decide

/- ── Snapshot order: duplicate-free captures ────────

   `collect_free_vars` records each candidate once,
   in first-occurrence order (`seen` in the C++), and
   `check_lambda` annotates that order as the
   snapshot order every backend reads. -/

/-- First-occurrence deduplication, with the seen
    set threaded: keep a name the first time it
    occurs, drop later occurrences. -/
def dedupGo (seen : List String) :
    List String → List String
  | [] => []
  | x :: xs =>
      if x ∈ seen then dedupGo seen xs
      else x :: dedupGo (x :: seen) xs

/-- First-occurrence deduplication. -/
def dedupFirst (l : List String) : List String :=
  dedupGo [] l

theorem mem_dedupGo {seen l : List String}
    {x : String} :
    x ∈ dedupGo seen l ↔ x ∈ l ∧ x ∉ seen := by
  induction l generalizing seen with
  | nil => simp [dedupGo]
  | cons y ys ih =>
      by_cases hy : y ∈ seen
      · rw [dedupGo, if_pos hy, ih]
        constructor
        · rintro ⟨h, hnot⟩
          exact ⟨List.mem_cons_of_mem y h, hnot⟩
        · rintro ⟨h, hnot⟩
          cases h with
          | head => exact absurd hy hnot
          | tail _ h => exact ⟨h, hnot⟩
      · rw [dedupGo, if_neg hy]
        simp only [List.mem_cons, ih, List.mem_cons,
          not_or]
        constructor
        · rintro (rfl | ⟨h, -, hnot⟩)
          · exact ⟨Or.inl rfl, hy⟩
          · exact ⟨Or.inr h, hnot⟩
        · rintro ⟨h, hnot⟩
          cases h with
          | inl heq => exact Or.inl heq
          | inr h =>
              by_cases heq : x = y
              · exact Or.inl heq
              · exact Or.inr ⟨h, heq, hnot⟩

theorem mem_dedupFirst {l : List String} {x : String} :
    x ∈ dedupFirst l ↔ x ∈ l := by
  rw [dedupFirst, mem_dedupGo]
  simp

theorem nodup_dedupGo (seen l : List String) :
    (dedupGo seen l).Nodup ∧
      ∀ y ∈ seen, y ∉ dedupGo seen l := by
  induction l generalizing seen with
  | nil => simp [dedupGo]
  | cons x xs ih =>
      by_cases hx : x ∈ seen
      · rw [dedupGo, if_pos hx]
        exact ih seen
      · rw [dedupGo, if_neg hx]
        obtain ⟨hnodup, hseen⟩ := ih (x :: seen)
        rw [List.nodup_cons]
        refine ⟨⟨hseen x (by simp), hnodup⟩, ?_⟩
        intro y hy hmem
        cases hmem with
        | head => exact hx hy
        | tail _ hmem =>
            exact hseen y (List.mem_cons_of_mem x hy)
              hmem

theorem nodup_dedupFirst (l : List String) :
    (dedupFirst l).Nodup :=
  (nodup_dedupGo [] l).1

/-- The capture list of a body under its parameters,
    in snapshot order: free variables, each once. -/
def capturesOf (params : List String) (body : CapExpr) :
    List String :=
  dedupFirst (freeVars params body)

theorem mem_capturesOf {params : List String}
    {body : CapExpr} {x : String} :
    x ∈ capturesOf params body ↔ FreeIn params body x := by
  rw [capturesOf, mem_dedupFirst, mem_freeVars_iff]

theorem nodup_capturesOf (params : List String)
    (body : CapExpr) : (capturesOf params body).Nodup :=
  nodup_dedupFirst _

/-- No parameter is ever captured: parameters are
    bound in the body. -/
theorem not_mem_capturesOf_param {params : List String}
    {body : CapExpr} {x : String} (h : x ∈ params) :
    x ∉ capturesOf params body := by
  rw [mem_capturesOf]
  exact not_freeIn_of_mem h

/- ── Capture classification ─────────────────────────

   `check_lambda` classifies each collected free
   name against the symbol table: an unresolved
   name or a non-variable (pulse, type) is skipped;
   a forge field default closure may capture only
   global storage (XP2062 otherwise); a non-global
   variable from another boundary cannot be
   captured (XP2062); a variable whose type is not
   known cannot be snapshotted (XP2060); anything
   else is captured by value, with the source
   binding's qualifier stripped so the environment
   owns a copy.  The checks run in that order. -/

/-- What a collected name resolves to, reduced to
    the fields classification reads.  `qual` is the
    source binding's qualifier, in the summary
    layer's argument-mode vocabulary. -/
structure CapSym where
  isVariable : Bool
  globalStorage : Bool
  boundary : Nat
  typeKnown : Bool
  qual : SumArgMode
  deriving DecidableEq, Repr

/-- The classification verdict for one collected
    name. -/
inductive CapVerdict where
  | capture
  | skip
  | fieldDefault
  | crossBoundary
  | unknownType
  deriving DecidableEq, Repr

/-- Classification, in `check_lambda`'s check
    order: skip, field default, boundary, type. -/
def classifyCapture (inFieldDefault : Bool)
    (curBoundary : Nat) : Option CapSym → CapVerdict
  | none => .skip
  | some s =>
      if !s.isVariable then .skip
      else if inFieldDefault && !s.globalStorage then
        .fieldDefault
      else if !s.globalStorage &&
          s.boundary ≠ curBoundary then
        .crossBoundary
      else if !s.typeKnown then .unknownType
      else .capture

/-- The diagnostic code of a verdict, if any. -/
def capVerdictCode : CapVerdict → Option Nat
  | .capture => none
  | .skip => none
  | .fieldDefault => some 2062
  | .crossBoundary => some 2062
  | .unknownType => some 2060

theorem classifyCapture_none (inFieldDefault : Bool)
    (curBoundary : Nat) :
    classifyCapture inFieldDefault curBoundary none =
      .skip := rfl

theorem classifyCapture_not_variable
    {inFieldDefault : Bool} {curBoundary : Nat}
    {s : CapSym} (h : s.isVariable = false) :
    classifyCapture inFieldDefault curBoundary
        (some s) = .skip := by
  simp [classifyCapture, h]

/-- Capture is exact: a name is captured exactly
    when it resolves to a variable of known type
    that is global storage, or same-boundary outside
    a field default. -/
theorem classifyCapture_eq_capture_iff
    {inFieldDefault : Bool} {curBoundary : Nat}
    {s : CapSym} :
    classifyCapture inFieldDefault curBoundary
        (some s) = .capture ↔
      s.isVariable = true ∧ s.typeKnown = true ∧
        (s.globalStorage = true ∨
          (inFieldDefault = false ∧
            s.boundary = curBoundary)) := by
  unfold classifyCapture
  by_cases hv : s.isVariable = true
  · by_cases hg : s.globalStorage = true
    · by_cases ht : s.typeKnown = true
      · simp [hv, hg, ht]
      · simp [hv, hg, ht]
    · by_cases hf : inFieldDefault = true
      · simp [hv, hg, hf]
      · by_cases hb : s.boundary = curBoundary
        · by_cases ht : s.typeKnown = true
          · simp [hv, hg, hf, hb, ht]
          · simp [hv, hg, hf, hb, ht]
        · simp [hv, hg, hf, hb]
  · simp [hv]

/-- Global storage is capturable from anywhere,
    including a forge field default, exactly when
    it is a variable of known type. -/
theorem classifyCapture_global
    {inFieldDefault : Bool} {curBoundary : Nat}
    {s : CapSym} (hv : s.isVariable = true)
    (hg : s.globalStorage = true)
    (ht : s.typeKnown = true) :
    classifyCapture inFieldDefault curBoundary
        (some s) = .capture := by
  rw [classifyCapture_eq_capture_iff]
  exact ⟨hv, ht, Or.inl hg⟩

/-- The field-default check runs first: a
    non-global variable in a field default is
    XP2062 whatever its boundary or type. -/
theorem classifyCapture_fieldDefault
    {curBoundary : Nat} {s : CapSym}
    (hv : s.isVariable = true)
    (hg : s.globalStorage = false) :
    classifyCapture true curBoundary (some s) =
        .fieldDefault ∧
      capVerdictCode .fieldDefault = some 2062 := by
  constructor
  · simp [classifyCapture, hv, hg]
  · rfl

/-- The boundary check runs before the type check:
    a non-global variable from another boundary is
    XP2062 even when its type is also unknown. -/
theorem classifyCapture_crossBoundary
    {curBoundary : Nat} {s : CapSym}
    (hv : s.isVariable = true)
    (hg : s.globalStorage = false)
    (hb : s.boundary ≠ curBoundary) :
    classifyCapture false curBoundary (some s) =
        .crossBoundary ∧
      capVerdictCode .crossBoundary = some 2062 := by
  constructor
  · simp [classifyCapture, hv, hg, hb]
  · rfl

/-- A same-boundary variable of unknown type is
    XP2060: it cannot be snapshotted. -/
theorem classifyCapture_unknownType
    {curBoundary : Nat} {s : CapSym}
    (hv : s.isVariable = true)
    (hg : s.globalStorage = false)
    (hb : s.boundary = curBoundary)
    (ht : s.typeKnown = false) :
    classifyCapture false curBoundary (some s) =
        .unknownType ∧
      capVerdictCode .unknownType = some 2060 := by
  constructor
  · simp [classifyCapture, hv, hg, hb, ht]
  · rfl

/-- The qualifier recorded for a capture: snapshots
    are owned copies, so `ref`/`mut_ref`/`own` on
    the source binding never leaks into the capture
    encoding. -/
def captureQual (_s : CapSym) : SumArgMode := .value

theorem captureQual_value (s : CapSym) :
    captureQual s = .value := rfl


/-- Filtering keeps a list duplicate-free. -/
theorem nodup_filter {α : Type} (p : α → Bool)
    {l : List α} (h : l.Nodup) : (l.filter p).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      rw [List.nodup_cons] at h
      by_cases hp : p x = true
      · rw [List.filter_cons_of_pos hp, List.nodup_cons]
        exact ⟨fun hmem =>
          h.1 (List.mem_filter.mp hmem).1, ih h.2⟩
      · rw [List.filter_cons_of_neg hp]
        exact ih h.2

/-- The captures of a lambda: its free names, in
    snapshot order, that classify as captures.
    Resolution of a name to its symbol is the C++
    front half's input. -/
def lambdaCaptures (resolve : String → Option CapSym)
    (inFieldDefault : Bool) (curBoundary : Nat)
    (params : List String) (body : CapExpr) :
    List String :=
  (capturesOf params body).filter (fun x =>
    decide (classifyCapture inFieldDefault
      curBoundary (resolve x) = .capture))

/-- A name is captured exactly when it is free in
    the body and classifies as a capture. -/
theorem mem_lambdaCaptures_iff
    {resolve : String → Option CapSym}
    {inFieldDefault : Bool} {curBoundary : Nat}
    {params : List String} {body : CapExpr}
    {x : String} :
    x ∈ lambdaCaptures resolve inFieldDefault
        curBoundary params body ↔
      FreeIn params body x ∧
        classifyCapture inFieldDefault curBoundary
          (resolve x) = .capture := by
  simp only [lambdaCaptures, List.mem_filter,
    decide_eq_true_eq, mem_capturesOf]

/-- Captures are duplicate-free, as the snapshot
    order requires. -/
theorem nodup_lambdaCaptures
    (resolve : String → Option CapSym)
    (inFieldDefault : Bool) (curBoundary : Nat)
    (params : List String) (body : CapExpr) :
    (lambdaCaptures resolve inFieldDefault
      curBoundary params body).Nodup := by
  unfold lambdaCaptures
  exact nodup_filter _ (nodup_capturesOf _ _)

/-- No parameter is captured, whatever it resolves
    to. -/
theorem not_mem_lambdaCaptures_param
    {resolve : String → Option CapSym}
    {inFieldDefault : Bool} {curBoundary : Nat}
    {params : List String} {body : CapExpr}
    {x : String} (h : x ∈ params) :
    x ∉ lambdaCaptures resolve inFieldDefault
      curBoundary params body := by
  rw [mem_lambdaCaptures_iff]
  rintro ⟨hfree, -⟩
  exact not_freeIn_of_mem h hfree

/- ── Lambda region summary: value flow ──────────────

   `lambda_region_summary` summarises a visible
   lambda body in the pulse summary vocabulary:
   which parameters the body stores beyond the call,
   and whether an aggregate result is fresh, a
   forwarded parameter, or unprovable.  The scan
   tracks, per name, the parameter indices whose
   value the name may hold (`alias` in the C++),
   and value flow (`value_idx`) computes the
   parameter indices whose aggregate value may flow
   out of an expression: a name flows its alias, a
   member/index read flows its root, a scalar
   method read (`len`, `has`, …) flows nothing, a
   non-scalar builtin method flows its receiver, a
   summarised call flows exactly the arguments at
   its returned-parameter positions, and
   spawn/tuple/binary children union. -/

/-- The alias environment: name to the parameter
    indices whose value it may hold.  Parameters
    alias themselves; declarations and rebindings
    replace the entry. -/
abbrev AliasEnv := List (String × List Nat)

/-- The parameter indices a name may hold; an
    untracked name (a capture, a global) holds
    none. -/
def aliasOf (env : AliasEnv) (name : String) :
    List Nat :=
  match env with
  | [] => []
  | (k, v) :: rest =>
      if k = name then v else aliasOf rest name

theorem aliasOf_cons_self (env : AliasEnv)
    (name : String) (v : List Nat) :
    aliasOf ((name, v) :: env) name = v := by
  simp [aliasOf]

theorem aliasOf_cons_ne {env : AliasEnv}
    {k name : String} {v : List Nat} (h : k ≠ name) :
    aliasOf ((k, v) :: env) name = aliasOf env name := by
  simp [aliasOf, h]

/-- Whether a name is tracked in the alias
    environment (a parameter or a local the scan
    has seen declared). -/
def aliasTracked (env : AliasEnv) (name : String) :
    Bool :=
  env.any (fun kv => kv.1 = name)

theorem aliasTracked_cons_self (env : AliasEnv)
    (name : String) (v : List Nat) :
    aliasTracked ((name, v) :: env) name = true := by
  simp [aliasTracked]

/-- Bind a name to a value flow, replacing any
    previous alias: the scan's declaration and
    rebinding step. -/
def bindAlias (env : AliasEnv) (name : String)
    (v : List Nat) : AliasEnv :=
  (name, v) :: env

theorem aliasOf_bindAlias_self (env : AliasEnv)
    (name : String) (v : List Nat) :
    aliasOf (bindAlias env name v) name = v :=
  aliasOf_cons_self env name v

theorem aliasOf_bindAlias_ne {env : AliasEnv}
    {name other : String} {v : List Nat}
    (h : name ≠ other) :
    aliasOf (bindAlias env name v) other =
      aliasOf env other :=
  aliasOf_cons_ne h

theorem aliasTracked_bindAlias_self (env : AliasEnv)
    (name : String) (v : List Nat) :
    aliasTracked (bindAlias env name v) name = true :=
  aliasTracked_cons_self env name v

/-- The initial alias environment of a lambda:
    parameter `i` aliases exactly itself. -/
def paramEnv : Nat → List String → AliasEnv
  | _, [] => []
  | i, p :: rest => (p, [i]) :: paramEnv (i + 1) rest

theorem aliasOf_paramEnv_head (p : String)
    (rest : List String) :
    aliasOf (paramEnv 0 (p :: rest)) p = [0] := by
  simp [paramEnv, aliasOf]

/-- The value-flow fragment: the expression shapes
    `value_idx` distinguishes.  `both` unions
    spawn/tuple/binary children (and the selected
    arguments of a summarised call, kept or dropped
    by `fwd`); `scalarRead` is a scalar method read;
    `methodRead` a non-scalar builtin method result;
    `lit` a scalar or fresh value flowing no
    parameter. -/
inductive ValExpr where
  | var (name : String)
  | lit
  | both (a b : ValExpr)
  | member (e : ValExpr)
  | scalarRead (e : ValExpr)
  | methodRead (e : ValExpr)
  | fwd (keep : Bool) (e : ValExpr)
  deriving DecidableEq, Repr

/-- The parameter indices whose aggregate value may
    flow out of an expression, as `value_idx`
    computes them. -/
def valueIdx (env : AliasEnv) : ValExpr → List Nat
  | .var name => aliasOf env name
  | .lit => []
  | .both a b => valueIdx env a ++ valueIdx env b
  | .member e => valueIdx env e
  | .scalarRead _ => []
  | .methodRead e => valueIdx env e
  | .fwd keep e => if keep then valueIdx env e else []

theorem mem_valueIdx_both {env : AliasEnv}
    {a b : ValExpr} {i : Nat} :
    i ∈ valueIdx env (.both a b) ↔
      i ∈ valueIdx env a ∨ i ∈ valueIdx env b := by
  simp [valueIdx]

theorem valueIdx_scalarRead (env : AliasEnv)
    (e : ValExpr) :
    valueIdx env (.scalarRead e) = [] := rfl

theorem valueIdx_member (env : AliasEnv) (e : ValExpr) :
    valueIdx env (.member e) = valueIdx env e := rfl

theorem valueIdx_fwd_true (env : AliasEnv)
    (e : ValExpr) :
    valueIdx env (.fwd true e) = valueIdx env e := rfl

theorem valueIdx_fwd_false (env : AliasEnv)
    (e : ValExpr) :
    valueIdx env (.fwd false e) = [] := rfl

/-- The flow through a summarised call: exactly the
    arguments at the callee's returned-parameter
    (or stored-parameter) positions; a position the
    call does not supply contributes nothing, as
    `value_idx` and the scan skip out-of-range
    indices. -/
def selectFlow (env : AliasEnv) (positions : List Nat)
    (args : List ValExpr) : List Nat :=
  positions.flatMap (fun pi =>
    match args[pi]? with
    | some e => valueIdx env e
    | none => [])

theorem mem_selectFlow_iff {env : AliasEnv}
    {positions : List Nat} {args : List ValExpr}
    {i : Nat} :
    i ∈ selectFlow env positions args ↔
      ∃ pi ∈ positions, ∃ e,
        args[pi]? = some e ∧ i ∈ valueIdx env e := by
  simp only [selectFlow, List.mem_flatMap]
  constructor
  · rintro ⟨pi, hpi, hi⟩
    cases harg : args[pi]? with
    | none => simp [harg] at hi
    | some e =>
        exact ⟨pi, hpi, e, harg, by simpa [harg] using hi⟩
  · rintro ⟨pi, hpi, e, harg, hi⟩
    exact ⟨pi, hpi, by simpa [harg] using hi⟩

theorem selectFlow_nil_positions (env : AliasEnv)
    (args : List ValExpr) :
    selectFlow env [] args = [] := rfl

/-- The conditional store through a closure
    parameter: each check pairs the supplied
    closure's visible store summary (`none` when
    unresolvable) with the forwarded argument
    position.  The forward is bad — the parameter
    is stored — exactly when some supplied closure
    is unresolvable or stores that position; a
    visible non-storing closure at every check is
    safe in its own region. -/
def viaClosureBad :
    List (Option (List Nat) × Nat) → Bool
  | [] => false
  | (none, _) :: _ => true
  | (some stores, pos) :: rest =>
      decide (pos ∈ stores) || viaClosureBad rest

theorem viaClosureBad_nil :
    viaClosureBad [] = false := rfl

theorem viaClosureBad_none (pos : Nat)
    (rest : List (Option (List Nat) × Nat)) :
    viaClosureBad ((none, pos) :: rest) = true := rfl

theorem viaClosureBad_some {stores : List Nat}
    {pos : Nat}
    {rest : List (Option (List Nat) × Nat)} :
    viaClosureBad ((some stores, pos) :: rest) =
      (decide (pos ∈ stores) || viaClosureBad rest) :=
  rfl

/-- Safety is exact: no check is bad exactly when
    every supplied closure is visible and does not
    store its forwarded position. -/
theorem viaClosureBad_eq_false_iff
    {checks : List (Option (List Nat) × Nat)} :
    viaClosureBad checks = false ↔
      ∀ c ∈ checks, ∃ stores,
        c.1 = some stores ∧ c.2 ∉ stores := by
  induction checks with
  | nil => simp [viaClosureBad]
  | cons c rest ih =>
      obtain ⟨supplied, pos⟩ := c
      cases supplied with
      | none => simp [viaClosureBad]
      | some stores =>
          rw [viaClosureBad_some]
          simp only [Bool.or_eq_false_iff,
            decide_eq_false_iff_not, List.mem_cons,
            forall_eq_or_imp]
          constructor
          · rintro ⟨hpos, hrest⟩
            refine ⟨⟨stores, rfl, hpos⟩, ?_⟩
            rw [← ih]
            exact hrest
          · rintro ⟨⟨stores', hsome, hpos⟩, hrest⟩
            injection hsome with hstores
            subst hstores
            exact ⟨hpos, ih.mpr hrest⟩

/- ── Lambda region summary: the alias scan ──────────

   The scan walks the body once, threading the
   alias environment through declarations and
   rebindings, and records stored and returned
   parameter indices.  Storing into captured or
   global storage, into a spawn/tuple that is not
   returned, through a storing or unknown callee,
   into a nested closure's environment, or through
   a mutating or non-builtin method stores the
   flowing indices; a field/index store into a
   tracked root mutates the caller's aggregate in
   its own region and stores nothing beyond the
   call; returning records the flowing indices and
   freshness.  Anything unprovable stores: an
   unknown callee stores every argument, and a
   conditional via-closure forward stores unless
   every supplied closure is visible and
   non-storing. -/

/-- One lambda's region summary, in
    `LambdaRegion`'s vocabulary. -/
structure LamRegion where
  stores : List Nat
  returns : List Nat
  fresh : Bool
  deriving DecidableEq, Repr

/-- The empty summary: stores and returns nothing,
    not fresh. -/
def lamRegionEmpty : LamRegion where
  stores := []
  returns := []
  fresh := false

/-- Union of two summaries: branch and sequence
    merge. -/
def lamRegionUnion (a b : LamRegion) : LamRegion where
  stores := a.stores ++ b.stores
  returns := a.returns ++ b.returns
  fresh := a.fresh || b.fresh

theorem mem_lamRegionUnion_stores {a b : LamRegion}
    {i : Nat} :
    i ∈ (lamRegionUnion a b).stores ↔
      i ∈ a.stores ∨ i ∈ b.stores := by
  simp [lamRegionUnion]

theorem mem_lamRegionUnion_returns {a b : LamRegion}
    {i : Nat} :
    i ∈ (lamRegionUnion a b).returns ↔
      i ∈ a.returns ∨ i ∈ b.returns := by
  simp [lamRegionUnion]

theorem lamRegionUnion_fresh {a b : LamRegion} :
    (lamRegionUnion a b).fresh = true ↔
      a.fresh = true ∨ b.fresh = true := by
  simp [lamRegionUnion]

/-- The scan fragment: the body actions
    `lambda_region_summary`'s scan distinguishes.
    `decl`/`rebind` carry their rest, since they
    thread the alias environment; `seq` and `branch`
    merge independent actions.  `callKnown` is a
    summarised callee (pulse or visible lambda)
    with its stored-parameter positions;
    `callUnknown` an unsummarised callee (`panic`
    stores nothing); `viaClosure` forwards one
    argument through a closure parameter;
    `captureNested` is a nested closure capturing
    the named variables; `methodCall` carries the
    builtin and mutating classifications of the
    method. -/
inductive LamStmt where
  | skip
  | seq (a b : LamStmt)
  | branch (a b : LamStmt)
  | decl (name : String) (init : ValExpr)
      (initScan rest : LamStmt)
  | rebind (name : String) (rhs : ValExpr)
      (rhsScan rest : LamStmt)
  | storeOuter (rhs : ValExpr)
  | storeFieldOf (root : String) (rhs : ValExpr)
  | returnVal (e : ValExpr) (fresh : Bool)
  | spawnDrop (e : ValExpr)
  | callKnown (storesParams : List Nat)
      (args : List ValExpr)
  | callUnknown (panic : Bool) (args : List ValExpr)
  | viaClosure (checks : List (Option (List Nat) × Nat))
      (arg : ValExpr)
  | captureNested (names : List String)
  | methodCall (builtin mutating : Bool)
      (recv : ValExpr) (args : List ValExpr)
  deriving DecidableEq, Repr

/-- The alias scan, as `lambda_region_summary`
    walks the body. -/
def scanLam (env : AliasEnv) : LamStmt → LamRegion
  | .skip => lamRegionEmpty
  | .seq a b =>
      lamRegionUnion (scanLam env a) (scanLam env b)
  | .branch a b =>
      lamRegionUnion (scanLam env a) (scanLam env b)
  | .decl name init initScan rest =>
      lamRegionUnion (scanLam env initScan)
        (scanLam (bindAlias env name
          (valueIdx env init)) rest)
  | .rebind name rhs rhsScan rest =>
      lamRegionUnion (scanLam env rhsScan)
        (scanLam (bindAlias env name
          (valueIdx env rhs)) rest)
  | .storeOuter rhs =>
      { lamRegionEmpty with stores := valueIdx env rhs }
  | .storeFieldOf root rhs =>
      if aliasTracked env root then lamRegionEmpty
      else { lamRegionEmpty with
        stores := valueIdx env rhs }
  | .returnVal e fresh =>
      { lamRegionEmpty with
        returns := valueIdx env e, fresh := fresh }
  | .spawnDrop e =>
      { lamRegionEmpty with stores := valueIdx env e }
  | .callKnown storesParams args =>
      { lamRegionEmpty with
        stores := selectFlow env storesParams args }
  | .callUnknown panic args =>
      { lamRegionEmpty with
        stores := if panic then []
          else args.flatMap (valueIdx env) }
  | .viaClosure checks arg =>
      { lamRegionEmpty with
        stores := if viaClosureBad checks
          then valueIdx env arg else [] }
  | .captureNested names =>
      { lamRegionEmpty with
        stores := names.flatMap (aliasOf env) }
  | .methodCall builtin mutating recv args =>
      { lamRegionEmpty with
        stores := (if builtin then []
            else valueIdx env recv) ++
          (if mutating || !builtin
            then args.flatMap (valueIdx env)
            else []) }

/-- The region summary of a lambda literal: scan
    its body from the parameter aliases. -/
def lambdaRegion (params : List String)
    (body : LamStmt) : LamRegion :=
  scanLam (paramEnv 0 params) body

theorem mem_scanLam_seq_stores {env : AliasEnv}
    {a b : LamStmt} {i : Nat} :
    i ∈ (scanLam env (.seq a b)).stores ↔
      i ∈ (scanLam env a).stores ∨
        i ∈ (scanLam env b).stores := by
  simp [scanLam, mem_lamRegionUnion_stores]

theorem mem_scanLam_branch_stores {env : AliasEnv}
    {a b : LamStmt} {i : Nat} :
    i ∈ (scanLam env (.branch a b)).stores ↔
      i ∈ (scanLam env a).stores ∨
        i ∈ (scanLam env b).stores := by
  simp [scanLam, mem_lamRegionUnion_stores]

/-- Stores only grow across a branch: each side's
    stores are the merge's stores. -/
theorem scanLam_branch_stores_subset_left
    {env : AliasEnv} {a b : LamStmt} :
    (scanLam env a).stores ⊆
      (scanLam env (.branch a b)).stores := by
  intro i hi
  rw [mem_scanLam_branch_stores]
  exact Or.inl hi

/-- Alias through declaration: declaring `y` from
    `x` and storing `y` stores exactly what `x`
    held. -/
theorem scanLam_decl_alias_store {env : AliasEnv}
    {x y : String} :
    (scanLam env (.decl y (.var x) .skip
      (.storeOuter (.var y)))).stores =
      aliasOf env x := by
  simp [scanLam, lamRegionUnion, lamRegionEmpty,
    valueIdx, bindAlias, aliasOf]

/-- Rebinding kills the alias: rebinding `y` to a
    fresh value and storing `y` stores no
    parameter, whatever `y` held before. -/
theorem scanLam_rebind_kills_alias {env : AliasEnv}
    {y : String} :
    (scanLam env (.rebind y .lit .skip
      (.storeOuter (.var y)))).stores = [] := by
  simp [scanLam, lamRegionUnion, lamRegionEmpty,
    valueIdx, bindAlias, aliasOf]

/-- A field store into a tracked root stores
    nothing beyond the call. -/
theorem scanLam_storeFieldOf_tracked {env : AliasEnv}
    {root : String} {rhs : ValExpr}
    (h : aliasTracked env root = true) :
    (scanLam env (.storeFieldOf root rhs)).stores =
      [] := by
  simp [scanLam, lamRegionEmpty, h]

/-- A field store into untracked (captured or
    global) storage stores the flowing indices. -/
theorem scanLam_storeFieldOf_untracked {env : AliasEnv}
    {root : String} {rhs : ValExpr}
    (h : aliasTracked env root = false) :
    (scanLam env (.storeFieldOf root rhs)).stores =
      valueIdx env rhs := by
  simp [scanLam, h]

/-- A summarised callee stores exactly the
    arguments at its stored-parameter positions; a
    reading callee stores nothing. -/
theorem scanLam_callKnown_stores {env : AliasEnv}
    {storesParams : List Nat} {args : List ValExpr} :
    (scanLam env (.callKnown storesParams args)).stores =
      selectFlow env storesParams args := rfl

theorem scanLam_callKnown_reading {env : AliasEnv}
    {args : List ValExpr} :
    (scanLam env (.callKnown [] args)).stores = [] :=
  selectFlow_nil_positions env args

/-- An unknown callee stores every argument;
    `panic` stores nothing. -/
theorem scanLam_callUnknown_stores {env : AliasEnv}
    {args : List ValExpr} :
    (scanLam env (.callUnknown false args)).stores =
      args.flatMap (valueIdx env) := rfl

theorem scanLam_callUnknown_panic {env : AliasEnv}
    {args : List ValExpr} :
    (scanLam env (.callUnknown true args)).stores =
      [] := rfl

/-- The via-closure forward stores exactly when
    some supplied closure is unresolvable or
    storing at the forwarded position. -/
theorem scanLam_viaClosure_stores {env : AliasEnv}
    {checks : List (Option (List Nat) × Nat)}
    {arg : ValExpr} {i : Nat} :
    i ∈ (scanLam env (.viaClosure checks arg)).stores ↔
      viaClosureBad checks = true ∧
        i ∈ valueIdx env arg := by
  by_cases h : viaClosureBad checks = true
  · simp [scanLam, h]
  · simp [scanLam, h]

/-- A nested closure capturing a name stores
    exactly what the name holds: the environment
    may outlive the call. -/
theorem scanLam_captureNested_stores {env : AliasEnv}
    {names : List String} :
    (scanLam env (.captureNested names)).stores =
      names.flatMap (aliasOf env) := rfl

/-- A builtin reading method stores nothing; a
    mutating builtin stores its arguments; a
    non-builtin method stores receiver and
    arguments. -/
theorem scanLam_methodCall_builtin_reading
    {env : AliasEnv} {recv : ValExpr}
    {args : List ValExpr} :
    (scanLam env
      (.methodCall true false recv args)).stores =
      [] := rfl

theorem scanLam_methodCall_builtin_mutating
    {env : AliasEnv} {recv : ValExpr}
    {args : List ValExpr} :
    (scanLam env
      (.methodCall true true recv args)).stores =
      args.flatMap (valueIdx env) := rfl

theorem scanLam_methodCall_nonbuiltin
    {env : AliasEnv} {mutating : Bool}
    {recv : ValExpr} {args : List ValExpr} :
    (scanLam env
      (.methodCall false mutating recv args)).stores =
      valueIdx env recv ++
        args.flatMap (valueIdx env) := by
  cases mutating <;> rfl

/-- Returning records exactly the flowing indices
    and the freshness of the returned shape. -/
theorem scanLam_returnVal {env : AliasEnv}
    {e : ValExpr} {fresh : Bool} :
    (scanLam env (.returnVal e fresh)).returns =
        valueIdx env e ∧
      (scanLam env (.returnVal e fresh)).fresh =
        fresh := ⟨rfl, rfl⟩

/-- Concrete region summaries, by computation: a
    reading lambda stores nothing, a storing lambda
    stores its parameter, the stored index is exact,
    a nested capture stores the parameter, and a
    forwarded return names its parameter. -/
theorem lambdaRegionShapes :
    (lambdaRegion ["v"]
      (.returnVal (.scalarRead (.var "v")) false)).stores =
      [] ∧
    (lambdaRegion ["v"]
      (.seq (.storeOuter (.var "v"))
        (.returnVal (.scalarRead (.var "v"))
          false))).stores = [0] ∧
    (lambdaRegion ["a", "b"]
      (.storeOuter (.var "b"))).stores = [1] ∧
    (lambdaRegion ["v"]
      (.captureNested ["v"])).stores = [0] ∧
    (lambdaRegion ["v"]
      (.returnVal (.var "v") false)).returns = [0] ∧
    (lambdaRegion ["v"]
      (.returnVal .lit true)).fresh = true ∧
    (lambdaRegion ["v"]
      (.viaClosure [(some [], 0)] (.var "v"))).stores =
      [] ∧
    (lambdaRegion ["v"]
      (.viaClosure [(none, 0)] (.var "v"))).stores =
      [0] := by
  decide

/- ── Visible lambdas and closure-return summaries ───

   A closure value summarises by its body only when
   the analyser can see the literal: a directly
   called literal, a let-bound literal never
   reassigned, a closure field initialised from a
   literal in a spawn (including through a returned
   receiver or an element read), or a maker call
   whose closure-return summary names one visible
   lambda.  A closure forwarded through a parameter
   has no visible body and stays unknown, as does a
   forge field default closure, which the analyser
   does not track as a visible lambda.  The
   closure-return summary itself is known exactly
   when every return path yields the same visible
   lambda; mixed or unknown paths stay conservative.
   Element-field summaries merge by intersection:
   a field lambda survives a push exactly when
   every element agrees on it. -/

/-- Where a closure value comes from, reduced to
    whether its literal is visible.  The `Nat` is
    the literal's identity. -/
inductive LamSource where
  | literal (id : Nat)
  | letBound (id : Nat)
  | fieldSpawn (id : Nat)
  | returned (id : Nat)
  | fieldDefault
  | paramForwarded
  | unknownValue
  deriving DecidableEq, Repr

/-- The visible literal behind a closure value, if
    any. -/
def visibleId : LamSource → Option Nat
  | .literal id => some id
  | .letBound id => some id
  | .fieldSpawn id => some id
  | .returned id => some id
  | .fieldDefault => none
  | .paramForwarded => none
  | .unknownValue => none

theorem visibleId_literal (id : Nat) :
    visibleId (.literal id) = some id := rfl

theorem visibleId_letBound (id : Nat) :
    visibleId (.letBound id) = some id := rfl

theorem visibleId_fieldSpawn (id : Nat) :
    visibleId (.fieldSpawn id) = some id := rfl

theorem visibleId_returned (id : Nat) :
    visibleId (.returned id) = some id := rfl

/-- A parameter-forwarded closure has no visible
    body: it stays unknown, never guessed safe. -/
theorem visibleId_paramForwarded :
    visibleId .paramForwarded = none := rfl

/-- A forge field default closure is not tracked as
    a visible lambda. -/
theorem visibleId_fieldDefault :
    visibleId .fieldDefault = none := rfl

theorem visibleId_unknownValue :
    visibleId .unknownValue = none := rfl

/-- Visibility is exact: a closure resolves exactly
    when it is a literal, let-bound, spawn-field or
    returned closure. -/
theorem visibleId_eq_some_iff {src : LamSource}
    {id : Nat} :
    visibleId src = some id ↔
      src = .literal id ∨ src = .letBound id ∨
        src = .fieldSpawn id ∨ src = .returned id := by
  cases src <;> simp [visibleId]

/-- The closure-return summary of a maker: the
    visible lambda every return path yields, known
    exactly when there is a return path and they
    all yield the same visible lambda.  A path
    yielding anything else is `none`. -/
def returnLambdaId : List (Option Nat) → Option Nat
  | [] => none
  | none :: _ => none
  | some id :: rest =>
      if rest.all (fun p => decide (p = some id))
      then some id else none

theorem returnLambdaId_nil :
    returnLambdaId [] = none := rfl

theorem returnLambdaId_none_cons
    (rest : List (Option Nat)) :
    returnLambdaId (none :: rest) = none := rfl

/-- The closure-return summary is exact: known
    exactly when every return path yields that same
    visible lambda. -/
theorem returnLambdaId_eq_some_iff
    {paths : List (Option Nat)} {id : Nat} :
    returnLambdaId paths = some id ↔
      paths ≠ [] ∧ ∀ p ∈ paths, p = some id := by
  cases paths with
  | nil => simp [returnLambdaId]
  | cons p rest =>
      cases p with
      | none => simp [returnLambdaId]
      | some id' =>
          show (if rest.all
                (fun q => decide (q = some id')) = true
              then some id' else none) = some id ↔ _
          by_cases hall :
              rest.all (fun q => decide (q = some id')) =
                true
          · rw [if_pos hall]
            constructor
            · intro heq
              injection heq with hid
              subst hid
              refine ⟨by simp, ?_⟩
              intro q hq
              cases hq with
              | head => rfl
              | tail _ hq =>
                  have h := List.all_eq_true.mp hall q hq
                  simpa using h
            · rintro ⟨-, hrest⟩
              have hid : id' = id := by
                have h := hrest (some id') (by simp)
                exact Option.some.inj h
              rw [hid]
          · rw [if_neg hall]
            constructor
            · intro h
              cases h
            · rintro ⟨-, hrest⟩
              exfalso
              apply hall
              rw [List.all_eq_true]
              intro q hq
              have hid : id' = id := by
                have h := hrest (some id') (by simp)
                exact Option.some.inj h
              simp [hrest q (List.mem_cons_of_mem _ hq),
                hid]

/-- Mixed return paths stay conservative. -/
theorem returnLambdaId_mixed :
    returnLambdaId [some 1, some 2] = none ∧
      returnLambdaId [some 1, none] = none ∧
      returnLambdaId [some 1, some 1] = some 1 := by
  decide

/-- Element-field summary merge: intersection of
    field-path to literal maps.  A field lambda
    survives exactly when both sides agree on it,
    so a read back out never summarises by a
    closure some other element may not hold. -/
def mergeElem (a b : List (String × Nat)) :
    List (String × Nat) :=
  a.filter (fun kv => decide (kv ∈ b))

theorem mem_mergeElem_iff {a b : List (String × Nat)}
    {kv : String × Nat} :
    kv ∈ mergeElem a b ↔ kv ∈ a ∧ kv ∈ b := by
  simp [mergeElem]

theorem mergeElem_subset_left
    (a b : List (String × Nat)) :
    mergeElem a b ⊆ a := by
  intro kv hkv
  exact (mem_mergeElem_iff.mp hkv).1

theorem mergeElem_subset_right
    (a b : List (String × Nat)) :
    mergeElem a b ⊆ b := by
  intro kv hkv
  exact (mem_mergeElem_iff.mp hkv).2

/-- Agreement is exact: a field path in the merge
    names the same literal on both sides. -/
theorem mergeElem_agrees {a b : List (String × Nat)}
    {path : String} {id : Nat}
    (h : (path, id) ∈ mergeElem a b) :
    (path, id) ∈ a ∧ (path, id) ∈ b :=
  mem_mergeElem_iff.mp h

theorem mergeElem_disjoint :
    mergeElem [("score", 1)] [("score", 2)] = [] ∧
      mergeElem [("score", 1)] [("score", 1)] =
        [("score", 1)] := by
  decide

/- ── The capsule decision ───────────────────────────

   `check_capsule_call` reads the summary at the
   call site: inside a capsule, an aggregate
   allocated at or inside the capsule handed to a
   closure that stores that parameter, to an
   unknown closure, or through a closure parameter
   to a storing or unresolvable closure escapes
   the arena (XP3009).  A reading closure may use
   the aggregate in its own region; scalars cross
   freely; a value from an outer region outlives
   the capsule; and outside a capsule nothing
   escapes.  The closure value itself is an
   aggregate allocated where it is created, so
   storing a capsule-created closure into outer
   storage escapes whatever it captures. -/

/-- The callee at a capsule call site, reduced to
    the summary fact the decision reads. -/
inductive CapCallee where
  | visibleLambda (stores : List Nat)
  | viaClosure (checks : List (Option (List Nat) × Nat))
  | unknownCallee
  | knownNonStoring
  deriving DecidableEq, Repr

/-- Whether handing an argument to this callee
    escapes the capsule: aggregate, inside a
    capsule, allocated at or inside it, and the
    callee stores it (directly, unknown, or
    conditionally through a closure parameter). -/
def capsuleEscape (depth argDepth : Nat)
    (aggregate : Bool) (pi : Nat) :
    CapCallee → Bool
  | .visibleLambda stores =>
      aggregate && decide (0 < depth) &&
        decide (depth ≤ argDepth) &&
        decide (pi ∈ stores)
  | .viaClosure checks =>
      aggregate && decide (0 < depth) &&
        decide (depth ≤ argDepth) &&
        viaClosureBad checks
  | .unknownCallee =>
      aggregate && decide (0 < depth) &&
        decide (depth ≤ argDepth)
  | .knownNonStoring => false

/-- The decision is exact, callee shape by callee
    shape. -/
theorem capsuleEscape_visibleLambda_iff
    {depth argDepth pi : Nat} {aggregate : Bool}
    {stores : List Nat} :
    capsuleEscape depth argDepth aggregate pi
        (.visibleLambda stores) = true ↔
      aggregate = true ∧ 0 < depth ∧
        depth ≤ argDepth ∧ pi ∈ stores := by
  simp [capsuleEscape, and_assoc]

theorem capsuleEscape_viaClosure_iff
    {depth argDepth pi : Nat} {aggregate : Bool}
    {checks : List (Option (List Nat) × Nat)} :
    capsuleEscape depth argDepth aggregate pi
        (.viaClosure checks) = true ↔
      aggregate = true ∧ 0 < depth ∧
        depth ≤ argDepth ∧
        viaClosureBad checks = true := by
  simp [capsuleEscape, and_assoc]

theorem capsuleEscape_unknown_iff
    {depth argDepth pi : Nat} {aggregate : Bool} :
    capsuleEscape depth argDepth aggregate pi
        .unknownCallee = true ↔
      aggregate = true ∧ 0 < depth ∧
        depth ≤ argDepth := by
  simp [capsuleEscape, and_assoc]

/-- A known non-storing callee never escapes the
    capsule. -/
theorem capsuleEscape_knownNonStoring
    (depth argDepth pi : Nat) (aggregate : Bool) :
    capsuleEscape depth argDepth aggregate pi
      .knownNonStoring = false := rfl

/-- Scalars cross freely, whatever the callee. -/
theorem capsuleEscape_scalar (depth argDepth pi : Nat)
    (callee : CapCallee) :
    capsuleEscape depth argDepth false pi callee =
      false := by
  cases callee <;> rfl

/-- Outside a capsule nothing escapes. -/
theorem capsuleEscape_outside (argDepth pi : Nat)
    (aggregate : Bool) (callee : CapCallee) :
    capsuleEscape 0 argDepth aggregate pi callee =
      false := by
  cases callee <;> simp [capsuleEscape]

/-- A value from an outer region outlives the
    capsule: handing it to a storing or unknown
    closure inside the capsule is safe. -/
theorem capsuleEscape_outer_arg
    {depth argDepth pi : Nat} {aggregate : Bool}
    {callee : CapCallee} (h : argDepth < depth) :
    capsuleEscape depth argDepth aggregate pi
      callee = false := by
  cases callee <;> simp [capsuleEscape, Nat.not_le.mpr h]

/-- A reading closure may use a capsule aggregate
    in its own region. -/
theorem capsuleEscape_reading_lambda
    (depth argDepth pi : Nat) (aggregate : Bool)
    {stores : List Nat} (h : pi ∉ stores) :
    capsuleEscape depth argDepth aggregate pi
      (.visibleLambda stores) = false := by
  simp [capsuleEscape, h]

/-- Whether storing a closure value into outer
    storage escapes: the closure is an aggregate
    allocated at its creation depth, so a
    capsule-created closure stored outward escapes
    whatever it captures. -/
def closureEscape (depth : Nat) (storedOutward : Bool) :
    Bool :=
  storedOutward && decide (0 < depth)

theorem closureEscape_iff {depth : Nat}
    {storedOutward : Bool} :
    closureEscape depth storedOutward = true ↔
      storedOutward = true ∧ 0 < depth := by
  simp [closureEscape]

theorem closureEscape_outside (storedOutward : Bool) :
    closureEscape 0 storedOutward = false := by
  simp [closureEscape]

/- ── Linkage table ──────────────────────────────────

   Generated program shapes pinned against the real
   C++ analyser by
   `tests/formal/check_lambda_linkage.py`: capture
   of a local, an enclosing parameter, a global in
   a field default, transitively through a nested
   closure, a shadowed name, a `for` variable and
   a probe binding (not captures), a captured
   `shadow` mutated inside the closure, a move
   inside a closure not poisoning the outer local,
   a `ref` parameter snapshot, self-capture
   (XP2066) and an untyped closure parameter
   (XP2060); a storing and a reading lambda, let
   bound, directly called, in a spawn-initialised
   closure field, returned from a maker (including
   mixed return paths and the same let-bound lambda
   on every path), forwarded through a closure
   parameter to a storing, reading, let-bound and
   unresolvable supplied closure, and through an
   element field (including a mixed-element merge)
   and a returned receiver, all against a capsule
   aggregate (XP3009 exactly when the summary
   stores); a forge field default closure, which
   is not tracked as visible and stays conservative
   in a capsule; a nested capture storing the
   parameter, alias through declaration, rebinding
   killing the alias, the stored index exact, a
   scalar argument, an outer-region argument and a
   call outside the capsule; storing, reading and
   signature-only pulses and a mutating builtin
   called inside the lambda; a field store into
   the parameter itself and into global storage; a
   capsule-created closure stored outward and used
   locally; and a borrow returned through a lambda
   (forwarded parameter and global alike, XP3005
   for a local supplied).  Codes are the exact
   diagnostic codes emitted, in order. -/
def lambdaLinkageTable :
    List (String × List Nat) := [
  ("lambda:captureLocalOk", []),
  ("lambda:captureParamOk", []),
  ("lambda:captureGlobalFieldDefault", []),
  ("lambda:captureNestedTransitive", []),
  ("lambda:captureParamShadow", []),
  ("lambda:captureForVar", []),
  ("lambda:captureProbeBinding", []),
  ("lambda:captureShadowMutate", []),
  ("lambda:captureMoveInsideNoPoison", []),
  ("lambda:captureRefParamSnapshot", []),
  ("lambda:selfCapture", [2066]),
  ("lambda:untypedParam", [2060]),
  ("lambda:letStoringCapsule", [3009]),
  ("lambda:letReadingCapsule", []),
  ("lambda:directStoringCapsule", [3009]),
  ("lambda:directReadingCapsule", []),
  ("lambda:fieldSpawnStoringCapsule", [3009]),
  ("lambda:fieldSpawnReadingCapsule", []),
  ("lambda:fieldDefaultReadingCapsule", [3009]),
  ("lambda:returnedStoringCapsule", [3009]),
  ("lambda:returnedReadingCapsule", []),
  ("lambda:returnedMixedPathsCapsule", [3009]),
  ("lambda:returnedSameLetBoundCapsule", []),
  ("lambda:viaClosureStoringCapsule", [3009]),
  ("lambda:viaClosureReadingCapsule", []),
  ("lambda:viaClosureLetBoundStoring", [3009]),
  ("lambda:viaClosureParamForwarded", [3009]),
  ("lambda:unknownClosureParamCapsule", [3009]),
  ("lambda:nestedCaptureStoresParam", [3009]),
  ("lambda:aliasStoreCapsule", [3009]),
  ("lambda:rebindKillsAliasCapsule", []),
  ("lambda:secondParamStoresCapsule", [3009]),
  ("lambda:secondParamStoresMiss", []),
  ("lambda:viaClosureSecondArgCapsule", [3009]),
  ("lambda:scalarArgStoringCapsule", []),
  ("lambda:outerArgStoringCapsule", []),
  ("lambda:storingOutsideCapsule", []),
  ("lambda:callsStoringPulseCapsule", [3009]),
  ("lambda:callsReadingPulseCapsule", []),
  ("lambda:callsSigOnlyPulseCapsule", [3009]),
  ("lambda:mutatingBuiltinArgCapsule", [3009]),
  ("lambda:fieldStoreIntoParamCapsule", []),
  ("lambda:fieldStoreParamIntoGlobal", [3009]),
  ("lambda:elemFieldReadingCapsule", []),
  ("lambda:elemFieldStoringCapsule", [3009]),
  ("lambda:elemFieldMixedCapsule", [3009, 3009]),
  ("lambda:returnedReceiverReadingCapsule", []),
  ("lambda:returnedReceiverStoringCapsule", [3009]),
  ("lambda:closureEscapeBoxCapsule", [3009]),
  ("lambda:closureLocalUseCapsule", []),
  ("lambda:refForwardWrapLocal", [3005]),
  ("lambda:refGlobalWrapLocal", [3005])
]

theorem lambdaLinkageTable_length :
    lambdaLinkageTable.length = 52 := by decide

theorem lambdaLinkageTable_keys_nodup :
    (lambdaLinkageTable.map Prod.fst).Nodup := by
  decide

/-- Every code the lambda shapes emit is one of the
    four capture/region codes, and all four occur:
    the table exercises self-capture, untyped
    parameter, capsule-escape and return-borrow
    decisions that read a capture or a lambda
    region summary. -/
theorem lambdaLinkageTable_codes :
    (∀ row ∈ lambdaLinkageTable,
      ∀ code ∈ row.2,
        code = 2060 ∨ code = 2066 ∨ code = 3005 ∨
          code = 3009) ∧
    (∃ row ∈ lambdaLinkageTable, 2060 ∈ row.2) ∧
    (∃ row ∈ lambdaLinkageTable, 2066 ∈ row.2) ∧
    (∃ row ∈ lambdaLinkageTable, 3005 ∈ row.2) ∧
    (∃ row ∈ lambdaLinkageTable, 3009 ∈ row.2) ∧
    (∃ row ∈ lambdaLinkageTable, row.2 = []) := by
  decide


end XPhageCore
