/- XPhage formal core — ParserExt: parser postfix/binary/prefix and lambda/generics fragments.
   Split from the single-file XPhageCore.lean;
   declaration names and statements unchanged. -/

import XPhageCore.AlgoMore

namespace XPhageCore

/- ── Parser fragment extension: postfix chains ──────────────

   The modelled Pratt fragment above excludes postfix
   call/index/member/`?` (precedence 15 in the real
   table, `frontPrec`): the surface parses them in the
   Pratt loop (`parse_infix` dispatching to `parse_call` /
   `parse_index` / `parse_member` / propagate in
   compiler/xphage_parse/src/parser.cpp).  This section
   models that postfix layer as its own chain parser over
   an already-parsed primary, mirroring the surface
   shapes: call arguments are fragment expressions
   separated by optional commas (the surface matches a
   comma optionally after each argument, so juxtaposed
   arguments and a trailing comma both parse), index
   takes one fragment expression in brackets, member
   takes an identifier or a tuple-position integer
   literal (`point.0`), and `?` propagates.  Arguments
   and index expressions are fragment expressions
   (`parseExprF`), so a postfix chain nested inside an
   argument is not modelled.  The interaction with
   binary operators after the chain (the surface Pratt
   loop continuing at lower precedence) is modelled
   separately below, in `ParserPostfixBinary`; here
   the chain parser simply stops.
   Generics and the rest of the declaration grammar stay
   outside.

   Proved for every token list and fuel: a successful
   argument list strictly advances and leaves a suffix
   (`parseArgsF_progress`); a successful chain parse
   returns a postfix extension of its input
   (`PostfixChain`), leaves a suffix remainder, never
   goes backwards, and leaves the input untouched only
   when it returns the input expression
   (`parsePostfixF_spec`); with fuel exceeding the
   token count the remainder cannot start with an
   always-succeeding postfix token (`?`, `.name`,
   `.0`), so the chain is maximal for those
   (`parsePostfixF_maximal_simple`); and a fragment
   primary followed by a postfix chain strictly
   advances (`parsePrimaryPostfixF_progress`).
   Sources: Pratt, "Top down operator precedence",
   POPL 1973 (the precedence-climbing frame the postfix
   layer sits in); the surface shapes are
   `parse_call`/`parse_index`/`parse_member` in
   parser.cpp.  The model and proofs are this
   project's own. -/

theorem TokSuffix.tail {t : FrontTok}
    {rest toks : List FrontTok}
    (h : TokSuffix (t :: rest) toks) :
    TokSuffix rest toks := by
  obtain ⟨pre, rfl⟩ := h
  exact ⟨pre ++ [t], by simp [List.append_assoc]⟩

namespace ParserPostfix

/-- Postfix expression: a fragment primary wrapped in
    call/index/member/propagate layers, innermost first. -/
inductive PExpr where
  | base (e : FrontExpr)
  | call (f : PExpr) (args : List FrontExpr)
  | index (a : PExpr) (i : FrontExpr)
  | member (a : PExpr) (name : String)
  | propagate (a : PExpr)
  deriving DecidableEq, Repr

/-- `PostfixChain e e'`: `e'` is `e` wrapped in a
    (possibly empty) sequence of postfix layers. -/
inductive PostfixChain : PExpr → PExpr → Prop where
  | refl (e : PExpr) : PostfixChain e e
  | call {e e' : PExpr} (args : List FrontExpr) :
      PostfixChain e e' →
      PostfixChain e (PExpr.call e' args)
  | index {e e' : PExpr} (i : FrontExpr) :
      PostfixChain e e' →
      PostfixChain e (PExpr.index e' i)
  | member {e e' : PExpr} (name : String) :
      PostfixChain e e' →
      PostfixChain e (PExpr.member e' name)
  | propagate {e e' : PExpr} :
      PostfixChain e e' →
      PostfixChain e (PExpr.propagate e')

theorem PostfixChain.trans {a b c : PExpr}
    (h₁ : PostfixChain a b) (h₂ : PostfixChain b c) :
    PostfixChain a c := by
  induction h₂ with
  | refl => exact h₁
  | call args _ ih => exact PostfixChain.call args ih
  | index i _ ih => exact PostfixChain.index i ih
  | member name _ ih => exact PostfixChain.member name ih
  | propagate _ ih => exact PostfixChain.propagate ih

/-- Call argument list, after the opening `(`: fragment
    expressions separated by optional commas (the
    surface's optional comma match), closed by `)`.
    Fuel-bounded. -/
def parseArgsF : Nat → List FrontTok →
    Option (List FrontExpr × List FrontTok)
  | 0, _ => none
  | _ + 1, FrontTok.op ")" :: rest => some ([], rest)
  | fuel + 1, toks =>
      match parseExprF fuel 0 toks with
      | some (e, FrontTok.op "," :: rest) =>
          match parseArgsF fuel rest with
          | some (args, rest') => some (e :: args, rest')
          | none => none
      | some (e, FrontTok.op ")" :: rest) =>
          some ([e], rest)
      | some (e, rest) =>
          match parseArgsF fuel rest with
          | some (args, rest') => some (e :: args, rest')
          | none => none
      | none => none

theorem parseArgsF_progress : ∀ (fuel : Nat)
    (toks : List FrontTok) (args : List FrontExpr)
    (rest : List FrontTok),
    parseArgsF fuel toks = some (args, rest) →
    rest.length < toks.length ∧ TokSuffix rest toks := by
  intro fuel
  induction fuel with
  | zero =>
      intro toks args rest h
      simp [parseArgsF] at h
  | succ fuel ih =>
      intro toks args rest h
      cases toks with
      | nil =>
          simp only [parseArgsF] at h
          cases hExpr : parseExprF fuel 0 [] with
          | none => simp [hExpr] at h
          | some p =>
              obtain ⟨e, rest₁⟩ := p
              have := parseExprF_progress hExpr
              simp at this
      | cons t toks =>
          by_cases ht : t = FrontTok.op ")"
          · subst ht
            simp only [parseArgsF] at h
            injection h with h
            obtain ⟨-, rfl⟩ := Prod.mk.inj h
            exact ⟨by simp, ⟨[FrontTok.op ")"], rfl⟩⟩
          · have hstep : parseArgsF (fuel + 1) (t :: toks) =
                match parseExprF fuel 0 (t :: toks) with
                | some (e, FrontTok.op "," :: rest) =>
                    match parseArgsF fuel rest with
                    | some (args, rest') =>
                        some (e :: args, rest')
                    | none => none
                | some (e, FrontTok.op ")" :: rest) =>
                    some ([e], rest)
                | some (e, rest) =>
                    match parseArgsF fuel rest with
                    | some (args, rest') =>
                        some (e :: args, rest')
                    | none => none
                | none => none := by
              cases t <;> simp [parseArgsF, ht]
            rw [hstep] at h
            cases hExpr : parseExprF fuel 0 (t :: toks) with
            | none => simp [hExpr] at h
            | some p =>
                obtain ⟨e, rest₁⟩ := p
                obtain ⟨hlen₁, hsuf₁⟩ :=
                  parseExprF_progress hExpr
                cases rest₁ with
                | nil =>
                    simp only [hExpr] at h
                    cases hArgs : parseArgsF fuel [] with
                    | none => simp [hArgs] at h
                    | some q =>
                        obtain ⟨args₁, rest₂⟩ := q
                        obtain ⟨hlen₂, hsuf₂⟩ :=
                          ih [] args₁ rest₂ hArgs
                        simp at hlen₂
                | cons t₁ rest₁ =>
                    by_cases ht₁ : t₁ = FrontTok.op ","
                    · subst ht₁
                      simp only [hExpr] at h
                      cases hArgs : parseArgsF fuel rest₁ with
                      | none => simp [hArgs] at h
                      | some q =>
                          obtain ⟨args₁, rest₂⟩ := q
                          simp only [hArgs] at h
                          injection h with h
                          obtain ⟨-, rfl⟩ := Prod.mk.inj h
                          obtain ⟨hlen₂, hsuf₂⟩ :=
                            ih rest₁ args₁ rest₂ hArgs
                          exact ⟨by simp at hlen₁ ⊢; omega,
                            hsuf₂.trans hsuf₁.tail⟩
                    · by_cases ht₂ : t₁ = FrontTok.op ")"
                      · subst ht₂
                        simp only [hExpr] at h
                        injection h with h
                        obtain ⟨-, rfl⟩ := Prod.mk.inj h
                        exact ⟨by simp at hlen₁ ⊢; omega,
                          hsuf₁.tail⟩
                      · have hmatch :
                            (match some (e, t₁ :: rest₁) with
                            | some (e, FrontTok.op "," :: rest) =>
                                match parseArgsF fuel rest with
                                | some (args, rest') =>
                                    some (e :: args, rest')
                                | none => none
                            | some (e, FrontTok.op ")" :: rest) =>
                                some ([e], rest)
                            | some (e, rest) =>
                                match parseArgsF fuel rest with
                                | some (args, rest') =>
                                    some (e :: args, rest')
                                | none => none
                            | none => none) =
                            match parseArgsF fuel
                                (t₁ :: rest₁) with
                            | some (args, rest') =>
                                some (e :: args, rest')
                            | none => none := by
                          cases t₁ <;> simp [ht₁, ht₂]
                        simp only [hExpr] at h
                        rw [hmatch] at h
                        cases hArgs :
                            parseArgsF fuel (t₁ :: rest₁) with
                        | none => simp [hArgs] at h
                        | some q =>
                            obtain ⟨args₁, rest₂⟩ := q
                            simp only [hArgs] at h
                            injection h with h
                            obtain ⟨-, rfl⟩ := Prod.mk.inj h
                            obtain ⟨hlen₂, hsuf₂⟩ :=
                              ih (t₁ :: rest₁) args₁ rest₂
                                hArgs
                            exact ⟨by
                              simp at hlen₁ hlen₂ ⊢; omega,
                              hsuf₂.trans hsuf₁⟩

/-- The postfix chain parser: call/index/member/`?`
    layers over an already-parsed primary, in surface
    order, stopping at the first non-postfix token.
    Fuel-bounded; failure is `none`, a definite error
    (unclosed call/index, bad argument). -/
def parsePostfixF : Nat → PExpr → List FrontTok →
    Option (PExpr × List FrontTok)
  | 0, e, toks => some (e, toks)
  | fuel + 1, e, toks =>
      match toks with
      | FrontTok.op "(" :: rest =>
          match parseArgsF fuel rest with
          | some (args, rest') =>
              parsePostfixF fuel (PExpr.call e args) rest'
          | none => none
      | FrontTok.op "[" :: rest =>
          match parseExprF fuel 0 rest with
          | some (i, FrontTok.op "]" :: rest') =>
              parsePostfixF fuel (PExpr.index e i) rest'
          | _ => none
      | FrontTok.op "." :: FrontTok.ident s :: rest =>
          parsePostfixF fuel (PExpr.member e s) rest
      | FrontTok.op "." :: FrontTok.intLit s "" :: rest =>
          parsePostfixF fuel (PExpr.member e s) rest
      | FrontTok.op "?" :: rest =>
          parsePostfixF fuel (PExpr.propagate e) rest
      | _ => some (e, toks)
/-- Equation: call layer. -/
theorem parsePostfixF_call (fuel : Nat) (e : PExpr)
    (toks : List FrontTok) :
    parsePostfixF (fuel + 1) e (FrontTok.op "(" :: toks) =
      match parseArgsF fuel toks with
      | some (args, rest') =>
          parsePostfixF fuel (PExpr.call e args) rest'
      | none => none := rfl

/-- Equation: index layer. -/
theorem parsePostfixF_index (fuel : Nat) (e : PExpr)
    (toks : List FrontTok) :
    parsePostfixF (fuel + 1) e (FrontTok.op "[" :: toks) =
      match parseExprF fuel 0 toks with
      | some (i, FrontTok.op "]" :: rest') =>
          parsePostfixF fuel (PExpr.index e i) rest'
      | _ => none := rfl

/-- Equation: member layer, named field. -/
theorem parsePostfixF_member_ident (fuel : Nat)
    (e : PExpr) (s : String) (toks : List FrontTok) :
    parsePostfixF (fuel + 1) e
        (FrontTok.op "." :: FrontTok.ident s :: toks) =
      parsePostfixF fuel (PExpr.member e s) toks := rfl

/-- Equation: member layer, tuple position. -/
theorem parsePostfixF_member_int (fuel : Nat)
    (e : PExpr) (s : String) (toks : List FrontTok) :
    parsePostfixF (fuel + 1) e
        (FrontTok.op "." :: FrontTok.intLit s "" :: toks) =
      parsePostfixF fuel (PExpr.member e s) toks := rfl

/-- Equation: propagate layer. -/
theorem parsePostfixF_propagate (fuel : Nat) (e : PExpr)
    (toks : List FrontTok) :
    parsePostfixF (fuel + 1) e (FrontTok.op "?" :: toks) =
      parsePostfixF fuel (PExpr.propagate e) toks := rfl

/-- Stopping: a non-postfix head token ends the chain. -/
theorem parsePostfixF_stop {fuel : Nat} {e : PExpr}
    {t : FrontTok} {toks : List FrontTok}
    (h : ∀ o, t = FrontTok.op o →
      o ≠ "(" ∧ o ≠ "[" ∧ o ≠ "." ∧ o ≠ "?") :
    parsePostfixF (fuel + 1) e (t :: toks) =
      some (e, t :: toks) := by
  cases t with
  | op o =>
      obtain ⟨h1, h2, h3, h4⟩ := h o rfl
      simp [parsePostfixF, h1, h2, h3, h4]
  | _ => simp [parsePostfixF]

/-- Stopping after a dot with no field name/position. -/
theorem parsePostfixF_dot_stop {fuel : Nat} {e : PExpr}
    {t₁ : FrontTok} {toks : List FrontTok}
    (h1 : ∀ s, t₁ ≠ FrontTok.ident s)
    (h2 : ∀ s, t₁ ≠ FrontTok.intLit s "") :
    parsePostfixF (fuel + 1) e
        (FrontTok.op "." :: t₁ :: toks) =
      some (e, FrontTok.op "." :: t₁ :: toks) := by
  cases t₁ with
  | ident s => exact absurd rfl (h1 s)
  | intLit s sfx =>
      by_cases hsfx : sfx = ""
      · subst hsfx
        exact absurd rfl (h2 s)
      · simp [parsePostfixF, hsfx]
  | _ => simp [parsePostfixF]

/-- Chain-parse specification: the result is a postfix
    extension of the input, the remainder is a suffix
    that never goes backwards, and an untouched
    remainder means the input expression itself. -/
theorem parsePostfixF_spec : ∀ (fuel : Nat) (e : PExpr)
    (toks : List FrontTok) (e' : PExpr)
    (rest : List FrontTok),
    parsePostfixF fuel e toks = some (e', rest) →
    PostfixChain e e' ∧ rest.length ≤ toks.length ∧
      TokSuffix rest toks ∧ (rest = toks → e' = e) := by
  intro fuel
  induction fuel with
  | zero =>
      intro e toks e' rest h
      simp only [parsePostfixF] at h
      injection h with h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨PostfixChain.refl e, Nat.le_refl _,
        ⟨[], rfl⟩, fun _ => rfl⟩
  | succ fuel ih =>
      intro e toks e' rest h
      cases toks with
      | nil =>
          have hstop : parsePostfixF (fuel + 1) e [] =
              some (e, []) := rfl
          rw [hstop] at h
          injection h with h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          exact ⟨PostfixChain.refl e, Nat.le_refl _,
            ⟨[], rfl⟩, fun _ => rfl⟩
      | cons t toks =>
          by_cases ht : ∃ o, t = FrontTok.op o ∧
              (o = "(" ∨ o = "[" ∨ o = "." ∨ o = "?")
          · obtain ⟨o, rfl, ho⟩ := ht
            rcases ho with rfl | rfl | rfl | rfl
            · rw [parsePostfixF_call] at h
              cases hArgs : parseArgsF fuel toks with
              | none => simp [hArgs] at h
              | some q =>
                  obtain ⟨args, rest₁⟩ := q
                  simp only [hArgs] at h
                  obtain ⟨hlen₁, hsuf₁⟩ :=
                    parseArgsF_progress fuel toks args
                      rest₁ hArgs
                  obtain ⟨hchain, hlen₂, hsuf₂, -⟩ :=
                    ih _ rest₁ e' rest h
                  refine ⟨PostfixChain.trans
                      (PostfixChain.call args
                        (PostfixChain.refl e)) hchain,
                    by simp; omega,
                    hsuf₂.trans hsuf₁.cons, ?_⟩
                  intro hrest
                  rw [hrest] at hlen₂
                  simp at hlen₂
                  omega
            · rw [parsePostfixF_index] at h
              cases hExpr : parseExprF fuel 0 toks with
              | none => simp [hExpr] at h
              | some p =>
                  obtain ⟨i, rest₁⟩ := p
                  obtain ⟨hlen₁, hsuf₁⟩ :=
                    parseExprF_progress hExpr
                  cases rest₁ with
                  | nil => simp [hExpr] at h
                  | cons t₁ rest₁ =>
                      by_cases ht₁ : t₁ = FrontTok.op "]"
                      · subst ht₁
                        simp only [hExpr] at h
                        obtain ⟨hchain, hlen₂, hsuf₂, -⟩ :=
                          ih _ rest₁ e' rest h
                        refine ⟨PostfixChain.trans
                            (PostfixChain.index i
                              (PostfixChain.refl e)) hchain,
                          by simp at hlen₁ ⊢; omega,
                          hsuf₂.trans hsuf₁.tail.cons, ?_⟩
                        intro hrest
                        rw [hrest] at hlen₂
                        simp at hlen₁ hlen₂
                        omega
                      · have hnone :
                            (match some (i, t₁ :: rest₁) with
                            | some (i, FrontTok.op "]" ::
                                rest') =>
                                parsePostfixF fuel
                                  (PExpr.index e i) rest'
                            | _ => none) = none := by
                          cases t₁ <;> simp [ht₁]
                        simp only [hExpr] at h
                        rw [hnone] at h
                        simp at h
            · cases toks with
              | nil =>
                  have hstop : parsePostfixF (fuel + 1) e
                      [FrontTok.op "."] =
                      some (e, [FrontTok.op "."]) := rfl
                  rw [hstop] at h
                  injection h with h
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
                  exact ⟨PostfixChain.refl e, Nat.le_refl _,
                    ⟨[], rfl⟩, fun _ => rfl⟩
              | cons t₁ toks =>
                  by_cases h1 : ∃ s, t₁ = FrontTok.ident s
                  · obtain ⟨s, rfl⟩ := h1
                    rw [parsePostfixF_member_ident] at h
                    obtain ⟨hchain, hlen₂, hsuf₂, -⟩ :=
                      ih _ toks e' rest h
                    refine ⟨PostfixChain.trans
                        (PostfixChain.member s
                          (PostfixChain.refl e)) hchain,
                      by simp; omega, hsuf₂.cons.cons, ?_⟩
                    intro hrest
                    rw [hrest] at hlen₂
                    simp at hlen₂
                    omega
                  · by_cases h2 :
                        ∃ s, t₁ = FrontTok.intLit s ""
                    · obtain ⟨s, rfl⟩ := h2
                      rw [parsePostfixF_member_int] at h
                      obtain ⟨hchain, hlen₂, hsuf₂, -⟩ :=
                        ih _ toks e' rest h
                      refine ⟨PostfixChain.trans
                          (PostfixChain.member s
                            (PostfixChain.refl e)) hchain,
                        by simp; omega, hsuf₂.cons.cons, ?_⟩
                      intro hrest
                      rw [hrest] at hlen₂
                      simp at hlen₂
                      omega
                    · have hstop := parsePostfixF_dot_stop
                          (fuel := fuel) (e := e)
                          (t₁ := t₁) (toks := toks)
                          (fun s hs => h1 ⟨s, hs⟩)
                          (fun s hs => h2 ⟨s, hs⟩)
                      rw [hstop] at h
                      injection h with h
                      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
                      exact ⟨PostfixChain.refl e,
                        Nat.le_refl _, ⟨[], rfl⟩,
                        fun _ => rfl⟩
            · rw [parsePostfixF_propagate] at h
              obtain ⟨hchain, hlen₂, hsuf₂, -⟩ :=
                ih _ toks e' rest h
              refine ⟨PostfixChain.trans
                  (PostfixChain.propagate
                    (PostfixChain.refl e)) hchain,
                by simp; omega, hsuf₂.cons, ?_⟩
              intro hrest
              rw [hrest] at hlen₂
              simp at hlen₂
              omega
          · have hstop := parsePostfixF_stop
                (fuel := fuel) (e := e) (t := t)
                (toks := toks) (fun o ho => by
                  by_cases h1 : o = "("
                  · exact absurd ⟨o, ho, Or.inl h1⟩ ht
                  by_cases h2 : o = "["
                  · exact absurd ⟨o, ho,
                      Or.inr (Or.inl h2)⟩ ht
                  by_cases h3 : o = "."
                  · exact absurd ⟨o, ho,
                      Or.inr (Or.inr (Or.inl h3))⟩ ht
                  by_cases h4 : o = "?"
                  · exact absurd ⟨o, ho,
                      Or.inr (Or.inr (Or.inr h4))⟩ ht
                  exact ⟨h1, h2, h3, h4⟩)
            rw [hstop] at h
            injection h with h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
            exact ⟨PostfixChain.refl e, Nat.le_refl _,
              ⟨[], rfl⟩, fun _ => rfl⟩

/-- An always-succeeding postfix head: `?`, `.name`, or
    tuple-position `.0`. -/
def StartsSimplePostfix : List FrontTok → Prop
  | FrontTok.op "?" :: _ => True
  | FrontTok.op "." :: FrontTok.ident _ :: _ => True
  | FrontTok.op "." :: FrontTok.intLit _ "" :: _ => True
  | _ => False

/-- Maximality for the always-succeeding postfix
    tokens: with fuel exceeding the token count, a
    successful chain parse cannot stop in front of one. -/
theorem parsePostfixF_maximal_simple :
    ∀ (fuel : Nat) (e : PExpr) (toks : List FrontTok)
      (e' : PExpr) (rest : List FrontTok),
      toks.length < fuel →
      parsePostfixF fuel e toks = some (e', rest) →
      ¬ StartsSimplePostfix rest := by
  intro fuel
  induction fuel with
  | zero =>
      intro e toks e' rest hfuel _
      simp at hfuel
  | succ fuel ih =>
      intro e toks e' rest hfuel h
      cases toks with
      | nil =>
          have hstop : parsePostfixF (fuel + 1) e [] =
              some (e, []) := rfl
          rw [hstop] at h
          injection h with h
          obtain ⟨-, rfl⟩ := Prod.mk.inj h
          simp [StartsSimplePostfix]
      | cons t toks =>
          by_cases ht : ∃ o, t = FrontTok.op o ∧
              (o = "(" ∨ o = "[" ∨ o = "." ∨ o = "?")
          · obtain ⟨o, rfl, ho⟩ := ht
            rcases ho with rfl | rfl | rfl | rfl
            · rw [parsePostfixF_call] at h
              cases hArgs : parseArgsF fuel toks with
              | none => simp [hArgs] at h
              | some q =>
                  obtain ⟨args, rest₁⟩ := q
                  simp only [hArgs] at h
                  obtain ⟨hlen₁, -⟩ :=
                    parseArgsF_progress fuel toks args
                      rest₁ hArgs
                  exact ih _ rest₁ e' rest
                    (by simp at hfuel; omega) h
            · rw [parsePostfixF_index] at h
              cases hExpr : parseExprF fuel 0 toks with
              | none => simp [hExpr] at h
              | some p =>
                  obtain ⟨i, rest₁⟩ := p
                  obtain ⟨hlen₁, -⟩ :=
                    parseExprF_progress hExpr
                  cases rest₁ with
                  | nil => simp [hExpr] at h
                  | cons t₁ rest₁ =>
                      by_cases ht₁ : t₁ = FrontTok.op "]"
                      · subst ht₁
                        simp only [hExpr] at h
                        exact ih _ rest₁ e' rest
                          (by simp at hfuel hlen₁; omega) h
                      · have hnone :
                            (match some (i, t₁ :: rest₁) with
                            | some (i, FrontTok.op "]" ::
                                rest') =>
                                parsePostfixF fuel
                                  (PExpr.index e i) rest'
                            | _ => none) = none := by
                          cases t₁ <;> simp [ht₁]
                        simp only [hExpr] at h
                        rw [hnone] at h
                        simp at h
            · cases toks with
              | nil =>
                  have hstop : parsePostfixF (fuel + 1) e
                      [FrontTok.op "."] =
                      some (e, [FrontTok.op "."]) := rfl
                  rw [hstop] at h
                  injection h with h
                  obtain ⟨-, rfl⟩ := Prod.mk.inj h
                  simp [StartsSimplePostfix]
              | cons t₁ toks =>
                  by_cases h1 : ∃ s, t₁ = FrontTok.ident s
                  · obtain ⟨s, rfl⟩ := h1
                    rw [parsePostfixF_member_ident] at h
                    exact ih _ toks e' rest
                      (by simp at hfuel; omega) h
                  · by_cases h2 :
                        ∃ s, t₁ = FrontTok.intLit s ""
                    · obtain ⟨s, rfl⟩ := h2
                      rw [parsePostfixF_member_int] at h
                      exact ih _ toks e' rest
                        (by simp at hfuel; omega) h
                    · have hstop := parsePostfixF_dot_stop
                          (fuel := fuel) (e := e)
                          (t₁ := t₁) (toks := toks)
                          (fun s hs => h1 ⟨s, hs⟩)
                          (fun s hs => h2 ⟨s, hs⟩)
                      rw [hstop] at h
                      injection h with h
                      obtain ⟨-, rfl⟩ := Prod.mk.inj h
                      intro hstart
                      cases t₁ <;>
                        simp_all [StartsSimplePostfix]
            · rw [parsePostfixF_propagate] at h
              exact ih _ toks e' rest
                (by simp at hfuel; omega) h
          · have hstop := parsePostfixF_stop
                (fuel := fuel) (e := e) (t := t)
                (toks := toks) (fun o ho => by
                  by_cases h1 : o = "("
                  · exact absurd ⟨o, ho, Or.inl h1⟩ ht
                  by_cases h2 : o = "["
                  · exact absurd ⟨o, ho,
                      Or.inr (Or.inl h2)⟩ ht
                  by_cases h3 : o = "."
                  · exact absurd ⟨o, ho,
                      Or.inr (Or.inr (Or.inl h3))⟩ ht
                  by_cases h4 : o = "?"
                  · exact absurd ⟨o, ho,
                      Or.inr (Or.inr (Or.inr h4))⟩ ht
                  exact ⟨h1, h2, h3, h4⟩)
            rw [hstop] at h
            injection h with h
            obtain ⟨-, rfl⟩ := Prod.mk.inj h
            cases t with
            | op o =>
                have ho : o ≠ "?" ∧ o ≠ "." := by
                  constructor <;> intro ho
                  · exact ht ⟨o, rfl,
                      Or.inr (Or.inr (Or.inr ho))⟩
                  · exact ht ⟨o, rfl,
                      Or.inr (Or.inr (Or.inl ho))⟩
                simp [StartsSimplePostfix, ho.1, ho.2]
            | _ => simp [StartsSimplePostfix]

/-- A fragment primary, without the Pratt continuation:
    literals, identifiers, and a parenthesised fragment
    expression.  This is what the postfix chain wraps. -/
def parsePrimaryF : Nat → List FrontTok →
    Option (FrontExpr × List FrontTok)
  | 0, _ => none
  | _ + 1, FrontTok.intLit s "" :: rest =>
      some (FrontExpr.intLit (digitsValue s), rest)
  | _ + 1, FrontTok.floatLit s _ :: rest =>
      some (FrontExpr.floatLit s, rest)
  | _ + 1, FrontTok.stringLit s :: rest =>
      some (FrontExpr.stringLit s, rest)
  | _ + 1, FrontTok.ident s :: rest =>
      some (FrontExpr.var s, rest)
  | fuel + 1, FrontTok.op "(" :: rest =>
      match parseExprF fuel 0 rest with
      | some (e, FrontTok.op ")" :: rest') => some (e, rest')
      | _ => none
  | _ + 1, _ => none

theorem parsePrimaryF_progress {fuel : Nat}
    {toks : List FrontTok} {e : FrontExpr}
    {rest : List FrontTok}
    (h : parsePrimaryF fuel toks = some (e, rest)) :
    rest.length < toks.length ∧ TokSuffix rest toks := by
  cases fuel with
  | zero => simp [parsePrimaryF] at h
  | succ fuel =>
      cases toks with
      | nil => simp [parsePrimaryF] at h
      | cons t toks =>
          cases t with
          | intLit s sfx =>
              by_cases hsfx : sfx = ""
              · subst hsfx
                have heq : parsePrimaryF (fuel + 1)
                    (FrontTok.intLit s "" :: toks) =
                    some (FrontExpr.intLit (digitsValue s),
                      toks) := rfl
                rw [heq] at h
                injection h with h
                obtain ⟨-, rfl⟩ := Prod.mk.inj h
                exact ⟨by simp, ⟨[_], rfl⟩⟩
              · simp [parsePrimaryF, hsfx] at h
          | floatLit s sfx =>
              have heq : parsePrimaryF (fuel + 1)
                  (FrontTok.floatLit s sfx :: toks) =
                  some (FrontExpr.floatLit s, toks) := rfl
              rw [heq] at h
              injection h with h
              obtain ⟨-, rfl⟩ := Prod.mk.inj h
              exact ⟨by simp, ⟨[_], rfl⟩⟩
          | stringLit s =>
              have heq : parsePrimaryF (fuel + 1)
                  (FrontTok.stringLit s :: toks) =
                  some (FrontExpr.stringLit s, toks) := rfl
              rw [heq] at h
              injection h with h
              obtain ⟨-, rfl⟩ := Prod.mk.inj h
              exact ⟨by simp, ⟨[_], rfl⟩⟩
          | ident s =>
              have heq : parsePrimaryF (fuel + 1)
                  (FrontTok.ident s :: toks) =
                  some (FrontExpr.var s, toks) := rfl
              rw [heq] at h
              injection h with h
              obtain ⟨-, rfl⟩ := Prod.mk.inj h
              exact ⟨by simp, ⟨[_], rfl⟩⟩
          | op o =>
              by_cases ho : o = "("
              · subst ho
                have heq : parsePrimaryF (fuel + 1)
                    (FrontTok.op "(" :: toks) =
                    match parseExprF fuel 0 toks with
                    | some (e, FrontTok.op ")" :: rest') =>
                        some (e, rest')
                    | _ => none := rfl
                rw [heq] at h
                cases hExpr : parseExprF fuel 0 toks with
                | none => simp [hExpr] at h
                | some p =>
                    obtain ⟨e₁, rest₁⟩ := p
                    obtain ⟨hlen₁, hsuf₁⟩ :=
                      parseExprF_progress hExpr
                    cases rest₁ with
                    | nil => simp [hExpr] at h
                    | cons t₁ rest₁ =>
                        by_cases ht₁ : t₁ = FrontTok.op ")"
                        · subst ht₁
                          simp only [hExpr] at h
                          injection h with h
                          obtain ⟨-, rfl⟩ := Prod.mk.inj h
                          exact ⟨by
                            simp at hlen₁ ⊢; omega,
                            hsuf₁.tail.cons⟩
                        · have hnone :
                              (match some (e₁, t₁ :: rest₁)
                                with
                              | some (e, FrontTok.op ")" ::
                                  rest') => some (e, rest')
                              | _ => none) = none := by
                            cases t₁ <;> simp [ht₁]
                          simp only [hExpr] at h
                          rw [hnone] at h
                          simp at h
              · simp [parsePrimaryF, ho] at h
          | _ => simp [parsePrimaryF] at h

/-- Primary followed by its postfix chain. -/
def parsePrimaryPostfixF (fuel : Nat)
    (toks : List FrontTok) :
    Option (PExpr × List FrontTok) :=
  match parsePrimaryF fuel toks with
  | some (e, rest) =>
      parsePostfixF fuel (PExpr.base e) rest
  | none => none

/-- Primary-plus-postfix strictly advances, leaves a
    suffix, and the result is a postfix extension of
    the primary. -/
theorem parsePrimaryPostfixF_progress {fuel : Nat}
    {toks : List FrontTok} {e' : PExpr}
    {rest : List FrontTok}
    (h : parsePrimaryPostfixF fuel toks = some (e', rest)) :
    rest.length < toks.length ∧ TokSuffix rest toks ∧
      ∃ e, PostfixChain (PExpr.base e) e' := by
  simp only [parsePrimaryPostfixF] at h
  cases hPrim : parsePrimaryF fuel toks with
  | none => simp [hPrim] at h
  | some p =>
      obtain ⟨e, rest₁⟩ := p
      simp only [hPrim] at h
      obtain ⟨hlen₁, hsuf₁⟩ := parsePrimaryF_progress hPrim
      obtain ⟨hchain, hlen₂, hsuf₂, -⟩ :=
        parsePostfixF_spec fuel (PExpr.base e) rest₁ e'
          rest h
      exact ⟨by omega, hsuf₂.trans hsuf₁, e, hchain⟩

-- `f(x, 1)[0].field?` as a chain over `f`.
example :
    parsePrimaryPostfixF 20
      [FrontTok.ident "f", FrontTok.op "(",
        FrontTok.ident "x", FrontTok.op ",",
        FrontTok.intLit "1" "", FrontTok.op ")",
        FrontTok.op "[", FrontTok.intLit "0" "",
        FrontTok.op "]", FrontTok.op ".",
        FrontTok.ident "field", FrontTok.op "?"] =
      some (PExpr.propagate
        (PExpr.member
          (PExpr.index
            (PExpr.call (PExpr.base (FrontExpr.var "f"))
              [FrontExpr.var "x", FrontExpr.intLit 1])
            (FrontExpr.intLit 0))
          "field"), []) := by decide

-- Tuple position and trailing comma / juxtaposed args.
example :
    parsePrimaryPostfixF 20
      [FrontTok.ident "point", FrontTok.op ".",
        FrontTok.intLit "0" "", FrontTok.op ".",
        FrontTok.intLit "1" ""] =
      some (PExpr.member
        (PExpr.member (PExpr.base (FrontExpr.var "point"))
          "0") "1", []) := by decide

example :
    parsePrimaryPostfixF 20
      [FrontTok.ident "f", FrontTok.op "(",
        FrontTok.ident "x", FrontTok.op ",",
        FrontTok.op ")"] =
      some (PExpr.call (PExpr.base (FrontExpr.var "f"))
        [FrontExpr.var "x"], []) := by decide

example :
    parsePrimaryPostfixF 20
      [FrontTok.ident "f", FrontTok.op "(",
        FrontTok.ident "x", FrontTok.ident "y",
        FrontTok.op ")"] =
      some (PExpr.call (PExpr.base (FrontExpr.var "f"))
        [FrontExpr.var "x", FrontExpr.var "y"],
        []) := by decide

-- Definite errors: unclosed call, unclosed index.
example :
    parsePrimaryPostfixF 20
      [FrontTok.ident "f", FrontTok.op "(",
        FrontTok.ident "x"] = none := by decide

example :
    parsePrimaryPostfixF 20
      [FrontTok.ident "a", FrontTok.op "[",
        FrontTok.intLit "0" ""] = none := by decide

-- The chain stops at a binary operator.
example :
    parsePrimaryPostfixF 20
      [FrontTok.ident "a", FrontTok.op ".",
        FrontTok.ident "b", FrontTok.op "+",
        FrontTok.intLit "1" ""] =
      some (PExpr.member (PExpr.base (FrontExpr.var "a"))
        "b",
        [FrontTok.op "+", FrontTok.intLit "1" ""]) := by
  decide

end ParserPostfix

/- ── Parser postfix/binary interaction ────────────────────

   The `ParserPostfix` chain parser above stops at the
   first non-postfix token, so how a completed chain
   interacts with a following binary operator (and how a
   chain on the right of one is gathered) was outside
   the model.  The surface has no separate chain phase:
   `parse_expr` in parser.cpp is one precedence-climbing
   loop, `token_prec` gives call/index/member/`?` the
   top precedence 15 (`Prec::Call`), and `parse_infix`
   dispatches those four to
   `parse_call`/`parse_index`/`parse_member`/propagate
   while every other operator recurses for its right
   side at its own precedence (assignment, the only
   right-associative family, at one below).  This
   section mechanizes that unified loop over the
   fragment primaries: prefix unary `-`/`!`/`~` recurses
   at precedence 14 as on the surface, so a postfix
   layer at 15 is gathered inside the unary operand,
   and a binary right side recurses at the operator's
   precedence, so a chain there is gathered before the
   operator combines.  Pipeline, range and assignment
   right-side precedences coincide with the fragment
   conventions already modelled (`parseContinueF`).

   Proved for every token list, fuel and minimum
   precedence: a successful expression parse strictly
   advances and the loop never goes backwards, both
   leaving suffix remainders (`parseBExprF_progress`,
   `parseBContinueF_progress`); every produced tree is
   well-formed in that binary nodes carry a real infix
   operator, never a postfix one, and unary nodes carry
   `-`/`!`/`~` (`parseBExprF_wf`,
   `parseBContinueF_wf`); and with fuel exceeding the
   token count the remainder head is not consumable at
   the current minimum precedence, except for the
   dot-without-field stop inherited from the chain
   model (`parseBExprF_maximal`,
   `parseBContinueF_maximal`), so at minimum precedence
   at most 14 a successful parse never stops in front
   of `?`, `.name` or `.0`
   (`parseBExprF_not_startsSimplePostfix`).  Shape
   theorems pin the interaction for all names:
   `a.b + c`, `a + b.c`, `-a.b`, `a.b * c + d`,
   `a = b.c`, and stopping at precedence 15.

   Honest scope: call arguments and index expressions
   are still fragment expressions, so a postfix chain
   nested inside an argument is not modelled; the
   address-of/dereference prefix operators, lambdas,
   generics and the declaration grammar stay outside;
   a dot with no field name or tuple position stops
   the loop here, where the surface `parse_member`
   consumes the dot with an empty value.  Sources:
   Pratt, "Top down operator precedence", POPL 1973
   (the precedence-climbing frame); `parse_expr`,
   `parse_infix`, `token_prec` and `is_right_assoc` in
   parser.cpp for the dispatch and table.  The model
   and proofs are this project's own. -/

namespace ParserPostfixBinary

open ParserPostfix

/-- Unified expression: a fragment primary wrapped in
    postfix layers, prefix unary, and binary operators,
    as the surface Pratt loop builds it. -/
inductive BExpr where
  | base (e : FrontExpr)
  | call (f : BExpr) (args : List FrontExpr)
  | index (a : BExpr) (i : FrontExpr)
  | member (a : BExpr) (name : String)
  | propagate (a : BExpr)
  | unary (op : String) (e : BExpr)
  | binary (op : String) (l r : BExpr)
  deriving DecidableEq, Repr

/-- The four postfix operators dispatched by
    `parse_infix` at precedence 15. -/
def isPostfixOp (o : String) : Bool :=
  o == "(" || o == "[" || o == "." || o == "?"

theorem isPostfixOp_eq_false {o : String}
    (h1 : o ≠ "(") (h2 : o ≠ "[") (h3 : o ≠ ".")
    (h4 : o ≠ "?") : isPostfixOp o = false := by
  simp [isPostfixOp, h1, h2, h3, h4]

theorem isPostfixOp_eq_false_of_rightAssoc {o : String}
    (h : frontRightAssoc o = true) :
    isPostfixOp o = false := by
  have hmem : o ∈ frontAssignOps :=
    (frontRightAssoc_iff o).mp h
  simp [frontAssignOps] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;> decide

/-- Well-formed unified tree: binary nodes carry a real
    infix operator (non-zero precedence, never a
    postfix operator) and unary nodes carry one of the
    three modelled prefix operators. -/
inductive BExprWF : BExpr → Prop where
  | base (e : FrontExpr) : BExprWF (BExpr.base e)
  | call {f : BExpr} (args : List FrontExpr) :
      BExprWF f → BExprWF (BExpr.call f args)
  | index {a : BExpr} (i : FrontExpr) :
      BExprWF a → BExprWF (BExpr.index a i)
  | member {a : BExpr} (name : String) :
      BExprWF a → BExprWF (BExpr.member a name)
  | propagate {a : BExpr} :
      BExprWF a → BExprWF (BExpr.propagate a)
  | unary {e : BExpr} {op : String} :
      (op = "-" ∨ op = "!" ∨ op = "~") → BExprWF e →
      BExprWF (BExpr.unary op e)
  | binary {l r : BExpr} {op : String} :
      frontPrec op ≠ 0 → isPostfixOp op = false →
      BExprWF l → BExprWF r →
      BExprWF (BExpr.binary op l r)

/-- The dot-without-field stop: a `.` not followed by a
    field name or tuple position, where this model
    stops the loop (the surface consumes the dot with
    an empty member value). -/
def DotStop : List FrontTok → Prop
  | FrontTok.op "." :: FrontTok.ident _ :: _ => False
  | FrontTok.op "." :: FrontTok.intLit _ "" :: _ => False
  | FrontTok.op "." :: _ => True
  | _ => False

/- The unified precedence-climbing loop, mirroring
   `parse_expr`/`parse_prefix`/`parse_infix`: prefix
   unary at precedence 14, fragment primaries, then
   the loop dispatching postfix operators at
   precedence 15 and binary operators at their table
   precedence.  Fuel-bounded; failure is `none`, a
   definite error (unclosed call/index, bad
   argument, missing operand). -/
mutual
def parseBExprF : Nat → Nat → List FrontTok →
    Option (BExpr × List FrontTok)
  | 0, _, _ => none
  | fuel + 1, minPrec, toks =>
      match toks with
      | FrontTok.op "-" :: rest =>
          match parseBExprF fuel 14 rest with
          | some (e, rest') =>
              parseBContinueF fuel minPrec
                (BExpr.unary "-" e) rest'
          | none => none
      | FrontTok.op "!" :: rest =>
          match parseBExprF fuel 14 rest with
          | some (e, rest') =>
              parseBContinueF fuel minPrec
                (BExpr.unary "!" e) rest'
          | none => none
      | FrontTok.op "~" :: rest =>
          match parseBExprF fuel 14 rest with
          | some (e, rest') =>
              parseBContinueF fuel minPrec
                (BExpr.unary "~" e) rest'
          | none => none
      | _ =>
          match parsePrimaryF (fuel + 1) toks with
          | some (e, rest) =>
              parseBContinueF fuel minPrec
                (BExpr.base e) rest
          | none => none

def parseBContinueF : Nat → Nat → BExpr →
    List FrontTok → Option (BExpr × List FrontTok)
  | 0, _, left, toks => some (left, toks)
  | fuel + 1, minPrec, left, toks =>
      match toks with
      | FrontTok.op o :: rest =>
          if frontPrec o = 0 then some (left, toks)
          else if frontRightAssoc o then
            if frontPrec o < minPrec then
              some (left, toks)
            else
              match parseBExprF fuel
                  (frontPrec o - 1) rest with
              | some (rhs, rest') =>
                  parseBContinueF fuel minPrec
                    (BExpr.binary o left rhs) rest'
              | none => none
          else if frontPrec o ≤ minPrec then
            some (left, toks)
          else if o = "(" then
            match parseArgsF fuel rest with
            | some (args, rest') =>
                parseBContinueF fuel minPrec
                  (BExpr.call left args) rest'
            | none => none
          else if o = "[" then
            match parseExprF fuel 0 rest with
            | some (i, FrontTok.op "]" :: rest') =>
                parseBContinueF fuel minPrec
                  (BExpr.index left i) rest'
            | _ => none
          else if o = "." then
            match rest with
            | FrontTok.ident s :: rest' =>
                parseBContinueF fuel minPrec
                  (BExpr.member left s) rest'
            | FrontTok.intLit s "" :: rest' =>
                parseBContinueF fuel minPrec
                  (BExpr.member left s) rest'
            | _ => some (left, toks)
          else if o = "?" then
            parseBContinueF fuel minPrec
              (BExpr.propagate left) rest
          else
            match parseBExprF fuel (frontPrec o) rest with
            | some (rhs, rest') =>
                parseBContinueF fuel minPrec
                  (BExpr.binary o left rhs) rest'
            | none => none
      | _ => some (left, toks)
end

/-- Equation: prefix unary. -/
theorem parseBExprF_unary {fuel minPrec : Nat}
    {u : String} {rest : List FrontTok}
    (hu : u = "-" ∨ u = "!" ∨ u = "~") :
    parseBExprF (fuel + 1) minPrec
        (FrontTok.op u :: rest) =
      match parseBExprF fuel 14 rest with
      | some (e, rest') =>
          parseBContinueF fuel minPrec
            (BExpr.unary u e) rest'
      | none => none := by
  rcases hu with rfl | rfl | rfl <;> rfl

/-- Equation: a non-unary head goes through the
    fragment primary, then the loop. -/
theorem parseBExprF_primary {fuel minPrec : Nat}
    {toks : List FrontTok}
    (h : ∀ (u : String) (rest : List FrontTok),
      u = "-" ∨ u = "!" ∨ u = "~" →
      toks ≠ FrontTok.op u :: rest) :
    parseBExprF (fuel + 1) minPrec toks =
      match parsePrimaryF (fuel + 1) toks with
      | some (e, rest) =>
          parseBContinueF fuel minPrec (BExpr.base e) rest
      | none => none := by
  cases toks with
  | nil => rfl
  | cons t toks =>
      cases t with
      | op o =>
          by_cases ho : o = "-" ∨ o = "!" ∨ o = "~"
          · exact absurd rfl (h o toks ho)
          · have h1 : o ≠ "-" :=
              fun hh => ho (Or.inl hh)
            have h2 : o ≠ "!" :=
              fun hh => ho (Or.inr (Or.inl hh))
            have h3 : o ≠ "~" :=
              fun hh => ho (Or.inr (Or.inr hh))
            simp [parseBExprF, h1, h2, h3]
      | _ => rfl

/-- Equation: the loop at an operator head. -/
theorem parseBContinueF_op (fuel minPrec : Nat)
    (left : BExpr) (o : String) (rest : List FrontTok) :
    parseBContinueF (fuel + 1) minPrec left
        (FrontTok.op o :: rest) =
      if frontPrec o = 0 then
        some (left, FrontTok.op o :: rest)
      else if frontRightAssoc o then
        if frontPrec o < minPrec then
          some (left, FrontTok.op o :: rest)
        else
          match parseBExprF fuel (frontPrec o - 1) rest with
          | some (rhs, rest') =>
              parseBContinueF fuel minPrec
                (BExpr.binary o left rhs) rest'
          | none => none
      else if frontPrec o ≤ minPrec then
        some (left, FrontTok.op o :: rest)
      else if o = "(" then
        match parseArgsF fuel rest with
        | some (args, rest') =>
            parseBContinueF fuel minPrec
              (BExpr.call left args) rest'
        | none => none
      else if o = "[" then
        match parseExprF fuel 0 rest with
        | some (i, FrontTok.op "]" :: rest') =>
            parseBContinueF fuel minPrec
              (BExpr.index left i) rest'
        | _ => none
      else if o = "." then
        match rest with
        | FrontTok.ident s :: rest' =>
            parseBContinueF fuel minPrec
              (BExpr.member left s) rest'
        | FrontTok.intLit s "" :: rest' =>
            parseBContinueF fuel minPrec
              (BExpr.member left s) rest'
        | _ => some (left, FrontTok.op o :: rest)
      else if o = "?" then
        parseBContinueF fuel minPrec
          (BExpr.propagate left) rest
      else
        match parseBExprF fuel (frontPrec o) rest with
        | some (rhs, rest') =>
            parseBContinueF fuel minPrec
              (BExpr.binary o left rhs) rest'
        | none => none := rfl

/-- A stopping loop step: the specification bundle for
    returning the input expression untouched, given the
    head is not consumable (or is a dot stop). -/
theorem continue_stop_spec {fuel minPrec : Nat}
    {left e : BExpr} {toks rest : List FrontTok}
    (hwf : BExprWF left)
    (h : some (left, toks) = some (e, rest))
    (hmax : toks.length < fuel →
      frontConsumable minPrec toks → DotStop toks) :
    rest.length ≤ toks.length ∧ TokSuffix rest toks ∧
      BExprWF e ∧
      (toks.length < fuel →
        frontConsumable minPrec rest → DotStop rest) := by
  injection h with h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  exact ⟨Nat.le_refl _, ⟨[], rfl⟩, hwf, hmax⟩

/-- Combining an advancing first stage with the loop:
    the expression specification at `fuel + 1` from the
    loop specification at `fuel`. -/
theorem expr_of_continue {fuel minPrec : Nat}
    {toks rest₁ rest : List FrontTok} {e : BExpr}
    (hlen₁ : rest₁.length < toks.length)
    (hsuf₁ : TokSuffix rest₁ toks)
    (hcont : rest.length ≤ rest₁.length ∧
      TokSuffix rest rest₁ ∧ BExprWF e ∧
      (rest₁.length < fuel →
        frontConsumable minPrec rest → DotStop rest)) :
    rest.length < toks.length ∧ TokSuffix rest toks ∧
      BExprWF e ∧
      (toks.length < fuel + 1 →
        frontConsumable minPrec rest → DotStop rest) := by
  obtain ⟨hlen₂, hsuf₂, hwf, hmax⟩ := hcont
  exact ⟨by omega, hsuf₂.trans hsuf₁, hwf,
    fun hfuel hcons => hmax (by omega) hcons⟩

/-- Combining a consuming loop step with the remaining
    loop: the loop specification at `fuel + 1` from the
    loop specification at `fuel`. -/
theorem continue_of_step {fuel minPrec : Nat}
    {toks rest₁ rest : List FrontTok} {e : BExpr}
    (hlen₁ : rest₁.length < toks.length)
    (hsuf₁ : TokSuffix rest₁ toks)
    (hcont : rest.length ≤ rest₁.length ∧
      TokSuffix rest rest₁ ∧ BExprWF e ∧
      (rest₁.length < fuel →
        frontConsumable minPrec rest → DotStop rest)) :
    rest.length ≤ toks.length ∧ TokSuffix rest toks ∧
      BExprWF e ∧
      (toks.length < fuel + 1 →
        frontConsumable minPrec rest → DotStop rest) := by
  obtain ⟨hlen₂, hsuf₂, hwf, hmax⟩ := hcont
  exact ⟨by omega, hsuf₂.trans hsuf₁, hwf,
    fun hfuel hcons => hmax (by omega) hcons⟩

/-- Progress, well-formedness and maximality for both
    halves of the unified loop at once, by fuel
    induction. -/
theorem parseB_aux : ∀ fuel : Nat,
    (∀ (minPrec : Nat) (toks : List FrontTok)
        (e : BExpr) (rest : List FrontTok),
      parseBExprF fuel minPrec toks = some (e, rest) →
      rest.length < toks.length ∧ TokSuffix rest toks ∧
        BExprWF e ∧
        (toks.length < fuel →
          frontConsumable minPrec rest → DotStop rest)) ∧
    (∀ (minPrec : Nat) (left : BExpr)
        (toks : List FrontTok) (e : BExpr)
        (rest : List FrontTok),
      BExprWF left →
      parseBContinueF fuel minPrec left toks =
        some (e, rest) →
      rest.length ≤ toks.length ∧ TokSuffix rest toks ∧
        BExprWF e ∧
        (toks.length < fuel →
          frontConsumable minPrec rest → DotStop rest)) := by
  intro fuel
  induction fuel with
  | zero =>
      constructor
      · intro minPrec toks e rest h
        cases h
      · intro minPrec left toks e rest hwf h
        exact continue_stop_spec hwf h
          (fun hfuel =>
            absurd hfuel (Nat.not_lt_zero _))
  | succ fuel ih =>
      obtain ⟨ihExpr, ihCont⟩ := ih
      constructor
      · intro minPrec toks e rest h
        by_cases hhead : ∃ (u : String)
            (rest₀ : List FrontTok),
            (u = "-" ∨ u = "!" ∨ u = "~") ∧
            toks = FrontTok.op u :: rest₀
        · obtain ⟨u, rest₀, hu, rfl⟩ := hhead
          rw [parseBExprF_unary hu] at h
          cases hInner : parseBExprF fuel 14 rest₀ with
          | none => simp [hInner] at h
          | some p =>
              obtain ⟨e₁, rest₁⟩ := p
              simp only [hInner] at h
              obtain ⟨hlen₁, hsuf₁, hwf₁, -⟩ :=
                ihExpr 14 rest₀ e₁ rest₁ hInner
              have hwf' : BExprWF (BExpr.unary u e₁) :=
                BExprWF.unary hu hwf₁
              exact expr_of_continue
                (by simp at hlen₁ ⊢; omega) hsuf₁.cons
                (ihCont minPrec _ rest₁ e rest hwf' h)
        · rw [parseBExprF_primary
            (fun u rest₀ hu hcon =>
              hhead ⟨u, rest₀, hu, hcon⟩)] at h
          cases hPrim : parsePrimaryF (fuel + 1) toks with
          | none => simp [hPrim] at h
          | some p =>
              obtain ⟨e₀, rest₁⟩ := p
              simp only [hPrim] at h
              obtain ⟨hlen₁, hsuf₁⟩ :=
                parsePrimaryF_progress hPrim
              exact expr_of_continue hlen₁ hsuf₁
                (ihCont minPrec _ rest₁ e rest
                  (BExprWF.base e₀) h)
      · intro minPrec left toks e rest hwf h
        cases toks with
        | nil =>
            exact continue_stop_spec hwf h
              (fun _ hcons => by cases hcons)
        | cons t toks =>
            cases t with
            | op o =>
                rw [parseBContinueF_op] at h
                by_cases hprec : frontPrec o = 0
                · rw [if_pos hprec] at h
                  exact continue_stop_spec hwf h
                    (fun _ hcons => by
                      obtain ⟨hprec', -⟩ := hcons
                      exact absurd hprec hprec')
                · rw [if_neg hprec] at h
                  by_cases hra : frontRightAssoc o = true
                  · rw [if_pos hra] at h
                    by_cases hlt : frontPrec o < minPrec
                    · rw [if_pos hlt] at h
                      exact continue_stop_spec hwf h
                        (fun _ hcons => by
                          obtain ⟨-, hcase⟩ := hcons
                          rcases hcase with
                            ⟨-, hle⟩ | ⟨hra', -⟩
                          · omega
                          · rw [hra] at hra'
                            cases hra')
                    · rw [if_neg hlt] at h
                      cases hRhs : parseBExprF fuel
                          (frontPrec o - 1) toks with
                      | none => simp [hRhs] at h
                      | some p =>
                          obtain ⟨rhs, rest₁⟩ := p
                          simp only [hRhs] at h
                          obtain ⟨hlen₁, hsuf₁, hwf₁, -⟩ :=
                            ihExpr _ toks rhs rest₁ hRhs
                          have hwf' : BExprWF
                              (BExpr.binary o left rhs) :=
                            BExprWF.binary hprec
                              (isPostfixOp_eq_false_of_rightAssoc
                                hra) hwf hwf₁
                          exact continue_of_step
                            (by simp at hlen₁ ⊢; omega)
                            hsuf₁.cons
                            (ihCont minPrec _ rest₁ e rest
                              hwf' h)
                  · rw [if_neg hra] at h
                    by_cases hle : frontPrec o ≤ minPrec
                    · rw [if_pos hle] at h
                      exact continue_stop_spec hwf h
                        (fun _ hcons => by
                          obtain ⟨-, hcase⟩ := hcons
                          rcases hcase with
                            ⟨hra', -⟩ | ⟨-, hlt⟩
                          · exact absurd hra' hra
                          · omega)
                    · rw [if_neg hle] at h
                      by_cases ho1 : o = "("
                      · subst ho1
                        rw [if_pos rfl] at h
                        cases hArgs :
                            parseArgsF fuel toks with
                        | none => simp [hArgs] at h
                        | some q =>
                            obtain ⟨args, rest₁⟩ := q
                            simp only [hArgs] at h
                            obtain ⟨hlen₁, hsuf₁⟩ :=
                              parseArgsF_progress fuel
                                toks args rest₁ hArgs
                            exact continue_of_step
                              (by simp at hlen₁ ⊢; omega)
                              hsuf₁.cons
                              (ihCont minPrec _ rest₁ e
                                rest
                                (BExprWF.call args hwf) h)
                      · rw [if_neg ho1] at h
                        by_cases ho2 : o = "["
                        · subst ho2
                          rw [if_pos rfl] at h
                          cases hExpr :
                              parseExprF fuel 0 toks with
                          | none => simp [hExpr] at h
                          | some p =>
                              obtain ⟨i, rest₁⟩ := p
                              obtain ⟨hlen₁, hsuf₁⟩ :=
                                parseExprF_progress hExpr
                              cases rest₁ with
                              | nil => simp [hExpr] at h
                              | cons t₁ rest₁ =>
                                  by_cases ht₁ :
                                      t₁ = FrontTok.op "]"
                                  · subst ht₁
                                    simp only [hExpr] at h
                                    exact continue_of_step
                                      (by
                                        simp at hlen₁ ⊢
                                        omega)
                                      hsuf₁.tail.cons
                                      (ihCont minPrec _
                                        rest₁ e rest
                                        (BExprWF.index i
                                          hwf) h)
                                  · have hnone :
                                        (match some
                                            (i, t₁ :: rest₁)
                                          with
                                        | some (i,
                                            FrontTok.op "]" ::
                                              rest') =>
                                            parseBContinueF
                                              fuel minPrec
                                              (BExpr.index
                                                left i)
                                              rest'
                                        | _ => none) =
                                          none := by
                                      cases t₁ <;>
                                        simp [ht₁]
                                    simp only [hExpr] at h
                                    rw [hnone] at h
                                    cases h
                        · rw [if_neg ho2] at h
                          by_cases ho3 : o = "."
                          · subst ho3
                            rw [if_pos rfl] at h
                            cases toks with
                            | nil =>
                                exact continue_stop_spec
                                  hwf h (fun _ _ => by
                                    simp [DotStop])
                            | cons t₁ toks₁ =>
                                cases t₁ with
                                | ident s =>
                                    change parseBContinueF
                                        fuel minPrec
                                        (BExpr.member left s)
                                        toks₁ =
                                      some (e, rest) at h
                                    exact continue_of_step
                                      (by simp; omega)
                                      ⟨[FrontTok.op ".",
                                        FrontTok.ident s],
                                        rfl⟩
                                      (ihCont minPrec _
                                        toks₁ e rest
                                        (BExprWF.member s
                                          hwf) h)
                                | intLit s sfx =>
                                    by_cases hsfx :
                                        sfx = ""
                                    · subst hsfx
                                      change
                                        parseBContinueF
                                          fuel minPrec
                                          (BExpr.member
                                            left s)
                                          toks₁ =
                                        some (e, rest) at h
                                      exact continue_of_step
                                        (by simp; omega)
                                        ⟨[FrontTok.op ".",
                                          FrontTok.intLit
                                            s ""],
                                          rfl⟩
                                        (ihCont minPrec _
                                          toks₁ e rest
                                          (BExprWF.member s
                                            hwf) h)
                                    · simp [hsfx] at h
                                      obtain ⟨rfl, rfl⟩ := h
                                      exact ⟨Nat.le_refl _,
                                        ⟨[], rfl⟩, hwf,
                                        fun _ _ => by
                                          simp [DotStop,
                                            hsfx]⟩
                                | _ =>
                                    exact
                                      continue_stop_spec
                                        hwf h (fun _ _ => by
                                          simp [DotStop])
                          · rw [if_neg ho3] at h
                            by_cases ho4 : o = "?"
                            · subst ho4
                              rw [if_pos rfl] at h
                              exact continue_of_step
                                (by simp)
                                ⟨[FrontTok.op "?"], rfl⟩
                                (ihCont minPrec _ toks e
                                  rest
                                  (BExprWF.propagate hwf)
                                  h)
                            · rw [if_neg ho4] at h
                              cases hRhs : parseBExprF
                                  fuel (frontPrec o)
                                  toks with
                              | none => simp [hRhs] at h
                              | some p =>
                                  obtain ⟨rhs, rest₁⟩ := p
                                  simp only [hRhs] at h
                                  obtain ⟨hlen₁, hsuf₁,
                                    hwf₁, -⟩ :=
                                    ihExpr _ toks rhs
                                      rest₁ hRhs
                                  have hwf' : BExprWF
                                      (BExpr.binary o
                                        left rhs) :=
                                    BExprWF.binary hprec
                                      (isPostfixOp_eq_false
                                        ho1 ho2 ho3 ho4)
                                      hwf hwf₁
                                  exact continue_of_step
                                    (by
                                      simp at hlen₁ ⊢
                                      omega)
                                    hsuf₁.cons
                                    (ihCont minPrec _
                                      rest₁ e rest hwf' h)
            | _ =>
                exact continue_stop_spec hwf h
                  (fun _ hcons => by cases hcons)

/-- A successful unified expression parse strictly
    advances and leaves a suffix remainder. -/
theorem parseBExprF_progress {fuel minPrec : Nat}
    {toks : List FrontTok} {e : BExpr}
    {rest : List FrontTok}
    (h : parseBExprF fuel minPrec toks = some (e, rest)) :
    rest.length < toks.length ∧ TokSuffix rest toks :=
  let hspec := (parseB_aux fuel).1 minPrec toks e rest h
  ⟨hspec.1, hspec.2.1⟩

/-- The unified loop never goes backwards. -/
theorem parseBContinueF_progress {fuel minPrec : Nat}
    {left e : BExpr} {toks rest : List FrontTok}
    (hwf : BExprWF left)
    (h : parseBContinueF fuel minPrec left toks =
      some (e, rest)) :
    rest.length ≤ toks.length ∧ TokSuffix rest toks :=
  let hspec :=
    (parseB_aux fuel).2 minPrec left toks e rest hwf h
  ⟨hspec.1, hspec.2.1⟩

/-- Every tree the unified expression parser produces
    is well-formed: binary nodes never carry a postfix
    operator. -/
theorem parseBExprF_wf {fuel minPrec : Nat}
    {toks : List FrontTok} {e : BExpr}
    {rest : List FrontTok}
    (h : parseBExprF fuel minPrec toks = some (e, rest)) :
    BExprWF e :=
  ((parseB_aux fuel).1 minPrec toks e rest h).2.2.1

/-- The loop preserves well-formedness. -/
theorem parseBContinueF_wf {fuel minPrec : Nat}
    {left e : BExpr} {toks rest : List FrontTok}
    (hwf : BExprWF left)
    (h : parseBContinueF fuel minPrec left toks =
      some (e, rest)) :
    BExprWF e :=
  ((parseB_aux fuel).2 minPrec left toks e rest hwf
    h).2.2.1

/-- Maximality: with fuel exceeding the token count, a
    successful unified parse stops only where the head
    operator is not consumable at the minimum
    precedence, or at a dot with no field. -/
theorem parseBExprF_maximal {fuel minPrec : Nat}
    {toks : List FrontTok} {e : BExpr}
    {rest : List FrontTok}
    (hfuel : toks.length < fuel)
    (h : parseBExprF fuel minPrec toks = some (e, rest)) :
    frontConsumable minPrec rest → DotStop rest :=
  ((parseB_aux fuel).1 minPrec toks e rest h).2.2.2
    hfuel

/-- Maximality for the loop itself. -/
theorem parseBContinueF_maximal {fuel minPrec : Nat}
    {left e : BExpr} {toks rest : List FrontTok}
    (hwf : BExprWF left)
    (hfuel : toks.length < fuel)
    (h : parseBContinueF fuel minPrec left toks =
      some (e, rest)) :
    frontConsumable minPrec rest → DotStop rest :=
  ((parseB_aux fuel).2 minPrec left toks e rest hwf
    h).2.2.2 hfuel

/-- A dot stop is never an always-succeeding postfix
    head. -/
theorem dotStop_not_startsSimplePostfix
    {toks : List FrontTok} (h : DotStop toks) :
    ¬ StartsSimplePostfix toks := by
  cases toks with
  | nil => simp [StartsSimplePostfix]
  | cons t toks =>
      cases t with
      | op o =>
          by_cases ho : o = "?"
          · subst ho
            simp [DotStop] at h
          · by_cases hd : o = "."
            · subst hd
              cases toks with
              | nil => simp [StartsSimplePostfix]
              | cons t₁ toks₁ =>
                  cases t₁ with
                  | ident s => simp [DotStop] at h
                  | intLit s sfx =>
                      by_cases hsfx : sfx = ""
                      · subst hsfx
                        simp [DotStop] at h
                      · simp [StartsSimplePostfix, hsfx]
                  | _ => simp [StartsSimplePostfix]
            · simp [StartsSimplePostfix, ho, hd]
      | _ => simp [StartsSimplePostfix]

/-- An always-succeeding postfix head is consumable at
    any minimum precedence up to the unary level. -/
theorem frontConsumable_of_startsSimplePostfix
    {minPrec : Nat} {toks : List FrontTok}
    (hmin : minPrec ≤ 14)
    (h : StartsSimplePostfix toks) :
    frontConsumable minPrec toks := by
  cases toks with
  | nil => cases h
  | cons t toks =>
      cases t with
      | op o =>
          by_cases ho : o = "?" ∨ o = "."
          · rcases ho with rfl | rfl
            · exact ⟨by decide, Or.inr ⟨by decide, by
                have h15 : frontPrec "?" = 15 := by
                  decide
                omega⟩⟩
            · exact ⟨by decide, Or.inr ⟨by decide, by
                have h15 : frontPrec "." = 15 := by
                  decide
                omega⟩⟩
          · exfalso
            have h1 : o ≠ "?" :=
              fun hh => ho (Or.inl hh)
            have h2 : o ≠ "." :=
              fun hh => ho (Or.inr hh)
            simp [StartsSimplePostfix, h1, h2] at h
      | _ => cases h

/-- At minimum precedence at most 14, a successful
    unified parse with fuel exceeding the token count
    never stops in front of `?`, `.name` or `.0`: the
    chain is maximal inside the binary loop too. -/
theorem parseBExprF_not_startsSimplePostfix
    {fuel minPrec : Nat} {toks : List FrontTok}
    {e : BExpr} {rest : List FrontTok}
    (hmin : minPrec ≤ 14)
    (hfuel : toks.length < fuel)
    (h : parseBExprF fuel minPrec toks = some (e, rest)) :
    ¬ StartsSimplePostfix rest :=
  fun hstart =>
    dotStop_not_startsSimplePostfix
      (parseBExprF_maximal hfuel h
        (frontConsumable_of_startsSimplePostfix hmin
          hstart)) hstart

/-- Shape: the chain completes before `+` combines,
    for all names. -/
theorem parseBExprF_member_add (a b c : String) :
    parseBExprF 20 0
        [FrontTok.ident a, FrontTok.op ".",
          FrontTok.ident b, FrontTok.op "+",
          FrontTok.ident c] =
      some (BExpr.binary "+"
        (BExpr.member (BExpr.base (FrontExpr.var a)) b)
        (BExpr.base (FrontExpr.var c)), []) := by
  simp [parseBExprF, parseBContinueF, parsePrimaryF,
    frontPrec, frontRightAssoc, frontAssignOps]

/-- Shape: a chain on the right of `+` is gathered
    inside the right side, for all names. -/
theorem parseBExprF_add_member (a b c : String) :
    parseBExprF 20 0
        [FrontTok.ident a, FrontTok.op "+",
          FrontTok.ident b, FrontTok.op ".",
          FrontTok.ident c] =
      some (BExpr.binary "+"
        (BExpr.base (FrontExpr.var a))
        (BExpr.member (BExpr.base (FrontExpr.var b))
          c), []) := by
  simp [parseBExprF, parseBContinueF, parsePrimaryF,
    frontPrec, frontRightAssoc, frontAssignOps]

/-- Shape: prefix unary at precedence 14 gathers the
    postfix layer at 15 into its operand. -/
theorem parseBExprF_unary_member (a b : String) :
    parseBExprF 20 0
        [FrontTok.op "-", FrontTok.ident a,
          FrontTok.op ".", FrontTok.ident b] =
      some (BExpr.unary "-"
        (BExpr.member (BExpr.base (FrontExpr.var a))
          b), []) := by
  simp [parseBExprF, parseBContinueF, parsePrimaryF,
    frontPrec, frontRightAssoc, frontAssignOps]

/-- Shape: `a.b * c + d` groups as `(a.b * c) + d`. -/
theorem parseBExprF_member_mul_add
    (a b c d : String) :
    parseBExprF 24 0
        [FrontTok.ident a, FrontTok.op ".",
          FrontTok.ident b, FrontTok.op "*",
          FrontTok.ident c, FrontTok.op "+",
          FrontTok.ident d] =
      some (BExpr.binary "+"
        (BExpr.binary "*"
          (BExpr.member (BExpr.base (FrontExpr.var a))
            b)
          (BExpr.base (FrontExpr.var c)))
        (BExpr.base (FrontExpr.var d)), []) := by
  simp [parseBExprF, parseBContinueF, parsePrimaryF,
    frontPrec, frontRightAssoc, frontAssignOps]

/-- Shape: assignment gathers a chain on its right. -/
theorem parseBExprF_assign_member (a b c : String) :
    parseBExprF 20 0
        [FrontTok.ident a, FrontTok.op "=",
          FrontTok.ident b, FrontTok.op ".",
          FrontTok.ident c] =
      some (BExpr.binary "="
        (BExpr.base (FrontExpr.var a))
        (BExpr.member (BExpr.base (FrontExpr.var b))
          c), []) := by
  simp [parseBExprF, parseBContinueF, parsePrimaryF,
    frontPrec, frontRightAssoc, frontAssignOps]

/-- Shape: at minimum precedence 15 the loop stops
    before a postfix layer, as the surface loop does
    when `prec ≤ min_prec`. -/
theorem parseBExprF_stop_at_call_prec (a b : String) :
    parseBExprF 20 15
        [FrontTok.ident a, FrontTok.op ".",
          FrontTok.ident b] =
      some (BExpr.base (FrontExpr.var a),
        [FrontTok.op ".", FrontTok.ident b]) := by
  simp [parseBExprF, parseBContinueF, parsePrimaryF,
    frontPrec, frontRightAssoc, frontAssignOps]

-- A full chain, then a binary operator, then a chain.
example :
    parseBExprF 30 0
      [FrontTok.ident "f", FrontTok.op "(",
        FrontTok.ident "x", FrontTok.op ")",
        FrontTok.op "[", FrontTok.intLit "0" "",
        FrontTok.op "]", FrontTok.op "?",
        FrontTok.op "+", FrontTok.ident "g",
        FrontTok.op ".", FrontTok.ident "field"] =
      some (BExpr.binary "+"
        (BExpr.propagate
          (BExpr.index
            (BExpr.call
              (BExpr.base (FrontExpr.var "f"))
              [FrontExpr.var "x"])
            (FrontExpr.intLit 0)))
        (BExpr.member (BExpr.base (FrontExpr.var "g"))
          "field"), []) := by decide

-- Definite error: missing right operand after a chain.
example :
    parseBExprF 20 0
      [FrontTok.ident "a", FrontTok.op ".",
        FrontTok.ident "b", FrontTok.op "+"] =
      none := by decide

end ParserPostfixBinary

/- ── Parser prefix address-of/dereference ─────────────────

   The `ParserPostfixBinary` loop above models prefix
   `-`/`!`/`~` but not the other two surface prefix
   operators: `parse_prefix` in parser.cpp also takes
   `&` (address-of, for FFI out-parameters) and `*`
   (dereference of a raw pointer), each recursing at
   `Prec::Unary` (14) exactly like the modelled three,
   so a postfix layer at 15 is gathered inside the
   operand (`&a.b` is `&(a.b)`, `*p.field?` is
   `*((p.field)?)`) while a binary operator after the
   operand combines outside it (`&a + b` is `(&a) + b`,
   `*p = q` assigns through the dereference).  The
   same two glyphs are also binary operators (`&`
   bit-and at precedence 10, `*` multiply at 13 in
   `frontPrec`); position decides, as on the surface:
   at the head of an expression or of a binary right
   side they are prefix, after a completed left side
   they are infix (`a & *b` is `a & (*b)`).  This
   section mechanizes the loop with the full five-
   operator prefix set over the same `ParserPostfixBinary.BExpr` trees,
   reusing the fragment primaries, call arguments and
   index expressions of the sections above.

   Proved for every token list, fuel and minimum
   precedence: a successful expression parse strictly
   advances and the loop never goes backwards, both
   leaving suffix remainders (`parseRExprF_progress`,
   `parseRContinueF_progress`); every produced tree is
   well-formed in that binary nodes carry a real infix
   operator, never a postfix one, and unary nodes
   carry one of `-`/`!`/`~`/`&`/`*` (`parseRExprF_wf`,
   `parseRContinueF_wf`); and with fuel exceeding the
   token count the remainder head is not consumable at
   the current minimum precedence, except for the
   dot-without-field stop inherited from the chain
   model (`parseRExprF_maximal`,
   `parseRContinueF_maximal`), so at minimum precedence
   at most 14 a successful parse never stops in front
   of `?`, `.name` or `.0`
   (`parseRExprF_not_startsSimplePostfix`).  Shape
   theorems pin the interaction for all names:
   `&a.b`, `*p.field?`, `&a + b`, `a + &b.c`, `-&a.b`,
   `&*p`, `a & *b`, and `*p = q`.

   Honest scope: call arguments and index expressions
   are still fragment expressions, so a postfix chain
   (or a prefix `&`/`*`) nested inside an argument is
   not modelled; lambdas, generics and the declaration
   grammar stay outside; a dot with no field name or
   tuple position stops the loop here, where the
   surface `parse_member` consumes the dot with an
   empty value; and this is the modelled fragment
   only, not the whole language or a proof about the
   C++ parser beyond the corpus differential.
   Sources: Pratt, "Top down operator precedence",
   POPL 1973 (the precedence-climbing frame); ISO/IEC
   9899:2011 (C11) §6.5.2–6.5.3 (postfix operators
   bind tighter than the unary `&`/`*`, which are
   right-associative at one level — the grouping this
   loop mirrors); `parse_prefix`, `parse_expr`,
   `parse_infix`, `token_prec` and `is_right_assoc` in
   parser.cpp for the dispatch and table.  The model
   and proofs are this project's own. -/

namespace ParserPrefixRef

open ParserPostfix
open ParserPostfixBinary

/-- Well-formed tree with the full prefix set: binary
    nodes carry a real infix operator (non-zero
    precedence, never a postfix operator) and unary
    nodes carry one of the five surface prefix
    operators `-`/`!`/`~`/`&`/`*`. -/
inductive RExprWF : ParserPostfixBinary.BExpr → Prop where
  | base (e : FrontExpr) : RExprWF (ParserPostfixBinary.BExpr.base e)
  | call {f : ParserPostfixBinary.BExpr} (args : List FrontExpr) :
      RExprWF f → RExprWF (ParserPostfixBinary.BExpr.call f args)
  | index {a : ParserPostfixBinary.BExpr} (i : FrontExpr) :
      RExprWF a → RExprWF (ParserPostfixBinary.BExpr.index a i)
  | member {a : ParserPostfixBinary.BExpr} (name : String) :
      RExprWF a → RExprWF (ParserPostfixBinary.BExpr.member a name)
  | propagate {a : ParserPostfixBinary.BExpr} :
      RExprWF a → RExprWF (ParserPostfixBinary.BExpr.propagate a)
  | unary {e : ParserPostfixBinary.BExpr} {op : String} :
      (op = "-" ∨ op = "!" ∨ op = "~" ∨
       op = "&" ∨ op = "*") → RExprWF e →
      RExprWF (ParserPostfixBinary.BExpr.unary op e)
  | binary {l r : ParserPostfixBinary.BExpr} {op : String} :
      frontPrec op ≠ 0 → isPostfixOp op = false →
      RExprWF l → RExprWF r →
      RExprWF (ParserPostfixBinary.BExpr.binary op l r)

/- The precedence-climbing loop with the full surface
   prefix set, mirroring
   `parse_expr`/`parse_prefix`/`parse_infix`: prefix
   unary `-`/`!`/`~`/`&`/`*` at precedence 14 (the
   surface recurses at `Prec::Unary` for all five),
   fragment primaries, then
   the loop dispatching postfix operators at
   precedence 15 and binary operators at their table
   precedence.  Fuel-bounded; failure is `none`, a
   definite error (unclosed call/index, bad
   argument, missing operand). -/
mutual
def parseRExprF : Nat → Nat → List FrontTok →
    Option (ParserPostfixBinary.BExpr × List FrontTok)
  | 0, _, _ => none
  | fuel + 1, minPrec, toks =>
      match toks with
      | FrontTok.op "-" :: rest =>
          match parseRExprF fuel 14 rest with
          | some (e, rest') =>
              parseRContinueF fuel minPrec
                (ParserPostfixBinary.BExpr.unary "-" e) rest'
          | none => none
      | FrontTok.op "!" :: rest =>
          match parseRExprF fuel 14 rest with
          | some (e, rest') =>
              parseRContinueF fuel minPrec
                (ParserPostfixBinary.BExpr.unary "!" e) rest'
          | none => none
      | FrontTok.op "~" :: rest =>
          match parseRExprF fuel 14 rest with
          | some (e, rest') =>
              parseRContinueF fuel minPrec
                (ParserPostfixBinary.BExpr.unary "~" e) rest'
          | none => none
      | FrontTok.op "&" :: rest =>
          match parseRExprF fuel 14 rest with
          | some (e, rest') =>
              parseRContinueF fuel minPrec
                (ParserPostfixBinary.BExpr.unary "&" e) rest'
          | none => none
      | FrontTok.op "*" :: rest =>
          match parseRExprF fuel 14 rest with
          | some (e, rest') =>
              parseRContinueF fuel minPrec
                (ParserPostfixBinary.BExpr.unary "*" e) rest'
          | none => none
      | _ =>
          match parsePrimaryF (fuel + 1) toks with
          | some (e, rest) =>
              parseRContinueF fuel minPrec
                (ParserPostfixBinary.BExpr.base e) rest
          | none => none

def parseRContinueF : Nat → Nat → ParserPostfixBinary.BExpr →
    List FrontTok → Option (ParserPostfixBinary.BExpr × List FrontTok)
  | 0, _, left, toks => some (left, toks)
  | fuel + 1, minPrec, left, toks =>
      match toks with
      | FrontTok.op o :: rest =>
          if frontPrec o = 0 then some (left, toks)
          else if frontRightAssoc o then
            if frontPrec o < minPrec then
              some (left, toks)
            else
              match parseRExprF fuel
                  (frontPrec o - 1) rest with
              | some (rhs, rest') =>
                  parseRContinueF fuel minPrec
                    (ParserPostfixBinary.BExpr.binary o left rhs) rest'
              | none => none
          else if frontPrec o ≤ minPrec then
            some (left, toks)
          else if o = "(" then
            match parseArgsF fuel rest with
            | some (args, rest') =>
                parseRContinueF fuel minPrec
                  (ParserPostfixBinary.BExpr.call left args) rest'
            | none => none
          else if o = "[" then
            match parseExprF fuel 0 rest with
            | some (i, FrontTok.op "]" :: rest') =>
                parseRContinueF fuel minPrec
                  (ParserPostfixBinary.BExpr.index left i) rest'
            | _ => none
          else if o = "." then
            match rest with
            | FrontTok.ident s :: rest' =>
                parseRContinueF fuel minPrec
                  (ParserPostfixBinary.BExpr.member left s) rest'
            | FrontTok.intLit s "" :: rest' =>
                parseRContinueF fuel minPrec
                  (ParserPostfixBinary.BExpr.member left s) rest'
            | _ => some (left, toks)
          else if o = "?" then
            parseRContinueF fuel minPrec
              (ParserPostfixBinary.BExpr.propagate left) rest
          else
            match parseRExprF fuel (frontPrec o) rest with
            | some (rhs, rest') =>
                parseRContinueF fuel minPrec
                  (ParserPostfixBinary.BExpr.binary o left rhs) rest'
            | none => none
      | _ => some (left, toks)
end

/-- Equation: prefix unary. -/
theorem parseRExprF_unary {fuel minPrec : Nat}
    {u : String} {rest : List FrontTok}
    (hu : u = "-" ∨ u = "!" ∨ u = "~" ∨
        u = "&" ∨ u = "*") :
    parseRExprF (fuel + 1) minPrec
        (FrontTok.op u :: rest) =
      match parseRExprF fuel 14 rest with
      | some (e, rest') =>
          parseRContinueF fuel minPrec
            (ParserPostfixBinary.BExpr.unary u e) rest'
      | none => none := by
  rcases hu with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Equation: a non-unary head goes through the
    fragment primary, then the loop. -/
theorem parseRExprF_primary {fuel minPrec : Nat}
    {toks : List FrontTok}
    (h : ∀ (u : String) (rest : List FrontTok),
      u = "-" ∨ u = "!" ∨ u = "~" ∨ u = "&" ∨
        u = "*" →
      toks ≠ FrontTok.op u :: rest) :
    parseRExprF (fuel + 1) minPrec toks =
      match parsePrimaryF (fuel + 1) toks with
      | some (e, rest) =>
          parseRContinueF fuel minPrec (ParserPostfixBinary.BExpr.base e) rest
      | none => none := by
  cases toks with
  | nil => rfl
  | cons t toks =>
      cases t with
      | op o =>
          by_cases ho : o = "-" ∨ o = "!" ∨ o = "~" ∨
              o = "&" ∨ o = "*"
          · exact absurd rfl (h o toks ho)
          · have h1 : o ≠ "-" :=
              fun hh => ho (Or.inl hh)
            have h2 : o ≠ "!" :=
              fun hh => ho (Or.inr (Or.inl hh))
            have h3 : o ≠ "~" :=
              fun hh => ho (Or.inr (Or.inr (Or.inl hh)))
            have h4 : o ≠ "&" :=
              fun hh => ho (Or.inr (Or.inr (Or.inr (Or.inl hh))))
            have h5 : o ≠ "*" :=
              fun hh => ho (Or.inr (Or.inr (Or.inr (Or.inr hh))))
            simp [parseRExprF, h1, h2, h3, h4, h5]
      | _ => rfl

/-- Equation: the loop at an operator head. -/
theorem parseRContinueF_op (fuel minPrec : Nat)
    (left : ParserPostfixBinary.BExpr) (o : String) (rest : List FrontTok) :
    parseRContinueF (fuel + 1) minPrec left
        (FrontTok.op o :: rest) =
      if frontPrec o = 0 then
        some (left, FrontTok.op o :: rest)
      else if frontRightAssoc o then
        if frontPrec o < minPrec then
          some (left, FrontTok.op o :: rest)
        else
          match parseRExprF fuel (frontPrec o - 1) rest with
          | some (rhs, rest') =>
              parseRContinueF fuel minPrec
                (ParserPostfixBinary.BExpr.binary o left rhs) rest'
          | none => none
      else if frontPrec o ≤ minPrec then
        some (left, FrontTok.op o :: rest)
      else if o = "(" then
        match parseArgsF fuel rest with
        | some (args, rest') =>
            parseRContinueF fuel minPrec
              (ParserPostfixBinary.BExpr.call left args) rest'
        | none => none
      else if o = "[" then
        match parseExprF fuel 0 rest with
        | some (i, FrontTok.op "]" :: rest') =>
            parseRContinueF fuel minPrec
              (ParserPostfixBinary.BExpr.index left i) rest'
        | _ => none
      else if o = "." then
        match rest with
        | FrontTok.ident s :: rest' =>
            parseRContinueF fuel minPrec
              (ParserPostfixBinary.BExpr.member left s) rest'
        | FrontTok.intLit s "" :: rest' =>
            parseRContinueF fuel minPrec
              (ParserPostfixBinary.BExpr.member left s) rest'
        | _ => some (left, FrontTok.op o :: rest)
      else if o = "?" then
        parseRContinueF fuel minPrec
          (ParserPostfixBinary.BExpr.propagate left) rest
      else
        match parseRExprF fuel (frontPrec o) rest with
        | some (rhs, rest') =>
            parseRContinueF fuel minPrec
              (ParserPostfixBinary.BExpr.binary o left rhs) rest'
        | none => none := rfl

/-- A stopping loop step: the specification bundle for
    returning the input expression untouched, given the
    head is not consumable (or is a dot stop). -/
theorem rContinue_stop_spec {fuel minPrec : Nat}
    {left e : ParserPostfixBinary.BExpr} {toks rest : List FrontTok}
    (hwf : RExprWF left)
    (h : some (left, toks) = some (e, rest))
    (hmax : toks.length < fuel →
      frontConsumable minPrec toks → DotStop toks) :
    rest.length ≤ toks.length ∧ TokSuffix rest toks ∧
      RExprWF e ∧
      (toks.length < fuel →
        frontConsumable minPrec rest → DotStop rest) := by
  injection h with h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  exact ⟨Nat.le_refl _, ⟨[], rfl⟩, hwf, hmax⟩

/-- Combining an advancing first stage with the loop:
    the expression specification at `fuel + 1` from the
    loop specification at `fuel`. -/
theorem rExpr_of_continue {fuel minPrec : Nat}
    {toks rest₁ rest : List FrontTok} {e : ParserPostfixBinary.BExpr}
    (hlen₁ : rest₁.length < toks.length)
    (hsuf₁ : TokSuffix rest₁ toks)
    (hcont : rest.length ≤ rest₁.length ∧
      TokSuffix rest rest₁ ∧ RExprWF e ∧
      (rest₁.length < fuel →
        frontConsumable minPrec rest → DotStop rest)) :
    rest.length < toks.length ∧ TokSuffix rest toks ∧
      RExprWF e ∧
      (toks.length < fuel + 1 →
        frontConsumable minPrec rest → DotStop rest) := by
  obtain ⟨hlen₂, hsuf₂, hwf, hmax⟩ := hcont
  exact ⟨by omega, hsuf₂.trans hsuf₁, hwf,
    fun hfuel hcons => hmax (by omega) hcons⟩

/-- Combining a consuming loop step with the remaining
    loop: the loop specification at `fuel + 1` from the
    loop specification at `fuel`. -/
theorem rContinue_of_step {fuel minPrec : Nat}
    {toks rest₁ rest : List FrontTok} {e : ParserPostfixBinary.BExpr}
    (hlen₁ : rest₁.length < toks.length)
    (hsuf₁ : TokSuffix rest₁ toks)
    (hcont : rest.length ≤ rest₁.length ∧
      TokSuffix rest rest₁ ∧ RExprWF e ∧
      (rest₁.length < fuel →
        frontConsumable minPrec rest → DotStop rest)) :
    rest.length ≤ toks.length ∧ TokSuffix rest toks ∧
      RExprWF e ∧
      (toks.length < fuel + 1 →
        frontConsumable minPrec rest → DotStop rest) := by
  obtain ⟨hlen₂, hsuf₂, hwf, hmax⟩ := hcont
  exact ⟨by omega, hsuf₂.trans hsuf₁, hwf,
    fun hfuel hcons => hmax (by omega) hcons⟩

/-- Progress, well-formedness and maximality for both
    halves of the unified loop at once, by fuel
    induction. -/
theorem parseR_aux : ∀ fuel : Nat,
    (∀ (minPrec : Nat) (toks : List FrontTok)
        (e : ParserPostfixBinary.BExpr) (rest : List FrontTok),
      parseRExprF fuel minPrec toks = some (e, rest) →
      rest.length < toks.length ∧ TokSuffix rest toks ∧
        RExprWF e ∧
        (toks.length < fuel →
          frontConsumable minPrec rest → DotStop rest)) ∧
    (∀ (minPrec : Nat) (left : ParserPostfixBinary.BExpr)
        (toks : List FrontTok) (e : ParserPostfixBinary.BExpr)
        (rest : List FrontTok),
      RExprWF left →
      parseRContinueF fuel minPrec left toks =
        some (e, rest) →
      rest.length ≤ toks.length ∧ TokSuffix rest toks ∧
        RExprWF e ∧
        (toks.length < fuel →
          frontConsumable minPrec rest → DotStop rest)) := by
  intro fuel
  induction fuel with
  | zero =>
      constructor
      · intro minPrec toks e rest h
        cases h
      · intro minPrec left toks e rest hwf h
        exact rContinue_stop_spec hwf h
          (fun hfuel =>
            absurd hfuel (Nat.not_lt_zero _))
  | succ fuel ih =>
      obtain ⟨ihExpr, ihCont⟩ := ih
      constructor
      · intro minPrec toks e rest h
        by_cases hhead : ∃ (u : String)
            (rest₀ : List FrontTok),
            (u = "-" ∨ u = "!" ∨ u = "~" ∨ u = "&" ∨
              u = "*") ∧
            toks = FrontTok.op u :: rest₀
        · obtain ⟨u, rest₀, hu, rfl⟩ := hhead
          rw [parseRExprF_unary hu] at h
          cases hInner : parseRExprF fuel 14 rest₀ with
          | none => simp [hInner] at h
          | some p =>
              obtain ⟨e₁, rest₁⟩ := p
              simp only [hInner] at h
              obtain ⟨hlen₁, hsuf₁, hwf₁, -⟩ :=
                ihExpr 14 rest₀ e₁ rest₁ hInner
              have hwf' : RExprWF (ParserPostfixBinary.BExpr.unary u e₁) :=
                RExprWF.unary hu hwf₁
              exact rExpr_of_continue
                (by simp at hlen₁ ⊢; omega) hsuf₁.cons
                (ihCont minPrec _ rest₁ e rest hwf' h)
        · rw [parseRExprF_primary
            (fun u rest₀ hu hcon =>
              hhead ⟨u, rest₀, hu, hcon⟩)] at h
          cases hPrim : parsePrimaryF (fuel + 1) toks with
          | none => simp [hPrim] at h
          | some p =>
              obtain ⟨e₀, rest₁⟩ := p
              simp only [hPrim] at h
              obtain ⟨hlen₁, hsuf₁⟩ :=
                parsePrimaryF_progress hPrim
              exact rExpr_of_continue hlen₁ hsuf₁
                (ihCont minPrec _ rest₁ e rest
                  (RExprWF.base e₀) h)
      · intro minPrec left toks e rest hwf h
        cases toks with
        | nil =>
            exact rContinue_stop_spec hwf h
              (fun _ hcons => by cases hcons)
        | cons t toks =>
            cases t with
            | op o =>
                rw [parseRContinueF_op] at h
                by_cases hprec : frontPrec o = 0
                · rw [if_pos hprec] at h
                  exact rContinue_stop_spec hwf h
                    (fun _ hcons => by
                      obtain ⟨hprec', -⟩ := hcons
                      exact absurd hprec hprec')
                · rw [if_neg hprec] at h
                  by_cases hra : frontRightAssoc o = true
                  · rw [if_pos hra] at h
                    by_cases hlt : frontPrec o < minPrec
                    · rw [if_pos hlt] at h
                      exact rContinue_stop_spec hwf h
                        (fun _ hcons => by
                          obtain ⟨-, hcase⟩ := hcons
                          rcases hcase with
                            ⟨-, hle⟩ | ⟨hra', -⟩
                          · omega
                          · rw [hra] at hra'
                            cases hra')
                    · rw [if_neg hlt] at h
                      cases hRhs : parseRExprF fuel
                          (frontPrec o - 1) toks with
                      | none => simp [hRhs] at h
                      | some p =>
                          obtain ⟨rhs, rest₁⟩ := p
                          simp only [hRhs] at h
                          obtain ⟨hlen₁, hsuf₁, hwf₁, -⟩ :=
                            ihExpr _ toks rhs rest₁ hRhs
                          have hwf' : RExprWF
                              (ParserPostfixBinary.BExpr.binary o left rhs) :=
                            RExprWF.binary hprec
                              (isPostfixOp_eq_false_of_rightAssoc
                                hra) hwf hwf₁
                          exact rContinue_of_step
                            (by simp at hlen₁ ⊢; omega)
                            hsuf₁.cons
                            (ihCont minPrec _ rest₁ e rest
                              hwf' h)
                  · rw [if_neg hra] at h
                    by_cases hle : frontPrec o ≤ minPrec
                    · rw [if_pos hle] at h
                      exact rContinue_stop_spec hwf h
                        (fun _ hcons => by
                          obtain ⟨-, hcase⟩ := hcons
                          rcases hcase with
                            ⟨hra', -⟩ | ⟨-, hlt⟩
                          · exact absurd hra' hra
                          · omega)
                    · rw [if_neg hle] at h
                      by_cases ho1 : o = "("
                      · subst ho1
                        rw [if_pos rfl] at h
                        cases hArgs :
                            parseArgsF fuel toks with
                        | none => simp [hArgs] at h
                        | some q =>
                            obtain ⟨args, rest₁⟩ := q
                            simp only [hArgs] at h
                            obtain ⟨hlen₁, hsuf₁⟩ :=
                              parseArgsF_progress fuel
                                toks args rest₁ hArgs
                            exact rContinue_of_step
                              (by simp at hlen₁ ⊢; omega)
                              hsuf₁.cons
                              (ihCont minPrec _ rest₁ e
                                rest
                                (RExprWF.call args hwf) h)
                      · rw [if_neg ho1] at h
                        by_cases ho2 : o = "["
                        · subst ho2
                          rw [if_pos rfl] at h
                          cases hExpr :
                              parseExprF fuel 0 toks with
                          | none => simp [hExpr] at h
                          | some p =>
                              obtain ⟨i, rest₁⟩ := p
                              obtain ⟨hlen₁, hsuf₁⟩ :=
                                parseExprF_progress hExpr
                              cases rest₁ with
                              | nil => simp [hExpr] at h
                              | cons t₁ rest₁ =>
                                  by_cases ht₁ :
                                      t₁ = FrontTok.op "]"
                                  · subst ht₁
                                    simp only [hExpr] at h
                                    exact rContinue_of_step
                                      (by
                                        simp at hlen₁ ⊢
                                        omega)
                                      hsuf₁.tail.cons
                                      (ihCont minPrec _
                                        rest₁ e rest
                                        (RExprWF.index i
                                          hwf) h)
                                  · have hnone :
                                        (match some
                                            (i, t₁ :: rest₁)
                                          with
                                        | some (i,
                                            FrontTok.op "]" ::
                                              rest') =>
                                            parseRContinueF
                                              fuel minPrec
                                              (ParserPostfixBinary.BExpr.index
                                                left i)
                                              rest'
                                        | _ => none) =
                                          none := by
                                      cases t₁ <;>
                                        simp [ht₁]
                                    simp only [hExpr] at h
                                    rw [hnone] at h
                                    cases h
                        · rw [if_neg ho2] at h
                          by_cases ho3 : o = "."
                          · subst ho3
                            rw [if_pos rfl] at h
                            cases toks with
                            | nil =>
                                exact rContinue_stop_spec
                                  hwf h (fun _ _ => by
                                    simp [DotStop])
                            | cons t₁ toks₁ =>
                                cases t₁ with
                                | ident s =>
                                    change parseRContinueF
                                        fuel minPrec
                                        (ParserPostfixBinary.BExpr.member left s)
                                        toks₁ =
                                      some (e, rest) at h
                                    exact rContinue_of_step
                                      (by simp; omega)
                                      ⟨[FrontTok.op ".",
                                        FrontTok.ident s],
                                        rfl⟩
                                      (ihCont minPrec _
                                        toks₁ e rest
                                        (RExprWF.member s
                                          hwf) h)
                                | intLit s sfx =>
                                    by_cases hsfx :
                                        sfx = ""
                                    · subst hsfx
                                      change
                                        parseRContinueF
                                          fuel minPrec
                                          (ParserPostfixBinary.BExpr.member
                                            left s)
                                          toks₁ =
                                        some (e, rest) at h
                                      exact rContinue_of_step
                                        (by simp; omega)
                                        ⟨[FrontTok.op ".",
                                          FrontTok.intLit
                                            s ""],
                                          rfl⟩
                                        (ihCont minPrec _
                                          toks₁ e rest
                                          (RExprWF.member s
                                            hwf) h)
                                    · simp [hsfx] at h
                                      obtain ⟨rfl, rfl⟩ := h
                                      exact ⟨Nat.le_refl _,
                                        ⟨[], rfl⟩, hwf,
                                        fun _ _ => by
                                          simp [DotStop,
                                            hsfx]⟩
                                | _ =>
                                    exact
                                      rContinue_stop_spec
                                        hwf h (fun _ _ => by
                                          simp [DotStop])
                          · rw [if_neg ho3] at h
                            by_cases ho4 : o = "?"
                            · subst ho4
                              rw [if_pos rfl] at h
                              exact rContinue_of_step
                                (by simp)
                                ⟨[FrontTok.op "?"], rfl⟩
                                (ihCont minPrec _ toks e
                                  rest
                                  (RExprWF.propagate hwf)
                                  h)
                            · rw [if_neg ho4] at h
                              cases hRhs : parseRExprF
                                  fuel (frontPrec o)
                                  toks with
                              | none => simp [hRhs] at h
                              | some p =>
                                  obtain ⟨rhs, rest₁⟩ := p
                                  simp only [hRhs] at h
                                  obtain ⟨hlen₁, hsuf₁,
                                    hwf₁, -⟩ :=
                                    ihExpr _ toks rhs
                                      rest₁ hRhs
                                  have hwf' : RExprWF
                                      (ParserPostfixBinary.BExpr.binary o
                                        left rhs) :=
                                    RExprWF.binary hprec
                                      (isPostfixOp_eq_false
                                        ho1 ho2 ho3 ho4)
                                      hwf hwf₁
                                  exact rContinue_of_step
                                    (by
                                      simp at hlen₁ ⊢
                                      omega)
                                    hsuf₁.cons
                                    (ihCont minPrec _
                                      rest₁ e rest hwf' h)
            | _ =>
                exact rContinue_stop_spec hwf h
                  (fun _ hcons => by cases hcons)

/-- A successful full-prefix expression parse strictly
    advances and leaves a suffix remainder. -/
theorem parseRExprF_progress {fuel minPrec : Nat}
    {toks : List FrontTok} {e : ParserPostfixBinary.BExpr}
    {rest : List FrontTok}
    (h : parseRExprF fuel minPrec toks = some (e, rest)) :
    rest.length < toks.length ∧ TokSuffix rest toks :=
  let hspec := (parseR_aux fuel).1 minPrec toks e rest h
  ⟨hspec.1, hspec.2.1⟩

/-- The full-prefix loop never goes backwards. -/
theorem parseRContinueF_progress {fuel minPrec : Nat}
    {left e : ParserPostfixBinary.BExpr} {toks rest : List FrontTok}
    (hwf : RExprWF left)
    (h : parseRContinueF fuel minPrec left toks =
      some (e, rest)) :
    rest.length ≤ toks.length ∧ TokSuffix rest toks :=
  let hspec :=
    (parseR_aux fuel).2 minPrec left toks e rest hwf h
  ⟨hspec.1, hspec.2.1⟩

/-- Every tree the full-prefix expression parser
    produces is well-formed: binary nodes never carry
    a postfix operator and unary nodes carry one of
    the five surface prefix operators. -/
theorem parseRExprF_wf {fuel minPrec : Nat}
    {toks : List FrontTok} {e : ParserPostfixBinary.BExpr}
    {rest : List FrontTok}
    (h : parseRExprF fuel minPrec toks = some (e, rest)) :
    RExprWF e :=
  ((parseR_aux fuel).1 minPrec toks e rest h).2.2.1

/-- The loop preserves well-formedness. -/
theorem parseRContinueF_wf {fuel minPrec : Nat}
    {left e : ParserPostfixBinary.BExpr} {toks rest : List FrontTok}
    (hwf : RExprWF left)
    (h : parseRContinueF fuel minPrec left toks =
      some (e, rest)) :
    RExprWF e :=
  ((parseR_aux fuel).2 minPrec left toks e rest hwf
    h).2.2.1

/-- Maximality: with fuel exceeding the token count, a
    successful full-prefix parse stops only where the head
    operator is not consumable at the minimum
    precedence, or at a dot with no field. -/
theorem parseRExprF_maximal {fuel minPrec : Nat}
    {toks : List FrontTok} {e : ParserPostfixBinary.BExpr}
    {rest : List FrontTok}
    (hfuel : toks.length < fuel)
    (h : parseRExprF fuel minPrec toks = some (e, rest)) :
    frontConsumable minPrec rest → DotStop rest :=
  ((parseR_aux fuel).1 minPrec toks e rest h).2.2.2
    hfuel

/-- Maximality for the loop itself. -/
theorem parseRContinueF_maximal {fuel minPrec : Nat}
    {left e : ParserPostfixBinary.BExpr} {toks rest : List FrontTok}
    (hwf : RExprWF left)
    (hfuel : toks.length < fuel)
    (h : parseRContinueF fuel minPrec left toks =
      some (e, rest)) :
    frontConsumable minPrec rest → DotStop rest :=
  ((parseR_aux fuel).2 minPrec left toks e rest hwf
    h).2.2.2 hfuel

/-- A dot stop is never an always-succeeding postfix
    head. -/
theorem dotStop_not_startsSimplePostfix
    {toks : List FrontTok} (h : DotStop toks) :
    ¬ StartsSimplePostfix toks := by
  cases toks with
  | nil => simp [StartsSimplePostfix]
  | cons t toks =>
      cases t with
      | op o =>
          by_cases ho : o = "?"
          · subst ho
            simp [DotStop] at h
          · by_cases hd : o = "."
            · subst hd
              cases toks with
              | nil => simp [StartsSimplePostfix]
              | cons t₁ toks₁ =>
                  cases t₁ with
                  | ident s => simp [DotStop] at h
                  | intLit s sfx =>
                      by_cases hsfx : sfx = ""
                      · subst hsfx
                        simp [DotStop] at h
                      · simp [StartsSimplePostfix, hsfx]
                  | _ => simp [StartsSimplePostfix]
            · simp [StartsSimplePostfix, ho, hd]
      | _ => simp [StartsSimplePostfix]

/-- An always-succeeding postfix head is consumable at
    any minimum precedence up to the unary level. -/
theorem frontConsumable_of_startsSimplePostfix
    {minPrec : Nat} {toks : List FrontTok}
    (hmin : minPrec ≤ 14)
    (h : StartsSimplePostfix toks) :
    frontConsumable minPrec toks := by
  cases toks with
  | nil => cases h
  | cons t toks =>
      cases t with
      | op o =>
          by_cases ho : o = "?" ∨ o = "."
          · rcases ho with rfl | rfl
            · exact ⟨by decide, Or.inr ⟨by decide, by
                have h15 : frontPrec "?" = 15 := by
                  decide
                omega⟩⟩
            · exact ⟨by decide, Or.inr ⟨by decide, by
                have h15 : frontPrec "." = 15 := by
                  decide
                omega⟩⟩
          · exfalso
            have h1 : o ≠ "?" :=
              fun hh => ho (Or.inl hh)
            have h2 : o ≠ "." :=
              fun hh => ho (Or.inr hh)
            simp [StartsSimplePostfix, h1, h2] at h
      | _ => cases h

/-- At minimum precedence at most 14, a successful
    full-prefix parse with fuel exceeding the token count
    never stops in front of `?`, `.name` or `.0`: the
    chain is maximal inside the binary loop too. -/
theorem parseRExprF_not_startsSimplePostfix
    {fuel minPrec : Nat} {toks : List FrontTok}
    {e : ParserPostfixBinary.BExpr} {rest : List FrontTok}
    (hmin : minPrec ≤ 14)
    (hfuel : toks.length < fuel)
    (h : parseRExprF fuel minPrec toks = some (e, rest)) :
    ¬ StartsSimplePostfix rest :=
  fun hstart =>
    dotStop_not_startsSimplePostfix
      (parseRExprF_maximal hfuel h
        (frontConsumable_of_startsSimplePostfix hmin
          hstart)) hstart

/-- Shape: address-of at precedence 14 gathers the
    postfix layer at 15 into its operand: `&a.b` is
    `&(a.b)`, for all names. -/
theorem parseRExprF_addr_member (a b : String) :
    parseRExprF 20 0
        [FrontTok.op "&", FrontTok.ident a,
          FrontTok.op ".", FrontTok.ident b] =
      some (ParserPostfixBinary.BExpr.unary "&"
        (ParserPostfixBinary.BExpr.member (ParserPostfixBinary.BExpr.base (FrontExpr.var a))
          b), []) := by
  simp [parseRExprF, parseRContinueF, parsePrimaryF,
    frontPrec, frontRightAssoc, frontAssignOps]

/-- Shape: dereference gathers member and propagate:
    `*p.field?` is `*((p.field)?)`, for all names. -/
theorem parseRExprF_deref_member_propagate
    (p field : String) :
    parseRExprF 20 0
        [FrontTok.op "*", FrontTok.ident p,
          FrontTok.op ".", FrontTok.ident field,
          FrontTok.op "?"] =
      some (ParserPostfixBinary.BExpr.unary "*"
        (ParserPostfixBinary.BExpr.propagate
          (ParserPostfixBinary.BExpr.member (ParserPostfixBinary.BExpr.base (FrontExpr.var p))
            field)), []) := by
  simp [parseRExprF, parseRContinueF, parsePrimaryF,
    frontPrec, frontRightAssoc, frontAssignOps]

/-- Shape: a binary operator after the operand
    combines outside the address-of: `&a + b` is
    `(&a) + b`, for all names. -/
theorem parseRExprF_addr_add (a b : String) :
    parseRExprF 20 0
        [FrontTok.op "&", FrontTok.ident a,
          FrontTok.op "+", FrontTok.ident b] =
      some (ParserPostfixBinary.BExpr.binary "+"
        (ParserPostfixBinary.BExpr.unary "&" (ParserPostfixBinary.BExpr.base (FrontExpr.var a)))
        (ParserPostfixBinary.BExpr.base (FrontExpr.var b)), []) := by
  simp [parseRExprF, parseRContinueF, parsePrimaryF,
    frontPrec, frontRightAssoc, frontAssignOps]

/-- Shape: address-of on the right of `+` gathers its
    chain inside the right side: `a + &b.c`, for all
    names. -/
theorem parseRExprF_add_addr_member (a b c : String) :
    parseRExprF 24 0
        [FrontTok.ident a, FrontTok.op "+",
          FrontTok.op "&", FrontTok.ident b,
          FrontTok.op ".", FrontTok.ident c] =
      some (ParserPostfixBinary.BExpr.binary "+"
        (ParserPostfixBinary.BExpr.base (FrontExpr.var a))
        (ParserPostfixBinary.BExpr.unary "&"
          (ParserPostfixBinary.BExpr.member (ParserPostfixBinary.BExpr.base (FrontExpr.var b))
            c)), []) := by
  simp [parseRExprF, parseRContinueF, parsePrimaryF,
    frontPrec, frontRightAssoc, frontAssignOps]

/-- Shape: prefix operators stack right-associatively
    at the unary level: `-&a.b` is `-(&(a.b))`, for
    all names. -/
theorem parseRExprF_neg_addr_member (a b : String) :
    parseRExprF 20 0
        [FrontTok.op "-", FrontTok.op "&",
          FrontTok.ident a, FrontTok.op ".",
          FrontTok.ident b] =
      some (ParserPostfixBinary.BExpr.unary "-"
        (ParserPostfixBinary.BExpr.unary "&"
          (ParserPostfixBinary.BExpr.member (ParserPostfixBinary.BExpr.base (FrontExpr.var a))
            b)), []) := by
  simp [parseRExprF, parseRContinueF, parsePrimaryF,
    frontPrec, frontRightAssoc, frontAssignOps]

/-- Shape: `&*p` is `&(*p)`, for all names. -/
theorem parseRExprF_addr_deref (p : String) :
    parseRExprF 20 0
        [FrontTok.op "&", FrontTok.op "*",
          FrontTok.ident p] =
      some (ParserPostfixBinary.BExpr.unary "&"
        (ParserPostfixBinary.BExpr.unary "*"
          (ParserPostfixBinary.BExpr.base (FrontExpr.var p))), []) := by
  simp [parseRExprF, parseRContinueF, parsePrimaryF,
    frontPrec, frontRightAssoc, frontAssignOps]

/-- Shape: position decides the glyph: in `a & *b`
    the first `&` is binary bit-and and the `*` is
    prefix dereference, for all names. -/
theorem parseRExprF_bitand_deref (a b : String) :
    parseRExprF 20 0
        [FrontTok.ident a, FrontTok.op "&",
          FrontTok.op "*", FrontTok.ident b] =
      some (ParserPostfixBinary.BExpr.binary "&"
        (ParserPostfixBinary.BExpr.base (FrontExpr.var a))
        (ParserPostfixBinary.BExpr.unary "*"
          (ParserPostfixBinary.BExpr.base (FrontExpr.var b))), []) := by
  simp [parseRExprF, parseRContinueF, parsePrimaryF,
    frontPrec, frontRightAssoc, frontAssignOps]

/-- Shape: assignment combines outside the
    dereference: `*p = q` assigns through `*p`, for
    all names. -/
theorem parseRExprF_deref_assign (p q : String) :
    parseRExprF 20 0
        [FrontTok.op "*", FrontTok.ident p,
          FrontTok.op "=", FrontTok.ident q] =
      some (ParserPostfixBinary.BExpr.binary "="
        (ParserPostfixBinary.BExpr.unary "*"
          (ParserPostfixBinary.BExpr.base (FrontExpr.var p)))
        (ParserPostfixBinary.BExpr.base (FrontExpr.var q)), []) := by
  simp [parseRExprF, parseRContinueF, parsePrimaryF,
    frontPrec, frontRightAssoc, frontAssignOps]

-- Address of a call result, then indexed.
example :
    parseRExprF 30 0
      [FrontTok.op "&", FrontTok.ident "f",
        FrontTok.op "(", FrontTok.ident "x",
        FrontTok.op ")", FrontTok.op "[",
        FrontTok.intLit "0" "", FrontTok.op "]"] =
      some (ParserPostfixBinary.BExpr.unary "&"
        (ParserPostfixBinary.BExpr.index
          (ParserPostfixBinary.BExpr.call (ParserPostfixBinary.BExpr.base (FrontExpr.var "f"))
            [FrontExpr.var "x"])
          (FrontExpr.intLit 0)), []) := by decide

-- Definite errors: missing operand after `&` / `*`.
example :
    parseRExprF 20 0 [FrontTok.op "&"] = none := by
  decide

example :
    parseRExprF 20 0
      [FrontTok.op "*", FrontTok.op "+",
        FrontTok.ident "a"] = none := by decide

end ParserPrefixRef

/- ── Parser lambda/generics ───────────────────────────────

   The `ParserPrefixRef` loop above models the full
   prefix-operator set but stops at the two remaining
   expression forms `parse_prefix`/`parse_primary`
   dispatch in parser.cpp: lambdas and explicit generic
   type arguments.  A lambda is a prefix form:
   `parse_prefix` sends a head `|` or `||` to
   `parse_lambda`, which reads a pipe-delimited
   parameter list (`|x: int, y|`, `||` or `| |` for
   none; parameter types optional, from the expected
   type when omitted), an optional `-> Type` return
   annotation, and a body parsed at `Prec::Assign`
   (precedence 1), so the body is greedy: in
   `f = |x| x + 1` the `+ 1` is inside the body, and
   in `|x| y = x` the assignment is the body.  The
   same glyphs stay binary after a completed left
   side (`a | b` bit-or at 8, `a || b` or at 3):
   position decides, as on the surface.  Explicit
   type arguments are a primary form: after an
   identifier or `Realm::path`, `parse_primary` runs
   a pure token lookahead over the `< ... >` span —
   every token a type-name token, angle depth tracked
   (`>>` counts two), and the matching `>` followed
   directly by `(` — and only then reads
   `name<Type, ...>` as a generic name the postfix
   loop calls (`zero<int>()`, `Realm::make<str, int>(x)`).
   Without that lookahead success the `<` is the
   comparison operator, so `a < b` and `a < b > c`
   stay comparisons, while `a < b > (c)` is the one
   documented ambiguity the surface reads as a call.
   Nested closers split: `f<Vec<Vec<int>>>()` lexes
   one `>>`, the inner `expect_generic_close` consumes
   half and leaves a `>` for the outer, modelled here
   by a close that leaves `op ">"` in the remainder.
   Type names mirror `parse_type_name`: named and
   `::`-qualified types with optional `<...>`
   arguments, the builtin keywords, `pulse(T) -> U`
   function types, tuple types, and `own`/`ref`/
   `mut_ref` modes (the mode keywords are not in the
   lookahead's token set, so `f<own T>()` is not read
   as a generic call on the surface either, while a
   parameter annotation `|x: own Vec<int>|` is).
   Call arguments and index expressions are now full
   expressions of this layer, so a lambda, a generic
   call or a postfix chain nested inside an argument
   is modelled (`apply(|x| x + 1, 3)`, `f(g(x).y)`),
   closing the fragment-argument gap the earlier
   parser layers left open.

   Proved for every token list, fuel and minimum
   precedence: a successful expression parse strictly
   advances and the loop never goes backwards, both
   leaving remainders that are suffixes of the input
   or split-`>>` suffixes (`TokRemainder`;
   `parseLExprF_progress`,
   `parseLContinueF_progress`); every produced tree
   is well-formed — binary nodes carry a real infix
   operator, never a postfix one, unary nodes one of
   the five prefix operators, a generic name carries
   a non-empty path and at least one type argument,
   a path at least two segments, and lambda bodies
   and call arguments are well-formed recursively
   (`parseLExprF_wf`, `parseLContinueF_wf`); and with
   fuel exceeding the token count the remainder head
   is not consumable at the current minimum
   precedence, except for a dot with no field name or
   tuple position (`parseLExprF_maximal`,
   `parseLContinueF_maximal`), so at minimum
   precedence at most 14 a successful parse never
   stops in front of `?`, `.name` or `.0`
   (`parseLExprF_not_startsSimplePostfix`).  The
   lookahead itself is specified for every depth and
   token list: success means the consumed prefix is
   all type-name tokens and the remainder starts with
   the call's `(` (`genScan_spec`).  Shape theorems
   pin the interaction: typed/untyped/empty
   parameter lists, a return annotation, greedy
   bodies, generic calls (plain, multi-argument,
   nested `>>`, qualified, function- and tuple-type
   arguments), the comparison fallback and the
   documented `a < b > (c)` ambiguity, a lambda as a
   call argument, and `|`/`||` as binary operators
   after a left side.

   Honest scope: lambda block bodies (`|x| { ... }`),
   parameter default values and a `self` parameter
   are outside (a block body is a definite `none`
   here, where the surface parses it); `spawn
   Box<int> { ... }`, generic declarations
   (`pulse f<T: Bound>(...)`) and the rest of the
   declaration grammar stay outside; raw-pointer
   type names (`*mut T`) are not modelled; a
   malformed type-argument list that passes the
   lookahead is a definite error here, where the
   surface error-recovers; a dot with no field stops
   this model, where the surface `parse_member`
   consumes the dot with an empty value; and this is
   the modelled fragment only, not the whole language
   or a proof about the C++ parser beyond the corpus
   differential.  Sources: Pratt, "Top down operator
   precedence", POPL 1973 (the precedence-climbing
   frame); The Rust Reference, "Closure expressions"
   (the pipe-delimited parameter list, optional
   parameter/return annotations and `||` empty list
   this syntax follows); Vandevoorde, "Right Angle
   Brackets", WG21 N1699, 2004 (the `>>` closer
   split); `parse_lambda`, `parse_primary`,
   `parse_type_name` and `expect_generic_close` in
   parser.cpp for the dispatch, lookahead and table.
   The model and proofs are this project's own. -/

namespace ParserLambdaGenerics

open ParserPostfix
open ParserPostfixBinary

/-- A modelled type name, mirroring `parse_type_name`:
    a named or `::`-qualified type with generic
    arguments, a `pulse(...) -> ...` function type, a
    tuple type, or an `own`/`ref`/`mut_ref` mode. -/
inductive TyName where
  | named (path : List String) (args : List TyName)
  | fn (params : List TyName) (ret : Option TyName)
  | tuple (elems : List TyName)
  | mode (m : String) (t : TyName)

/-- One lambda parameter: name and optional type
    annotation (omitted types come from the expected
    type on the surface). -/
structure LamParam where
  name : String
  ty : Option TyName

/-- Expression tree of this layer: the unified
    postfix/binary/unary tree plus paths, generic
    names and lambdas; call arguments and index
    expressions are full trees of this layer. -/
inductive LExpr where
  | base (e : FrontExpr)
  | path (names : List String)
  | genName (path : List String) (args : List TyName)
  | lambda (params : List LamParam)
      (ret : Option TyName) (body : LExpr)
  | call (f : LExpr) (args : List LExpr)
  | index (a : LExpr) (i : LExpr)
  | member (a : LExpr) (name : String)
  | propagate (a : LExpr)
  | unary (op : String) (e : LExpr)
  | binary (op : String) (l r : LExpr)

/-- Well-formed tree of this layer: binary nodes carry
    a real infix operator (non-zero precedence, never
    a postfix operator), unary nodes one of the five
    surface prefix operators, a path has at least two
    segments, a generic name a non-empty path and at
    least one type argument, and lambda bodies, call
    arguments and index expressions are well-formed
    recursively. -/
inductive LExprWF : LExpr → Prop where
  | base (e : FrontExpr) : LExprWF (LExpr.base e)
  | path {names : List String} :
      2 ≤ names.length → LExprWF (LExpr.path names)
  | genName {path : List String} {args : List TyName} :
      path ≠ [] → args ≠ [] →
      LExprWF (LExpr.genName path args)
  | lambda {params : List LamParam}
      {ret : Option TyName} {body : LExpr} :
      LExprWF body → LExprWF (LExpr.lambda params ret body)
  | call {f : LExpr} {args : List LExpr} :
      LExprWF f → (∀ a ∈ args, LExprWF a) →
      LExprWF (LExpr.call f args)
  | index {a i : LExpr} :
      LExprWF a → LExprWF i → LExprWF (LExpr.index a i)
  | member {a : LExpr} (name : String) :
      LExprWF a → LExprWF (LExpr.member a name)
  | propagate {a : LExpr} :
      LExprWF a → LExprWF (LExpr.propagate a)
  | unary {e : LExpr} {op : String} :
      (op = "-" ∨ op = "!" ∨ op = "~" ∨
       op = "&" ∨ op = "*") → LExprWF e →
      LExprWF (LExpr.unary op e)
  | binary {l r : LExpr} {op : String} :
      frontPrec op ≠ 0 → isPostfixOp op = false →
      LExprWF l → LExprWF r →
      LExprWF (LExpr.binary op l r)


/-- A remainder of this layer: a suffix of the input,
    or a suffix with a split `>>` closer — closing a
    generic on the lexed `>>` leaves a `>` token in
    the remainder where the input had `>>`, as
    `expect_generic_close` rewrites the token in
    place, so that remainder is not literally a
    suffix. -/
def TokRemainder (rest toks : List FrontTok) : Prop :=
  TokSuffix rest toks ∨
  ∃ rest', rest = FrontTok.op ">" :: rest' ∧
    TokSuffix (FrontTok.op ">>" :: rest') toks

theorem TokRemainder.suffix {rest toks : List FrontTok}
    (h : TokSuffix rest toks) : TokRemainder rest toks :=
  Or.inl h

theorem TokRemainder.split {rest toks : List FrontTok}
    (h : TokSuffix (FrontTok.op ">>" :: rest) toks) :
    TokRemainder (FrontTok.op ">" :: rest) toks :=
  Or.inr ⟨rest, rfl, h⟩

theorem TokRemainder.cons {t : FrontTok}
    {rest toks : List FrontTok}
    (h : TokRemainder rest toks) :
    TokRemainder rest (t :: toks) := by
  rcases h with hs | ⟨rest', rfl, hs⟩
  · exact TokRemainder.suffix hs.cons
  · exact TokRemainder.split hs.cons

theorem TokRemainder.tail {t : FrontTok}
    {rest toks : List FrontTok}
    (h : TokRemainder (t :: rest) toks) :
    TokRemainder rest toks := by
  rcases h with hs | ⟨rest', hrest, hs⟩
  · exact TokRemainder.suffix hs.tail
  · injection hrest with _ hrest'
    subst hrest'
    exact TokRemainder.suffix hs.tail

theorem TokRemainder.trans {a b c : List FrontTok}
    (h₁ : TokRemainder a b) (h₂ : TokRemainder b c) :
    TokRemainder a c := by
  rcases h₁ with hs₁ | ⟨rest₁, rfl, hs₁⟩
  · rcases h₂ with hs₂ | ⟨rest₂, rfl, hs₂⟩
    · exact TokRemainder.suffix (hs₁.trans hs₂)
    · obtain ⟨pre, hpre⟩ := hs₁
      cases pre with
      | nil =>
          simp only [List.nil_append] at hpre
          subst hpre
          exact TokRemainder.split hs₂
      | cons x pre =>
          injection hpre with _ hrest
          have hs : TokSuffix a rest₂ := ⟨pre, hrest⟩
          exact TokRemainder.suffix (hs.trans hs₂.tail)
  · rcases h₂ with hs₂ | ⟨rest₂, rfl, hs₂⟩
    · exact TokRemainder.split (hs₁.trans hs₂)
    · obtain ⟨pre, hpre⟩ := hs₁
      cases pre with
      | nil =>
          simp only [List.nil_append] at hpre
          injection hpre with hhead _
          simp at hhead
      | cons x pre =>
          injection hpre with _ hrest
          have hs : TokSuffix
              (FrontTok.op ">>" :: rest₁) rest₂ :=
            ⟨pre, hrest⟩
          exact TokRemainder.split (hs.trans hs₂.tail)

/-- A remainder headed by the lexed `>>` token is a
    literal suffix: the split form is headed by `>`,
    so it cannot arise here. -/
theorem TokRemainder.toSuffix_cons_gtgt
    {rest toks : List FrontTok}
    (h : TokRemainder (FrontTok.op ">>" :: rest) toks) :
    TokSuffix (FrontTok.op ">>" :: rest) toks := by
  rcases h with hs | ⟨rest', hrest, hs⟩
  · exact hs
  · injection hrest with hhead _
    simp at hhead

/-- A token that may appear inside a generic
    type-argument span: the lookahead's token set in
    `parse_primary` (identifiers, builtin type
    keywords and `pulse`, and the punctuation of type
    names).  The mode keywords are absent, as on the
    surface. -/
def TypeTok : FrontTok → Prop
  | FrontTok.ident _ => True
  | FrontTok.keyword s =>
      s = "int" ∨ s = "float" ∨ s = "bool" ∨
      s = "str" ∨ s = "auto" ∨ s = "void" ∨ s = "pulse"
  | FrontTok.op o =>
      o = "<" ∨ o = ">" ∨ o = ">>" ∨ o = "," ∨
      o = "::" ∨ o = "->" ∨ o = "(" ∨ o = ")"
  | _ => False

/-- The explicit-type-argument lookahead, mirroring
    `parse_primary`: scan the tokens after the opening
    `<` at angle depth `d` (starting at 1); only
    type-name tokens may appear, `>`/`>>` close one or
    two levels, and success is the matching close
    followed directly by the call's `(`.  Returns the
    remainder starting at that `(`; consumes nothing
    on the surface, and nothing here either — it is a
    pure predicate on the token list. -/
def genScan (d : Nat) : List FrontTok →
    Option (List FrontTok)
  | [] => none
  | t :: rest =>
      match t with
      | FrontTok.op "<" => genScan (d + 1) rest
      | FrontTok.op ">" =>
          if d = 1 then
            match rest with
            | FrontTok.op "(" :: _ => some rest
            | _ => none
          else if 1 < d then genScan (d - 1) rest
          else none
      | FrontTok.op ">>" =>
          if d = 2 then
            match rest with
            | FrontTok.op "(" :: _ => some rest
            | _ => none
          else if 2 < d then genScan (d - 2) rest
          else none
      | FrontTok.ident _ => genScan d rest
      | FrontTok.keyword s =>
          if s = "int" ∨ s = "float" ∨ s = "bool" ∨
              s = "str" ∨ s = "auto" ∨ s = "void" ∨
              s = "pulse" then genScan d rest
          else none
      | FrontTok.op o =>
          if o = "," ∨ o = "::" ∨ o = "->" ∨
              o = "(" ∨ o = ")" then genScan d rest
          else none
      | _ => none

/-- Lookahead specification, for every depth and token
    list: a successful scan consumes a prefix of
    type-name tokens only and stops at a remainder
    starting with the call's `(`. -/
theorem genScan_spec : ∀ (toks : List FrontTok) (d : Nat)
    (rest : List FrontTok),
    genScan d toks = some rest →
    (∃ pre, toks = pre ++ rest ∧ ∀ t ∈ pre, TypeTok t) ∧
    ∃ rest', rest = FrontTok.op "(" :: rest' := by
  intro toks
  induction toks with
  | nil => intro d rest h; simp [genScan] at h
  | cons t toks ih =>
      intro d rest h
      have step : ∀ {d' : Nat},
          genScan d' toks = some rest →
          (∃ pre, toks = pre ++ rest ∧
            ∀ t ∈ pre, TypeTok t) →
          TypeTok t →
          (∃ pre, t :: toks = pre ++ rest ∧
            ∀ t ∈ pre, TypeTok t) := by
        intro d' _ hpre ht
        obtain ⟨pre, rfl, hpre⟩ := hpre
        exact ⟨t :: pre, rfl, fun s hs => by
          cases hs with
          | head => exact ht
          | tail _ hs => exact hpre s hs⟩
      cases t with
      | ident s =>
          have h' : genScan d toks = some rest := h
          obtain ⟨hpre, hrest⟩ := ih d rest h'
          exact ⟨step h' hpre trivial, hrest⟩
      | keyword s =>
          by_cases hs : s = "int" ∨ s = "float" ∨
              s = "bool" ∨ s = "str" ∨ s = "auto" ∨
              s = "void" ∨ s = "pulse"
          · have h' : genScan d toks = some rest := by
              simpa [genScan, hs] using h
            obtain ⟨hpre, hrest⟩ := ih d rest h'
            exact ⟨step h' hpre hs, hrest⟩
          · simp [genScan, hs] at h
      | op o =>
          by_cases ho : o = "<" ∨ o = ">" ∨ o = ">>" ∨
              o = "," ∨ o = "::" ∨ o = "->" ∨
              o = "(" ∨ o = ")"
          · rcases ho with rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl
            · have h' : genScan (d + 1) toks =
                  some rest := h
              obtain ⟨hpre, hrest⟩ := ih (d + 1) rest h'
              exact ⟨step h' hpre (Or.inl rfl), hrest⟩
            · by_cases hd : d = 1
              · subst hd
                cases toks with
                | nil => simp [genScan] at h
                | cons t₁ toks₁ =>
                    cases t₁ with
                    | op o₁ =>
                        by_cases ho₁ : o₁ = "("
                        · subst ho₁
                          simp only [genScan, if_pos rfl]
                            at h
                          injection h with h
                          subst h
                          exact ⟨⟨[FrontTok.op ">"], rfl,
                            fun s hs => by
                              cases hs with
                              | head =>
                                  exact Or.inr (Or.inl rfl)
                              | tail _ hs => cases hs⟩,
                            ⟨toks₁, rfl⟩⟩
                        · simp [genScan, ho₁] at h
                    | _ => simp [genScan] at h
              · by_cases hd2 : 1 < d
                · have h' : genScan (d - 1) toks =
                      some rest := by
                    have heq : genScan d
                        (FrontTok.op ">" :: toks) =
                        genScan (d - 1) toks := by
                      simp [genScan, hd, hd2]
                    rwa [heq] at h
                  obtain ⟨hpre, hrest⟩ :=
                    ih (d - 1) rest h'
                  exact ⟨step h' hpre
                    (Or.inr (Or.inl rfl)), hrest⟩
                · simp [genScan, hd, hd2] at h
            · by_cases hd : d = 2
              · subst hd
                cases toks with
                | nil => simp [genScan] at h
                | cons t₁ toks₁ =>
                    cases t₁ with
                    | op o₁ =>
                        by_cases ho₁ : o₁ = "("
                        · subst ho₁
                          simp only [genScan, if_pos rfl]
                            at h
                          injection h with h
                          subst h
                          exact ⟨⟨[FrontTok.op ">>"], rfl,
                            fun s hs => by
                              cases hs with
                              | head =>
                                  exact Or.inr (Or.inr
                                    (Or.inl rfl))
                              | tail _ hs => cases hs⟩,
                            ⟨toks₁, rfl⟩⟩
                        · simp [genScan, ho₁] at h
                    | _ => simp [genScan] at h
              · by_cases hd2 : 2 < d
                · have h' : genScan (d - 2) toks =
                      some rest := by
                    have heq : genScan d
                        (FrontTok.op ">>" :: toks) =
                        genScan (d - 2) toks := by
                      simp [genScan, hd, hd2]
                    rwa [heq] at h
                  obtain ⟨hpre, hrest⟩ :=
                    ih (d - 2) rest h'
                  exact ⟨step h' hpre
                    (Or.inr (Or.inr (Or.inl rfl))), hrest⟩
                · simp [genScan, hd, hd2] at h
            · have h' : genScan d toks = some rest := by
                simpa [genScan] using h
              obtain ⟨hpre, hrest⟩ := ih d rest h'
              exact ⟨step h' hpre
                (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
                hrest⟩
            · have h' : genScan d toks = some rest := by
                simpa [genScan] using h
              obtain ⟨hpre, hrest⟩ := ih d rest h'
              exact ⟨step h' hpre
                (Or.inr (Or.inr (Or.inr (Or.inr
                  (Or.inl rfl))))), hrest⟩
            · have h' : genScan d toks = some rest := by
                simpa [genScan] using h
              obtain ⟨hpre, hrest⟩ := ih d rest h'
              exact ⟨step h' hpre
                (Or.inr (Or.inr (Or.inr (Or.inr
                  (Or.inr (Or.inl rfl)))))), hrest⟩
            · have h' : genScan d toks = some rest := by
                simpa [genScan] using h
              obtain ⟨hpre, hrest⟩ := ih d rest h'
              exact ⟨step h' hpre
                (Or.inr (Or.inr (Or.inr (Or.inr
                  (Or.inr (Or.inr (Or.inl rfl))))))),
                hrest⟩
            · have h' : genScan d toks = some rest := by
                simpa [genScan] using h
              obtain ⟨hpre, hrest⟩ := ih d rest h'
              exact ⟨step h' hpre
                (Or.inr (Or.inr (Or.inr (Or.inr
                  (Or.inr (Or.inr (Or.inr rfl))))))),
                hrest⟩
          · have hnot : ¬ (o = "," ∨ o = "::" ∨
                o = "->" ∨ o = "(" ∨ o = ")") := by
              rintro (rfl | rfl | rfl | rfl | rfl) <;>
                exact ho (by simp)
            have h1 : o ≠ "<" :=
              fun hh => ho (Or.inl hh)
            have h2 : o ≠ ">" :=
              fun hh => ho (Or.inr (Or.inl hh))
            have h3 : o ≠ ">>" :=
              fun hh => ho (Or.inr (Or.inr (Or.inl hh)))
            simp [genScan, h1, h2, h3, hnot] at h
      | intLit _ _ => simp [genScan] at h
      | floatLit _ _ => simp [genScan] at h
      | stringLit _ => simp [genScan] at h
      | fstringLit _ => simp [genScan] at h
      | charLit _ => simp [genScan] at h
      | link => simp [genScan] at h
      | error _ => simp [genScan] at h
      | eof => simp [genScan] at h

/-- A qualified path `Realm::make`: identifiers joined
    by `::`, at least one segment.  Fuel-bounded. -/
def parsePathF : Nat → List FrontTok →
    Option (List String × List FrontTok)
  | 0, _ => none
  | fuel + 1, FrontTok.ident s :: FrontTok.op "::" ::
      FrontTok.ident t :: rest =>
      match parsePathF fuel (FrontTok.ident t :: rest) with
      | some (path, rest') => some (s :: path, rest')
      | none => none
  | _ + 1, FrontTok.ident s :: rest => some ([s], rest)
  | _ + 1, _ => none

theorem parsePathF_spec : ∀ (fuel : Nat)
    (toks : List FrontTok) (path : List String)
    (rest : List FrontTok),
    parsePathF fuel toks = some (path, rest) →
    rest.length < toks.length ∧ TokSuffix rest toks ∧
    path ≠ [] := by
  intro fuel
  induction fuel with
  | zero => intro toks path rest h; simp [parsePathF] at h
  | succ fuel ih =>
      intro toks path rest h
      cases toks with
      | nil => simp [parsePathF] at h
      | cons t toks =>
          cases t with
          | ident s =>
              cases toks with
              | nil =>
                  simp only [parsePathF] at h
                  injection h with h
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
                  exact ⟨by simp, ⟨[_], rfl⟩, by simp⟩
              | cons t₁ toks₁ =>
                  by_cases ht₁ : t₁ = FrontTok.op "::"
                  · subst ht₁
                    cases toks₁ with
                    | nil =>
                        simp only [parsePathF] at h
                        injection h with h
                        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
                        exact ⟨by simp, ⟨[_], rfl⟩,
                          by simp⟩
                    | cons t₂ toks₂ =>
                        cases t₂ with
                        | ident u =>
                            have heq : parsePathF (fuel + 1)
                                (FrontTok.ident s ::
                                  FrontTok.op "::" ::
                                  FrontTok.ident u :: toks₂) =
                                match parsePathF fuel
                                    (FrontTok.ident u ::
                                      toks₂) with
                                | some (path, rest') =>
                                    some (s :: path, rest')
                                | none => none := rfl
                            rw [heq] at h
                            cases hPath : parsePathF fuel
                                (FrontTok.ident u :: toks₂) with
                            | none => simp [hPath] at h
                            | some p =>
                                obtain ⟨path₁, rest₁⟩ := p
                                simp only [hPath] at h
                                injection h with h
                                obtain ⟨rfl, rfl⟩ :=
                                  Prod.mk.inj h
                                obtain ⟨hlen, hsuf, -⟩ :=
                                  ih _ path₁ rest₁ hPath
                                exact ⟨by simp at hlen ⊢; omega,
                                  hsuf.cons.cons, by simp⟩
                        | _ =>
                            simp only [parsePathF] at h
                            injection h with h
                            obtain ⟨rfl, rfl⟩ :=
                              Prod.mk.inj h
                            exact ⟨by simp, ⟨[_], rfl⟩,
                              by simp⟩
                  · have heq : parsePathF (fuel + 1)
                        (FrontTok.ident s :: t₁ :: toks₁) =
                        some ([s], t₁ :: toks₁) := by
                      cases t₁ <;> simp [parsePathF, ht₁]
                    rw [heq] at h
                    injection h with h
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
                    exact ⟨by simp, ⟨[_], rfl⟩, by simp⟩
          | _ => simp [parsePathF] at h

/- Type names, generic argument lists and parenthesized
   type lists, mirroring `parse_type_name`.  The
   generic close splits `>>`: closing on `>>` leaves a
   `>` in the remainder for the enclosing generic, as
   `expect_generic_close` rewrites the token in place.
   Fuel-bounded; failure is `none`. -/
mutual
def parseTyNameF : Nat → List FrontTok →
    Option (TyName × List FrontTok)
  | 0, _ => none
  | fuel + 1, FrontTok.keyword "own" :: rest =>
      match parseTyNameF fuel rest with
      | some (ty, rest') => some (TyName.mode "own" ty, rest')
      | none => none
  | fuel + 1, FrontTok.keyword "ref" :: rest =>
      match parseTyNameF fuel rest with
      | some (ty, rest') => some (TyName.mode "ref" ty, rest')
      | none => none
  | fuel + 1, FrontTok.keyword "mut_ref" :: rest =>
      match parseTyNameF fuel rest with
      | some (ty, rest') =>
          some (TyName.mode "mut_ref" ty, rest')
      | none => none
  | fuel + 1, FrontTok.keyword "pulse" ::
      FrontTok.op "(" :: rest =>
      match parseTyParenF fuel rest with
      | some (params, FrontTok.op "->" :: rest') =>
          match parseTyNameF fuel rest' with
          | some (ret, rest'') =>
              some (TyName.fn params (some ret), rest'')
          | none => none
      | some (params, rest') =>
          some (TyName.fn params none, rest')
      | none => none
  | fuel + 1, FrontTok.op "(" :: rest =>
      match parseTyParenF fuel rest with
      | some (elems, rest') =>
          some (TyName.tuple elems, rest')
      | none => none
  | fuel + 1, FrontTok.keyword s :: rest =>
      if s = "int" ∨ s = "float" ∨ s = "bool" ∨
          s = "str" ∨ s = "auto" ∨ s = "void" then
        some (TyName.named [s] [], rest)
      else none
  | fuel + 1, FrontTok.ident s :: rest =>
      match parsePathF fuel (FrontTok.ident s :: rest) with
      | some (path, FrontTok.op "<" :: rest') =>
          match parseTyArgsF fuel rest' with
          | some (args, rest'') =>
              some (TyName.named path args, rest'')
          | none => none
      | some (path, rest') =>
          some (TyName.named path [], rest')
      | none => none
  | _ + 1, _ => none

/-- Generic type arguments after the opening `<`:
    type names separated by commas, closed by `>` or
    by half of a `>>` (which leaves a `>` behind). -/
def parseTyArgsF : Nat → List FrontTok →
    Option (List TyName × List FrontTok)
  | 0, _ => none
  | fuel + 1, toks =>
      match parseTyNameF fuel toks with
      | some (ty, FrontTok.op "," :: rest) =>
          match parseTyArgsF fuel rest with
          | some (args, rest') => some (ty :: args, rest')
          | none => none
      | some (ty, FrontTok.op ">" :: rest) =>
          some ([ty], rest)
      | some (ty, FrontTok.op ">>" :: rest) =>
          some ([ty], FrontTok.op ">" :: rest)
      | _ => none

/-- Parenthesized type list after the opening `(`:
    possibly empty, type names separated by commas,
    closed by `)`. -/
def parseTyParenF : Nat → List FrontTok →
    Option (List TyName × List FrontTok)
  | 0, _ => none
  | _ + 1, FrontTok.op ")" :: rest => some ([], rest)
  | fuel + 1, toks =>
      match parseTyNameF fuel toks with
      | some (ty, FrontTok.op "," :: rest) =>
          match parseTyParenF fuel rest with
          | some (args, rest') => some (ty :: args, rest')
          | none => none
      | some (ty, FrontTok.op ")" :: rest) =>
          some ([ty], rest)
      | _ => none
end

/-- Progress for the three type parsers at once, by
    fuel induction: each successful parse strictly
    advances and leaves a suffix remainder, and a
    generic argument list is non-empty. -/
theorem parseTy_aux : ∀ fuel : Nat,
    (∀ (toks : List FrontTok) (ty : TyName)
        (rest : List FrontTok),
      parseTyNameF fuel toks = some (ty, rest) →
      rest.length < toks.length ∧ TokRemainder rest toks) ∧
    (∀ (toks : List FrontTok) (args : List TyName)
        (rest : List FrontTok),
      parseTyArgsF fuel toks = some (args, rest) →
      rest.length < toks.length ∧ TokRemainder rest toks ∧
      args ≠ []) ∧
    (∀ (toks : List FrontTok) (args : List TyName)
        (rest : List FrontTok),
      parseTyParenF fuel toks = some (args, rest) →
      rest.length < toks.length ∧ TokRemainder rest toks) := by
  intro fuel
  induction fuel with
  | zero =>
      refine ⟨fun toks ty rest h => ?_,
        fun toks args rest h => ?_,
        fun toks args rest h => ?_⟩ <;>
        simp [parseTyNameF, parseTyArgsF, parseTyParenF] at h
  | succ fuel ih =>
      obtain ⟨ihName, ihArgs, ihParen⟩ := ih
      refine ⟨?_, ?_, ?_⟩
      · intro toks ty rest h
        cases toks with
        | nil => simp [parseTyNameF] at h
        | cons t toks =>
            cases t with
            | keyword s =>
                by_cases hs : s = "own" ∨ s = "ref" ∨
                    s = "mut_ref" ∨ s = "pulse" ∨
                    s = "int" ∨ s = "float" ∨ s = "bool" ∨
                    s = "str" ∨ s = "auto" ∨ s = "void"
                · rcases hs with rfl | rfl | rfl | rfl |
                    rfl | rfl | rfl | rfl | rfl | rfl
                  · simp only [parseTyNameF] at h
                    cases hTy : parseTyNameF fuel toks with
                    | none => simp [hTy] at h
                    | some p =>
                        obtain ⟨ty₁, rest₁⟩ := p
                        simp only [hTy] at h
                        injection h with h
                        obtain ⟨-, rfl⟩ := Prod.mk.inj h
                        obtain ⟨hlen, hsuf⟩ :=
                          ihName toks ty₁ rest₁ hTy
                        exact ⟨by simp at hlen ⊢; omega,
                          hsuf.cons⟩
                  · simp only [parseTyNameF] at h
                    cases hTy : parseTyNameF fuel toks with
                    | none => simp [hTy] at h
                    | some p =>
                        obtain ⟨ty₁, rest₁⟩ := p
                        simp only [hTy] at h
                        injection h with h
                        obtain ⟨-, rfl⟩ := Prod.mk.inj h
                        obtain ⟨hlen, hsuf⟩ :=
                          ihName toks ty₁ rest₁ hTy
                        exact ⟨by simp at hlen ⊢; omega,
                          hsuf.cons⟩
                  · simp only [parseTyNameF] at h
                    cases hTy : parseTyNameF fuel toks with
                    | none => simp [hTy] at h
                    | some p =>
                        obtain ⟨ty₁, rest₁⟩ := p
                        simp only [hTy] at h
                        injection h with h
                        obtain ⟨-, rfl⟩ := Prod.mk.inj h
                        obtain ⟨hlen, hsuf⟩ :=
                          ihName toks ty₁ rest₁ hTy
                        exact ⟨by simp at hlen ⊢; omega,
                          hsuf.cons⟩
                  · cases toks with
                    | nil => simp [parseTyNameF] at h
                    | cons t₁ toks₁ =>
                        by_cases ht₁ : t₁ = FrontTok.op "("
                        · subst ht₁
                          simp only [parseTyNameF] at h
                          cases hParen :
                              parseTyParenF fuel toks₁ with
                          | none => simp [hParen] at h
                          | some p =>
                              obtain ⟨params, rest₁⟩ := p
                              obtain ⟨hlen₁, hsuf₁⟩ :=
                                ihParen toks₁ params rest₁
                                  hParen
                              cases rest₁ with
                              | nil =>
                                  simp only [hParen] at h
                                  injection h with h
                                  obtain ⟨-, rfl⟩ :=
                                    Prod.mk.inj h
                                  exact ⟨by simp at hlen₁ ⊢,
                                    hsuf₁.cons.cons⟩
                              | cons t₂ rest₂ =>
                                  by_cases ht₂ :
                                      t₂ = FrontTok.op "->"
                                  · subst ht₂
                                    simp only [hParen] at h
                                    cases hTy :
                                        parseTyNameF fuel
                                          rest₂ with
                                    | none =>
                                        simp [hTy] at h
                                    | some q =>
                                        obtain ⟨ret, rest₃⟩ :=
                                          q
                                        simp only [hTy] at h
                                        injection h with h
                                        obtain ⟨-, rfl⟩ :=
                                          Prod.mk.inj h
                                        obtain ⟨hlen₂, hsuf₂⟩ :=
                                          ihName rest₂ ret
                                            rest₃ hTy
                                        exact ⟨by simp at hlen₁ hlen₂ ⊢; omega,
                                          hsuf₂.trans
                                            hsuf₁.tail.cons.cons⟩
                                  · have hmatch :
                                        (match some
                                            (params,
                                              t₂ :: rest₂) with
                                        | some (params,
                                            FrontTok.op "->" ::
                                              rest') =>
                                            match parseTyNameF
                                                fuel rest' with
                                            | some (ret,
                                                rest'') =>
                                                some (TyName.fn
                                                  params
                                                  (some ret),
                                                  rest'')
                                            | none => none
                                        | some (params,
                                            rest') =>
                                            some (TyName.fn
                                              params none,
                                              rest')
                                        | none => none) =
                                          some (TyName.fn
                                            params none,
                                            t₂ :: rest₂) := by
                                      cases t₂ <;>
                                        simp [ht₂]
                                    simp only [hParen] at h
                                    rw [hmatch] at h
                                    injection h with h
                                    obtain ⟨-, rfl⟩ :=
                                      Prod.mk.inj h
                                    exact ⟨by simp at hlen₁ ⊢; omega,
                                      hsuf₁.cons.cons⟩
                        · have heq : parseTyNameF (fuel + 1)
                              (FrontTok.keyword "pulse" ::
                                t₁ :: toks₁) = none := by
                            cases t₁ <;>
                              simp [parseTyNameF, ht₁]
                          rw [heq] at h
                          cases h
                  · have heq : parseTyNameF (fuel + 1)
                        (FrontTok.keyword "int" :: toks) =
                        some (TyName.named ["int"] [],
                          toks) := rfl
                    rw [heq] at h
                    injection h with h
                    obtain ⟨-, rfl⟩ := Prod.mk.inj h
                    exact ⟨by simp, TokRemainder.suffix ⟨[_], rfl⟩⟩
                  · have heq : parseTyNameF (fuel + 1)
                        (FrontTok.keyword "float" :: toks) =
                        some (TyName.named ["float"] [],
                          toks) := rfl
                    rw [heq] at h
                    injection h with h
                    obtain ⟨-, rfl⟩ := Prod.mk.inj h
                    exact ⟨by simp, TokRemainder.suffix ⟨[_], rfl⟩⟩
                  · have heq : parseTyNameF (fuel + 1)
                        (FrontTok.keyword "bool" :: toks) =
                        some (TyName.named ["bool"] [],
                          toks) := rfl
                    rw [heq] at h
                    injection h with h
                    obtain ⟨-, rfl⟩ := Prod.mk.inj h
                    exact ⟨by simp, TokRemainder.suffix ⟨[_], rfl⟩⟩
                  · have heq : parseTyNameF (fuel + 1)
                        (FrontTok.keyword "str" :: toks) =
                        some (TyName.named ["str"] [],
                          toks) := rfl
                    rw [heq] at h
                    injection h with h
                    obtain ⟨-, rfl⟩ := Prod.mk.inj h
                    exact ⟨by simp, TokRemainder.suffix ⟨[_], rfl⟩⟩
                  · have heq : parseTyNameF (fuel + 1)
                        (FrontTok.keyword "auto" :: toks) =
                        some (TyName.named ["auto"] [],
                          toks) := rfl
                    rw [heq] at h
                    injection h with h
                    obtain ⟨-, rfl⟩ := Prod.mk.inj h
                    exact ⟨by simp, TokRemainder.suffix ⟨[_], rfl⟩⟩
                  · have heq : parseTyNameF (fuel + 1)
                        (FrontTok.keyword "void" :: toks) =
                        some (TyName.named ["void"] [],
                          toks) := rfl
                    rw [heq] at h
                    injection h with h
                    obtain ⟨-, rfl⟩ := Prod.mk.inj h
                    exact ⟨by simp, TokRemainder.suffix ⟨[_], rfl⟩⟩
                · have heq : parseTyNameF (fuel + 1)
                      (FrontTok.keyword s :: toks) =
                      none := by
                    have h1 : s ≠ "own" :=
                      fun hh => hs (Or.inl hh)
                    have h2 : s ≠ "ref" :=
                      fun hh => hs (Or.inr (Or.inl hh))
                    have h3 : s ≠ "mut_ref" :=
                      fun hh => hs (Or.inr (Or.inr
                        (Or.inl hh)))
                    have h4 : s ≠ "pulse" :=
                      fun hh => hs (Or.inr (Or.inr (Or.inr
                        (Or.inl hh))))
                    have h5 : ¬ (s = "int" ∨ s = "float" ∨
                        s = "bool" ∨ s = "str" ∨
                        s = "auto" ∨ s = "void") :=
                      fun hh => hs (Or.inr (Or.inr (Or.inr
                        (Or.inr hh))))
                    simp [parseTyNameF, h1, h2, h3, h4, h5]
                  rw [heq] at h
                  cases h
            | ident s =>
                simp only [parseTyNameF] at h
                cases hPath : parsePathF fuel
                    (FrontTok.ident s :: toks) with
                | none => simp [hPath] at h
                | some p =>
                    obtain ⟨path, rest₁⟩ := p
                    obtain ⟨hlen₁, hsuf₁, -⟩ :=
                      parsePathF_spec fuel _ path rest₁
                        hPath
                    cases rest₁ with
                    | nil =>
                        simp only [hPath] at h
                        injection h with h
                        obtain ⟨-, rfl⟩ := Prod.mk.inj h
                        exact ⟨by simp at hlen₁ ⊢,
                          TokRemainder.suffix hsuf₁⟩
                    | cons t₁ rest₂ =>
                        by_cases ht₁ : t₁ = FrontTok.op "<"
                        · subst ht₁
                          simp only [hPath] at h
                          cases hArgs :
                              parseTyArgsF fuel rest₂ with
                          | none => simp [hArgs] at h
                          | some q =>
                              obtain ⟨args, rest₃⟩ := q
                              simp only [hArgs] at h
                              injection h with h
                              obtain ⟨-, rfl⟩ :=
                                Prod.mk.inj h
                              obtain ⟨hlen₂, hsuf₂, -⟩ :=
                                ihArgs rest₂ args rest₃
                                  hArgs
                              exact ⟨by simp at hlen₁ hlen₂ ⊢; omega,
                                hsuf₂.trans (TokRemainder.suffix hsuf₁.tail)⟩
                        · have hmatch :
                              (match some
                                  (path, t₁ :: rest₂) with
                              | some (path,
                                  FrontTok.op "<" ::
                                    rest') =>
                                  match parseTyArgsF fuel
                                      rest' with
                                  | some (args, rest'') =>
                                      some (TyName.named
                                        path args, rest'')
                                  | none => none
                              | some (path, rest') =>
                                  some (TyName.named path
                                    [], rest')
                              | none => none) =
                                some (TyName.named path [],
                                  t₁ :: rest₂) := by
                            cases t₁ <;> simp [ht₁]
                          simp only [hPath] at h
                          rw [hmatch] at h
                          injection h with h
                          obtain ⟨-, rfl⟩ := Prod.mk.inj h
                          exact ⟨by simp at hlen₁ ⊢; omega,
                            TokRemainder.suffix hsuf₁⟩
            | op o =>
                by_cases ho : o = "("
                · subst ho
                  simp only [parseTyNameF] at h
                  cases hParen : parseTyParenF fuel toks with
                  | none => simp [hParen] at h
                  | some p =>
                      obtain ⟨elems, rest₁⟩ := p
                      simp only [hParen] at h
                      injection h with h
                      obtain ⟨-, rfl⟩ := Prod.mk.inj h
                      obtain ⟨hlen, hsuf⟩ :=
                        ihParen toks elems rest₁ hParen
                      exact ⟨by simp at hlen ⊢; omega,
                        hsuf.cons⟩
                · have heq : parseTyNameF (fuel + 1)
                      (FrontTok.op o :: toks) = none := by
                    simp [parseTyNameF, ho]
                  rw [heq] at h
                  cases h
            | _ => simp [parseTyNameF] at h
      · intro toks args rest h
        have heq : parseTyArgsF (fuel + 1) toks =
            match parseTyNameF fuel toks with
            | some (ty, FrontTok.op "," :: rest) =>
                match parseTyArgsF fuel rest with
                | some (args, rest') =>
                    some (ty :: args, rest')
                | none => none
            | some (ty, FrontTok.op ">" :: rest) =>
                some ([ty], rest)
            | some (ty, FrontTok.op ">>" :: rest) =>
                some ([ty], FrontTok.op ">" :: rest)
            | _ => none := rfl
        rw [heq] at h
        cases hTy : parseTyNameF fuel toks with
        | none => simp [hTy] at h
        | some p =>
            obtain ⟨ty, rest₁⟩ := p
            obtain ⟨hlen₁, hsuf₁⟩ :=
              ihName toks ty rest₁ hTy
            cases rest₁ with
            | nil => simp [hTy] at h
            | cons t₁ rest₂ =>
                by_cases ht₁ : t₁ = FrontTok.op ","
                · subst ht₁
                  simp only [hTy] at h
                  cases hArgs : parseTyArgsF fuel rest₂ with
                  | none => simp [hArgs] at h
                  | some q =>
                      obtain ⟨args₁, rest₃⟩ := q
                      simp only [hArgs] at h
                      injection h with h
                      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
                      obtain ⟨hlen₂, hsuf₂, -⟩ :=
                        ihArgs rest₂ args₁ rest₃ hArgs
                      exact ⟨by simp at hlen₁ hlen₂ ⊢; omega,
                        hsuf₂.trans hsuf₁.tail, by simp⟩
                · by_cases ht₂ : t₁ = FrontTok.op ">"
                  · subst ht₂
                    simp only [hTy] at h
                    injection h with h
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
                    exact ⟨by simp at hlen₁ ⊢; omega,
                      hsuf₁.tail, by simp⟩
                  · by_cases ht₃ : t₁ = FrontTok.op ">>"
                    · subst ht₃
                      simp only [hTy] at h
                      injection h with h
                      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
                      exact ⟨by simp at hlen₁ ⊢; omega,
                        TokRemainder.split hsuf₁.toSuffix_cons_gtgt, by simp⟩
                    · have hnone :
                          (match some (ty, t₁ :: rest₂) with
                          | some (ty, FrontTok.op "," ::
                              rest) =>
                              match parseTyArgsF fuel rest with
                              | some (args, rest') =>
                                  some (ty :: args, rest')
                              | none => none
                          | some (ty, FrontTok.op ">" ::
                              rest) => some ([ty], rest)
                          | some (ty, FrontTok.op ">>" ::
                              rest) =>
                              some ([ty],
                                FrontTok.op ">" :: rest)
                          | _ => none) = none := by
                        cases t₁ <;>
                          simp [ht₁, ht₂, ht₃]
                      simp only [hTy] at h
                      rw [hnone] at h
                      cases h
      · intro toks args rest h
        cases toks with
        | nil =>
            have heq : parseTyParenF (fuel + 1) [] =
                match parseTyNameF fuel [] with
                | some (ty, FrontTok.op "," :: rest) =>
                    match parseTyParenF fuel rest with
                    | some (args, rest') =>
                        some (ty :: args, rest')
                    | none => none
                | some (ty, FrontTok.op ")" :: rest) =>
                    some ([ty], rest)
                | _ => none := rfl
            rw [heq] at h
            cases hTy : parseTyNameF fuel [] with
            | none => simp [hTy] at h
            | some p =>
                obtain ⟨ty, rest₁⟩ := p
                obtain ⟨hlen, -⟩ := ihName [] ty rest₁ hTy
                simp at hlen
        | cons t toks =>
            by_cases ht : t = FrontTok.op ")"
            · subst ht
              simp only [parseTyParenF] at h
              injection h with h
              obtain ⟨-, rfl⟩ := Prod.mk.inj h
              exact ⟨by simp, TokRemainder.suffix ⟨[_], rfl⟩⟩
            · have heq : parseTyParenF (fuel + 1)
                  (t :: toks) =
                  match parseTyNameF fuel (t :: toks) with
                  | some (ty, FrontTok.op "," :: rest) =>
                      match parseTyParenF fuel rest with
                      | some (args, rest') =>
                          some (ty :: args, rest')
                      | none => none
                  | some (ty, FrontTok.op ")" :: rest) =>
                      some ([ty], rest)
                  | _ => none := by
                cases t <;> simp [parseTyParenF, ht]
              rw [heq] at h
              cases hTy : parseTyNameF fuel (t :: toks) with
              | none => simp [hTy] at h
              | some p =>
                  obtain ⟨ty, rest₁⟩ := p
                  obtain ⟨hlen₁, hsuf₁⟩ :=
                    ihName _ ty rest₁ hTy
                  cases rest₁ with
                  | nil => simp [hTy] at h
                  | cons t₁ rest₂ =>
                      by_cases ht₁ : t₁ = FrontTok.op ","
                      · subst ht₁
                        simp only [hTy] at h
                        cases hParen :
                            parseTyParenF fuel rest₂ with
                        | none => simp [hParen] at h
                        | some q =>
                            obtain ⟨args₁, rest₃⟩ := q
                            simp only [hParen] at h
                            injection h with h
                            obtain ⟨-, rfl⟩ :=
                              Prod.mk.inj h
                            obtain ⟨hlen₂, hsuf₂⟩ :=
                              ihParen rest₂ args₁ rest₃
                                hParen
                            exact ⟨by simp at hlen₁ hlen₂ ⊢; omega,
                              hsuf₂.trans hsuf₁.tail⟩
                      · by_cases ht₂ : t₁ = FrontTok.op ")"
                        · subst ht₂
                          simp only [hTy] at h
                          injection h with h
                          obtain ⟨-, rfl⟩ :=
                            Prod.mk.inj h
                          exact ⟨by simp at hlen₁ ⊢; omega,
                            hsuf₁.tail⟩
                        · have hnone :
                              (match some
                                  (ty, t₁ :: rest₂) with
                              | some (ty,
                                  FrontTok.op "," ::
                                    rest) =>
                                  match parseTyParenF
                                      fuel rest with
                                  | some (args, rest') =>
                                      some (ty :: args,
                                        rest')
                                  | none => none
                              | some (ty,
                                  FrontTok.op ")" ::
                                    rest) =>
                                  some ([ty], rest)
                              | _ => none) = none := by
                            cases t₁ <;> simp [ht₁, ht₂]
                          simp only [hTy] at h
                          rw [hnone] at h
                          cases h

theorem parseTyNameF_progress {fuel : Nat}
    {toks : List FrontTok} {ty : TyName}
    {rest : List FrontTok}
    (h : parseTyNameF fuel toks = some (ty, rest)) :
    rest.length < toks.length ∧ TokRemainder rest toks :=
  (parseTy_aux fuel).1 toks ty rest h

theorem parseTyArgsF_spec {fuel : Nat}
    {toks : List FrontTok} {args : List TyName}
    {rest : List FrontTok}
    (h : parseTyArgsF fuel toks = some (args, rest)) :
    rest.length < toks.length ∧ TokRemainder rest toks ∧
    args ≠ [] :=
  (parseTy_aux fuel).2.1 toks args rest h

/- Lambda parameter lists, after the opening `|`:
   `name [: Type]` parameters separated by optional
   commas (the surface matches a comma optionally
   after each parameter, so juxtaposed parameters and
   a trailing comma both parse), closed by `|`; an
   immediate `|` is the empty list (`| |`). -/
mutual
def parseLamParamsF : Nat → List FrontTok →
    Option (List LamParam × List FrontTok)
  | 0, _ => none
  | _ + 1, FrontTok.op "|" :: rest => some ([], rest)
  | fuel + 1, FrontTok.ident name ::
      FrontTok.op ":" :: rest =>
      match parseTyNameF fuel rest with
      | some (ty, rest') =>
          parseLamParamsAfterF fuel ⟨name, some ty⟩ rest'
      | none => none
  | fuel + 1, FrontTok.ident name :: rest =>
      parseLamParamsAfterF fuel ⟨name, none⟩ rest
  | _ + 1, _ => none

/-- After one parameter: optional comma, then the
    closing `|` or the next parameter. -/
def parseLamParamsAfterF : Nat → LamParam →
    List FrontTok → Option (List LamParam × List FrontTok)
  | 0, _, _ => none
  | _ + 1, param, FrontTok.op "," ::
      FrontTok.op "|" :: rest => some ([param], rest)
  | fuel + 1, param, FrontTok.op "," :: rest =>
      match parseLamParamsF fuel rest with
      | some (params, rest') => some (param :: params, rest')
      | none => none
  | _ + 1, param, FrontTok.op "|" :: rest =>
      some ([param], rest)
  | fuel + 1, param, toks =>
      match parseLamParamsF fuel toks with
      | some (params, rest') => some (param :: params, rest')
      | none => none
end

/-- Progress for the parameter list and its tail, by
    fuel induction: each successful parse strictly
    advances and leaves a suffix remainder. -/
theorem parseLamParams_aux : ∀ fuel : Nat,
    (∀ (toks : List FrontTok) (params : List LamParam)
        (rest : List FrontTok),
      parseLamParamsF fuel toks = some (params, rest) →
      rest.length < toks.length ∧ TokRemainder rest toks) ∧
    (∀ (param : LamParam) (toks : List FrontTok)
        (params : List LamParam) (rest : List FrontTok),
      parseLamParamsAfterF fuel param toks =
        some (params, rest) →
      rest.length ≤ toks.length ∧ TokRemainder rest toks) := by
  intro fuel
  induction fuel with
  | zero =>
      refine ⟨fun toks params rest h => ?_,
        fun param toks params rest h => ?_⟩ <;>
        simp [parseLamParamsF, parseLamParamsAfterF] at h
  | succ fuel ih =>
      obtain ⟨ihParams, ihAfter⟩ := ih
      constructor
      · intro toks params rest h
        cases toks with
        | nil => simp [parseLamParamsF] at h
        | cons t toks =>
            cases t with
            | op o =>
                by_cases ho : o = "|"
                · subst ho
                  simp only [parseLamParamsF] at h
                  injection h with h
                  obtain ⟨-, rfl⟩ := Prod.mk.inj h
                  exact ⟨by simp, TokRemainder.suffix ⟨[_], rfl⟩⟩
                · have heq : parseLamParamsF (fuel + 1)
                      (FrontTok.op o :: toks) = none := by
                    simp [parseLamParamsF, ho]
                  rw [heq] at h
                  cases h
            | ident name =>
                cases toks with
                | nil =>
                    simp only [parseLamParamsF] at h
                    obtain ⟨hlen, hsuf⟩ :=
                      ihAfter ⟨name, none⟩ [] params rest h
                    exact ⟨by simp at hlen ⊢; omega,
                      hsuf.cons⟩
                | cons t₁ toks₁ =>
                    by_cases ht₁ : t₁ = FrontTok.op ":"
                    · subst ht₁
                      simp only [parseLamParamsF] at h
                      cases hTy : parseTyNameF fuel toks₁ with
                      | none => simp [hTy] at h
                      | some p =>
                          obtain ⟨ty, rest₁⟩ := p
                          simp only [hTy] at h
                          obtain ⟨hlen₁, hsuf₁⟩ :=
                            parseTyNameF_progress hTy
                          obtain ⟨hlen₂, hsuf₂⟩ :=
                            ihAfter ⟨name, some ty⟩ rest₁
                              params rest h
                          exact ⟨by simp at hlen₁ hlen₂ ⊢; omega,
                            (hsuf₂.trans hsuf₁).cons.cons⟩
                    · have heq : parseLamParamsF (fuel + 1)
                          (FrontTok.ident name ::
                            t₁ :: toks₁) =
                          parseLamParamsAfterF fuel
                            ⟨name, none⟩ (t₁ :: toks₁) := by
                        cases t₁ <;>
                          simp [parseLamParamsF, ht₁]
                      rw [heq] at h
                      obtain ⟨hlen, hsuf⟩ :=
                        ihAfter ⟨name, none⟩ _ params
                          rest h
                      exact ⟨by simp at hlen ⊢; omega,
                        hsuf.cons⟩
            | _ => simp [parseLamParamsF] at h
      · intro param toks params rest h
        cases toks with
        | nil =>
            simp only [parseLamParamsAfterF] at h
            cases hParams : parseLamParamsF fuel [] with
            | none => simp [hParams] at h
            | some p =>
                obtain ⟨params₁, rest₁⟩ := p
                obtain ⟨hlen, -⟩ :=
                  ihParams [] params₁ rest₁ hParams
                simp at hlen
        | cons t toks =>
            by_cases ht : t = FrontTok.op ","
            · subst ht
              cases toks with
              | nil =>
                  simp only [parseLamParamsAfterF] at h
                  cases hParams :
                      parseLamParamsF fuel [] with
                  | none => simp [hParams] at h
                  | some p =>
                      obtain ⟨params₁, rest₁⟩ := p
                      obtain ⟨hlen, -⟩ :=
                        ihParams [] params₁ rest₁ hParams
                      simp at hlen
              | cons t₁ toks₁ =>
                  by_cases ht₁ : t₁ = FrontTok.op "|"
                  · subst ht₁
                    simp only [parseLamParamsAfterF] at h
                    injection h with h
                    obtain ⟨-, rfl⟩ := Prod.mk.inj h
                    exact ⟨by simp only [List.length_cons]; omega, TokRemainder.suffix ⟨[_, _], rfl⟩⟩
                  · have heq : parseLamParamsAfterF
                        (fuel + 1) param
                        (FrontTok.op "," :: t₁ :: toks₁) =
                        match parseLamParamsF fuel
                            (t₁ :: toks₁) with
                        | some (params, rest') =>
                            some (param :: params, rest')
                        | none => none := by
                      cases t₁ <;>
                        simp [parseLamParamsAfterF, ht₁]
                    rw [heq] at h
                    cases hParams : parseLamParamsF fuel
                        (t₁ :: toks₁) with
                    | none => simp [hParams] at h
                    | some p =>
                        obtain ⟨params₁, rest₁⟩ := p
                        simp only [hParams] at h
                        injection h with h
                        obtain ⟨-, rfl⟩ := Prod.mk.inj h
                        obtain ⟨hlen, hsuf⟩ :=
                          ihParams _ params₁ rest₁ hParams
                        exact ⟨by simp at hlen ⊢; omega,
                          hsuf.cons⟩
            · by_cases ht2 : t = FrontTok.op "|"
              · subst ht2
                simp only [parseLamParamsAfterF] at h
                injection h with h
                obtain ⟨-, rfl⟩ := Prod.mk.inj h
                exact ⟨by simp, TokRemainder.suffix ⟨[_], rfl⟩⟩
              · have heq : parseLamParamsAfterF
                    (fuel + 1) param (t :: toks) =
                    match parseLamParamsF fuel (t :: toks) with
                    | some (params, rest') =>
                        some (param :: params, rest')
                    | none => none := by
                  cases t <;>
                    simp [parseLamParamsAfterF, ht, ht2]
                rw [heq] at h
                cases hParams :
                    parseLamParamsF fuel (t :: toks) with
                | none => simp [hParams] at h
                | some p =>
                    obtain ⟨params₁, rest₁⟩ := p
                    simp only [hParams] at h
                    injection h with h
                    obtain ⟨-, rfl⟩ := Prod.mk.inj h
                    obtain ⟨hlen, hsuf⟩ :=
                      ihParams _ params₁ rest₁ hParams
                    exact ⟨by simp at hlen ⊢; omega, hsuf⟩

theorem parseLamParamsF_progress {fuel : Nat}
    {toks : List FrontTok} {params : List LamParam}
    {rest : List FrontTok}
    (h : parseLamParamsF fuel toks = some (params, rest)) :
    rest.length < toks.length ∧ TokRemainder rest toks :=
  (parseLamParams_aux fuel).1 toks params rest h

/-- The primary a path denotes without type arguments:
    one segment is a variable, more are a path. -/
def primaryOfPath : List String → List FrontTok →
    Option (LExpr × List FrontTok)
  | [s], rest => some (LExpr.base (FrontExpr.var s), rest)
  | path, rest => some (LExpr.path path, rest)

/-- Primaries of this layer: an identifier or
    `::`-path, with explicit type arguments when the
    lookahead succeeds (`name<Type, ...>`, left for the
    postfix loop to call), and otherwise the fragment
    primaries of the earlier layers.  When the
    lookahead fails the `<` is left for the loop as
    the comparison operator. -/
def parseLPrimaryF : Nat → List FrontTok →
    Option (LExpr × List FrontTok)
  | 0, _ => none
  | fuel + 1, FrontTok.ident s :: rest =>
      match parsePathF fuel (FrontTok.ident s :: rest) with
      | some (path, FrontTok.op "<" :: rest') =>
          if (genScan 1 rest').isSome then
            match parseTyArgsF fuel rest' with
            | some (args, rest'') =>
                some (LExpr.genName path args, rest'')
            | none => none
          else primaryOfPath path (FrontTok.op "<" :: rest')
      | some (path, rest') => primaryOfPath path rest'
      | none => none
  | fuel + 1, toks =>
      match parsePrimaryF (fuel + 1) toks with
      | some (e, rest) => some (LExpr.base e, rest)
      | none => none


/-- Equation: a non-identifier head goes through the
    fragment primary. -/
theorem parseLPrimaryF_other {fuel : Nat}
    {toks : List FrontTok}
    (h : ∀ (s : String) (rest : List FrontTok),
      toks ≠ FrontTok.ident s :: rest) :
    parseLPrimaryF (fuel + 1) toks =
      match parsePrimaryF (fuel + 1) toks with
      | some (e, rest) => some (LExpr.base e, rest)
      | none => none := by
  cases toks with
  | nil => rfl
  | cons t toks =>
      cases t with
      | ident s => exact absurd rfl (h s toks)
      | _ => rfl

/-- A successful primary parse strictly advances,
    leaves a suffix remainder and produces a
    well-formed tree. -/
theorem parseLPrimaryF_spec {fuel : Nat}
    {toks : List FrontTok} {e : LExpr}
    {rest : List FrontTok}
    (h : parseLPrimaryF fuel toks = some (e, rest)) :
    rest.length < toks.length ∧ TokRemainder rest toks ∧
    LExprWF e := by
  cases fuel with
  | zero => simp [parseLPrimaryF] at h
  | succ fuel =>
      cases toks with
      | nil =>
          simp only [parseLPrimaryF] at h
          cases hPrim : parsePrimaryF (fuel + 1) [] with
          | none => simp [hPrim] at h
          | some p =>
              obtain ⟨e₀, rest₁⟩ := p
              obtain ⟨hlen, -⟩ := parsePrimaryF_progress hPrim
              simp at hlen
      | cons t toks =>
          by_cases hex : ∃ s, t = FrontTok.ident s
          · obtain ⟨s, rfl⟩ := hex
            simp only [parseLPrimaryF] at h
            cases hPath : parsePathF fuel
                (FrontTok.ident s :: toks) with
            | none => simp [hPath] at h
            | some p =>
                obtain ⟨path, rest₁⟩ := p
                obtain ⟨hlen₁, hsuf₁, hpath⟩ :=
                  parsePathF_spec fuel _ path rest₁ hPath
                have hOfPath : ∀ (rest₂ : List FrontTok),
                    primaryOfPath path rest₂ =
                      some (e, rest) →
                    rest = rest₂ ∧ LExprWF e := by
                  intro rest₂ hOf
                  cases path with
                  | nil => exact absurd rfl hpath
                  | cons a path =>
                      cases path with
                      | nil =>
                          simp only [primaryOfPath] at hOf
                          injection hOf with hOf
                          obtain ⟨rfl, rfl⟩ :=
                            Prod.mk.inj hOf
                          exact ⟨rfl, LExprWF.base _⟩
                      | cons b path =>
                          simp only [primaryOfPath] at hOf
                          injection hOf with hOf
                          obtain ⟨rfl, rfl⟩ :=
                            Prod.mk.inj hOf
                          exact ⟨rfl, LExprWF.path (by
                            simp)⟩
                cases rest₁ with
                | nil =>
                    simp only [hPath] at h
                    obtain ⟨rfl, hwf⟩ := hOfPath [] h
                    exact ⟨by simp at hlen₁ ⊢,
                      TokRemainder.suffix hsuf₁, hwf⟩
                | cons t₁ rest₂ =>
                    by_cases ht₁ : t₁ = FrontTok.op "<"
                    · subst ht₁
                      simp only [hPath] at h
                      by_cases hscan :
                          (genScan 1 rest₂).isSome
                      · rw [if_pos hscan] at h
                        cases hArgs :
                            parseTyArgsF fuel rest₂ with
                        | none => simp [hArgs] at h
                        | some q =>
                            obtain ⟨args, rest₃⟩ := q
                            simp only [hArgs] at h
                            injection h with h
                            obtain ⟨rfl, rfl⟩ :=
                              Prod.mk.inj h
                            obtain ⟨hlen₂, hsuf₂, hargs⟩ :=
                              parseTyArgsF_spec hArgs
                            exact ⟨by simp at hlen₁ hlen₂ ⊢; omega,
                              hsuf₂.trans (TokRemainder.suffix hsuf₁.tail),
                              LExprWF.genName hpath hargs⟩
                      · rw [if_neg hscan] at h
                        obtain ⟨rfl, hwf⟩ :=
                          hOfPath _ h
                        exact ⟨by simp at hlen₁ ⊢; omega,
                          TokRemainder.suffix hsuf₁, hwf⟩
                    · have hmatch :
                          (match some (path, t₁ :: rest₂) with
                          | some (path,
                              FrontTok.op "<" :: rest') =>
                              if (genScan 1 rest').isSome then
                                match parseTyArgsF fuel
                                    rest' with
                                | some (args, rest'') =>
                                    some (LExpr.genName
                                      path args, rest'')
                                | none => none
                              else primaryOfPath path
                                (FrontTok.op "<" :: rest')
                          | some (path, rest') =>
                              primaryOfPath path rest'
                          | none => none) =
                            primaryOfPath path
                              (t₁ :: rest₂) := by
                        cases t₁ <;> simp [ht₁]
                      simp only [hPath] at h
                      rw [hmatch] at h
                      obtain ⟨rfl, hwf⟩ := hOfPath _ h
                      exact ⟨hlen₁,
                        TokRemainder.suffix hsuf₁, hwf⟩
          · rw [parseLPrimaryF_other
                (toks := t :: toks)
                (fun s rest hcon =>
                  hex ⟨s, (List.cons.inj hcon).1⟩)] at h
            cases hPrim : parsePrimaryF (fuel + 1)
                (t :: toks) with
            | none => simp [hPrim] at h
            | some p =>
                obtain ⟨e₀, rest₁⟩ := p
                simp only [hPrim] at h
                injection h with h
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
                obtain ⟨hlen, hsuf⟩ :=
                  parsePrimaryF_progress hPrim
                exact ⟨hlen, TokRemainder.suffix hsuf, LExprWF.base e₀⟩

/- The precedence-climbing loop with lambdas and
   generic primaries, mirroring
   `parse_expr`/`parse_prefix`/`parse_infix`: prefix
   unary `-`/`!`/`~`/`&`/`*` at precedence 14, a
   lambda at a head `|`/`||` whose body parses at
   `Prec::Assign` (1) with an optional `-> Type`
   annotation before it (a block body is a definite
   `none` in this fragment), primaries as above, then
   the loop dispatching postfix operators at
   precedence 15 — call arguments and index
   expressions full expressions of this layer — and
   binary operators at their table precedence.
   Fuel-bounded; failure is `none`, a definite error. -/
mutual
def parseLExprF : Nat → Nat → List FrontTok →
    Option (LExpr × List FrontTok)
  | 0, _, _ => none
  | fuel + 1, minPrec, FrontTok.op "|" :: rest =>
      match parseLamParamsF fuel rest with
      | some (params, FrontTok.op "->" :: rest') =>
          match parseTyNameF fuel rest' with
          | some (ty, FrontTok.op "{" :: _) => none
          | some (ty, rest'') =>
              match parseLExprF fuel 1 rest'' with
              | some (body, rest''') =>
                  parseLContinueF fuel minPrec
                    (LExpr.lambda params (some ty) body)
                    rest'''
              | none => none
          | none => none
      | some (params, FrontTok.op "{" :: _) => none
      | some (params, rest') =>
          match parseLExprF fuel 1 rest' with
          | some (body, rest'') =>
              parseLContinueF fuel minPrec
                (LExpr.lambda params none body) rest''
          | none => none
      | none => none
  | fuel + 1, minPrec, FrontTok.op "||" :: rest =>
      match rest with
      | FrontTok.op "->" :: rest' =>
          match parseTyNameF fuel rest' with
          | some (ty, FrontTok.op "{" :: _) => none
          | some (ty, rest'') =>
              match parseLExprF fuel 1 rest'' with
              | some (body, rest''') =>
                  parseLContinueF fuel minPrec
                    (LExpr.lambda [] (some ty) body)
                    rest'''
              | none => none
          | none => none
      | FrontTok.op "{" :: _ => none
      | _ =>
          match parseLExprF fuel 1 rest with
          | some (body, rest') =>
              parseLContinueF fuel minPrec
                (LExpr.lambda [] none body) rest'
          | none => none
  | fuel + 1, minPrec, FrontTok.op "-" :: rest =>
      match parseLExprF fuel 14 rest with
      | some (e, rest') =>
          parseLContinueF fuel minPrec
            (LExpr.unary "-" e) rest'
      | none => none
  | fuel + 1, minPrec, FrontTok.op "!" :: rest =>
      match parseLExprF fuel 14 rest with
      | some (e, rest') =>
          parseLContinueF fuel minPrec
            (LExpr.unary "!" e) rest'
      | none => none
  | fuel + 1, minPrec, FrontTok.op "~" :: rest =>
      match parseLExprF fuel 14 rest with
      | some (e, rest') =>
          parseLContinueF fuel minPrec
            (LExpr.unary "~" e) rest'
      | none => none
  | fuel + 1, minPrec, FrontTok.op "&" :: rest =>
      match parseLExprF fuel 14 rest with
      | some (e, rest') =>
          parseLContinueF fuel minPrec
            (LExpr.unary "&" e) rest'
      | none => none
  | fuel + 1, minPrec, FrontTok.op "*" :: rest =>
      match parseLExprF fuel 14 rest with
      | some (e, rest') =>
          parseLContinueF fuel minPrec
            (LExpr.unary "*" e) rest'
      | none => none
  | fuel + 1, minPrec, toks =>
      match parseLPrimaryF fuel toks with
      | some (e, rest) =>
          parseLContinueF fuel minPrec e rest
      | none => none

def parseLContinueF : Nat → Nat → LExpr →
    List FrontTok → Option (LExpr × List FrontTok)
  | 0, _, left, toks => some (left, toks)
  | fuel + 1, minPrec, left, toks =>
      match toks with
      | FrontTok.op o :: rest =>
          if frontPrec o = 0 then some (left, toks)
          else if frontRightAssoc o then
            if frontPrec o < minPrec then
              some (left, toks)
            else
              match parseLExprF fuel
                  (frontPrec o - 1) rest with
              | some (rhs, rest') =>
                  parseLContinueF fuel minPrec
                    (LExpr.binary o left rhs) rest'
              | none => none
          else if frontPrec o ≤ minPrec then
            some (left, toks)
          else if o = "(" then
            match parseArgsLF fuel rest with
            | some (args, rest') =>
                parseLContinueF fuel minPrec
                  (LExpr.call left args) rest'
            | none => none
          else if o = "[" then
            match parseLExprF fuel 0 rest with
            | some (i, FrontTok.op "]" :: rest') =>
                parseLContinueF fuel minPrec
                  (LExpr.index left i) rest'
            | _ => none
          else if o = "." then
            match rest with
            | FrontTok.ident s :: rest' =>
                parseLContinueF fuel minPrec
                  (LExpr.member left s) rest'
            | FrontTok.intLit s "" :: rest' =>
                parseLContinueF fuel minPrec
                  (LExpr.member left s) rest'
            | _ => some (left, toks)
          else if o = "?" then
            parseLContinueF fuel minPrec
              (LExpr.propagate left) rest
          else
            match parseLExprF fuel (frontPrec o) rest with
            | some (rhs, rest') =>
                parseLContinueF fuel minPrec
                  (LExpr.binary o left rhs) rest'
            | none => none
      | _ => some (left, toks)

/-- Call argument list, after the opening `(`: full
    expressions of this layer separated by optional
    commas (the surface's optional comma match, so
    juxtaposed arguments and a trailing comma both
    parse), closed by `)`.  Fuel-bounded. -/
def parseArgsLF : Nat → List FrontTok →
    Option (List LExpr × List FrontTok)
  | 0, _ => none
  | _ + 1, FrontTok.op ")" :: rest => some ([], rest)
  | fuel + 1, toks =>
      match parseLExprF fuel 0 toks with
      | some (e, FrontTok.op "," :: rest) =>
          match parseArgsLF fuel rest with
          | some (args, rest') => some (e :: args, rest')
          | none => none
      | some (e, FrontTok.op ")" :: rest) =>
          some ([e], rest)
      | some (e, rest) =>
          match parseArgsLF fuel rest with
          | some (args, rest') => some (e :: args, rest')
          | none => none
      | none => none
end

/-- Equation: prefix unary. -/
theorem parseLExprF_unary {fuel minPrec : Nat}
    {u : String} {rest : List FrontTok}
    (hu : u = "-" ∨ u = "!" ∨ u = "~" ∨
        u = "&" ∨ u = "*") :
    parseLExprF (fuel + 1) minPrec
        (FrontTok.op u :: rest) =
      match parseLExprF fuel 14 rest with
      | some (e, rest') =>
          parseLContinueF fuel minPrec
            (LExpr.unary u e) rest'
      | none => none := by
  rcases hu with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Equation: a lambda head `|`. -/
theorem parseLExprF_lambda {fuel minPrec : Nat}
    {rest : List FrontTok} :
    parseLExprF (fuel + 1) minPrec
        (FrontTok.op "|" :: rest) =
      match parseLamParamsF fuel rest with
      | some (params, FrontTok.op "->" :: rest') =>
          match parseTyNameF fuel rest' with
          | some (ty, FrontTok.op "{" :: _) => none
          | some (ty, rest'') =>
              match parseLExprF fuel 1 rest'' with
              | some (body, rest''') =>
                  parseLContinueF fuel minPrec
                    (LExpr.lambda params (some ty) body)
                    rest'''
              | none => none
          | none => none
      | some (params, FrontTok.op "{" :: _) => none
      | some (params, rest') =>
          match parseLExprF fuel 1 rest' with
          | some (body, rest'') =>
              parseLContinueF fuel minPrec
                (LExpr.lambda params none body) rest''
          | none => none
      | none => none := rfl

/-- Equation: an empty-parameter lambda head `||`. -/
theorem parseLExprF_lambdaEmpty {fuel minPrec : Nat}
    {rest : List FrontTok} :
    parseLExprF (fuel + 1) minPrec
        (FrontTok.op "||" :: rest) =
      match rest with
      | FrontTok.op "->" :: rest' =>
          match parseTyNameF fuel rest' with
          | some (ty, FrontTok.op "{" :: _) => none
          | some (ty, rest'') =>
              match parseLExprF fuel 1 rest'' with
              | some (body, rest''') =>
                  parseLContinueF fuel minPrec
                    (LExpr.lambda [] (some ty) body)
                    rest'''
              | none => none
          | none => none
      | FrontTok.op "{" :: _ => none
      | _ =>
          match parseLExprF fuel 1 rest with
          | some (body, rest') =>
              parseLContinueF fuel minPrec
                (LExpr.lambda [] none body) rest'
          | none => none := rfl

/-- Equation: a non-prefix head goes through the
    primary, then the loop. -/
theorem parseLExprF_primary {fuel minPrec : Nat}
    {toks : List FrontTok}
    (h : ∀ (u : String) (rest : List FrontTok),
      u = "|" ∨ u = "||" ∨ u = "-" ∨ u = "!" ∨
        u = "~" ∨ u = "&" ∨ u = "*" →
      toks ≠ FrontTok.op u :: rest) :
    parseLExprF (fuel + 1) minPrec toks =
      match parseLPrimaryF fuel toks with
      | some (e, rest) =>
          parseLContinueF fuel minPrec e rest
      | none => none := by
  cases toks with
  | nil => rfl
  | cons t toks =>
      cases t with
      | op o =>
          by_cases ho : o = "|" ∨ o = "||" ∨ o = "-" ∨
              o = "!" ∨ o = "~" ∨ o = "&" ∨ o = "*"
          · exact absurd rfl (h o toks ho)
          · have h1 : o ≠ "|" :=
              fun hh => ho (Or.inl hh)
            have h2 : o ≠ "||" :=
              fun hh => ho (Or.inr (Or.inl hh))
            have h3 : o ≠ "-" :=
              fun hh => ho (Or.inr (Or.inr (Or.inl hh)))
            have h4 : o ≠ "!" :=
              fun hh => ho (Or.inr (Or.inr (Or.inr
                (Or.inl hh))))
            have h5 : o ≠ "~" :=
              fun hh => ho (Or.inr (Or.inr (Or.inr
                (Or.inr (Or.inl hh)))))
            have h6 : o ≠ "&" :=
              fun hh => ho (Or.inr (Or.inr (Or.inr
                (Or.inr (Or.inr (Or.inl hh))))))
            have h7 : o ≠ "*" :=
              fun hh => ho (Or.inr (Or.inr (Or.inr
                (Or.inr (Or.inr (Or.inr hh))))))
            simp [parseLExprF, h1, h2, h3, h4, h5, h6, h7]
      | _ => rfl

/-- Equation: the loop at an operator head. -/
theorem parseLContinueF_op (fuel minPrec : Nat)
    (left : LExpr) (o : String) (rest : List FrontTok) :
    parseLContinueF (fuel + 1) minPrec left
        (FrontTok.op o :: rest) =
      if frontPrec o = 0 then
        some (left, FrontTok.op o :: rest)
      else if frontRightAssoc o then
        if frontPrec o < minPrec then
          some (left, FrontTok.op o :: rest)
        else
          match parseLExprF fuel (frontPrec o - 1) rest with
          | some (rhs, rest') =>
              parseLContinueF fuel minPrec
                (LExpr.binary o left rhs) rest'
          | none => none
      else if frontPrec o ≤ minPrec then
        some (left, FrontTok.op o :: rest)
      else if o = "(" then
        match parseArgsLF fuel rest with
        | some (args, rest') =>
            parseLContinueF fuel minPrec
              (LExpr.call left args) rest'
        | none => none
      else if o = "[" then
        match parseLExprF fuel 0 rest with
        | some (i, FrontTok.op "]" :: rest') =>
            parseLContinueF fuel minPrec
              (LExpr.index left i) rest'
        | _ => none
      else if o = "." then
        match rest with
        | FrontTok.ident s :: rest' =>
            parseLContinueF fuel minPrec
              (LExpr.member left s) rest'
        | FrontTok.intLit s "" :: rest' =>
            parseLContinueF fuel minPrec
              (LExpr.member left s) rest'
        | _ => some (left, FrontTok.op o :: rest)
      else if o = "?" then
        parseLContinueF fuel minPrec
          (LExpr.propagate left) rest
      else
        match parseLExprF fuel (frontPrec o) rest with
        | some (rhs, rest') =>
            parseLContinueF fuel minPrec
              (LExpr.binary o left rhs) rest'
        | none => none := rfl

/-- A stopping loop step: the specification bundle for
    returning the input expression untouched, given the
    head is not consumable (or is a dot stop). -/
theorem lContinue_stop_spec {fuel minPrec : Nat}
    {left e : LExpr} {toks rest : List FrontTok}
    (hwf : LExprWF left)
    (h : some (left, toks) = some (e, rest))
    (hmax : toks.length < fuel →
      frontConsumable minPrec toks → DotStop toks) :
    rest.length ≤ toks.length ∧ TokRemainder rest toks ∧
    LExprWF e ∧
    (toks.length < fuel →
      frontConsumable minPrec rest → DotStop rest) := by
  injection h with h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  exact ⟨Nat.le_refl _, TokRemainder.suffix ⟨[], rfl⟩, hwf, hmax⟩

/-- Combining an advancing first stage with the loop:
    the expression specification at `fuel + 1` from the
    loop specification at `fuel`. -/
theorem lExpr_of_continue {fuel minPrec : Nat}
    {toks rest₁ rest : List FrontTok} {e : LExpr}
    (hlen₁ : rest₁.length < toks.length)
    (hsuf₁ : TokRemainder rest₁ toks)
    (hcont : rest.length ≤ rest₁.length ∧
      TokRemainder rest rest₁ ∧ LExprWF e ∧
      (rest₁.length < fuel →
        frontConsumable minPrec rest → DotStop rest)) :
    rest.length < toks.length ∧ TokRemainder rest toks ∧
    LExprWF e ∧
    (toks.length < fuel + 1 →
      frontConsumable minPrec rest → DotStop rest) := by
  obtain ⟨hlen₂, hsuf₂, hwf, hmax⟩ := hcont
  exact ⟨by omega, hsuf₂.trans hsuf₁, hwf,
    fun hfuel hcons => hmax (by omega) hcons⟩

/-- Combining a consuming loop step with the remaining
    loop: the loop specification at `fuel + 1` from the
    loop specification at `fuel`. -/
theorem lContinue_of_step {fuel minPrec : Nat}
    {toks rest₁ rest : List FrontTok} {e : LExpr}
    (hlen₁ : rest₁.length < toks.length)
    (hsuf₁ : TokRemainder rest₁ toks)
    (hcont : rest.length ≤ rest₁.length ∧
      TokRemainder rest rest₁ ∧ LExprWF e ∧
      (rest₁.length < fuel →
        frontConsumable minPrec rest → DotStop rest)) :
    rest.length ≤ toks.length ∧ TokRemainder rest toks ∧
    LExprWF e ∧
    (toks.length < fuel + 1 →
      frontConsumable minPrec rest → DotStop rest) := by
  obtain ⟨hlen₂, hsuf₂, hwf, hmax⟩ := hcont
  exact ⟨by omega, hsuf₂.trans hsuf₁, hwf,
    fun hfuel hcons => hmax (by omega) hcons⟩

/-- Progress, well-formedness and maximality for the
    expression parser, the loop and the argument list
    at once, by fuel induction. -/
theorem parseL_aux : ∀ fuel : Nat,
    (∀ (minPrec : Nat) (toks : List FrontTok)
        (e : LExpr) (rest : List FrontTok),
      parseLExprF fuel minPrec toks = some (e, rest) →
      rest.length < toks.length ∧ TokRemainder rest toks ∧
        LExprWF e ∧
        (toks.length < fuel →
          frontConsumable minPrec rest → DotStop rest)) ∧
    (∀ (minPrec : Nat) (left : LExpr)
        (toks : List FrontTok) (e : LExpr)
        (rest : List FrontTok),
      LExprWF left →
      parseLContinueF fuel minPrec left toks =
        some (e, rest) →
      rest.length ≤ toks.length ∧ TokRemainder rest toks ∧
        LExprWF e ∧
        (toks.length < fuel →
          frontConsumable minPrec rest → DotStop rest)) ∧
    (∀ (toks : List FrontTok) (args : List LExpr)
        (rest : List FrontTok),
      parseArgsLF fuel toks = some (args, rest) →
      rest.length < toks.length ∧ TokRemainder rest toks ∧
        ∀ a ∈ args, LExprWF a) := by
  intro fuel
  induction fuel with
  | zero =>
      refine ⟨fun minPrec toks e rest h => ?_,
        fun minPrec left toks e rest hwf h => ?_,
        fun toks args rest h => ?_⟩
      · cases h
      · exact lContinue_stop_spec hwf h
          (fun hfuel =>
            absurd hfuel (Nat.not_lt_zero _))
      · simp [parseArgsLF] at h
  | succ fuel ih =>
      obtain ⟨ihExpr, ihCont, ihArgs⟩ := ih
      refine ⟨?_, ?_, ?_⟩
      · intro minPrec toks e rest h
        by_cases hhead : ∃ (u : String)
            (rest₀ : List FrontTok),
            (u = "|" ∨ u = "||" ∨ u = "-" ∨ u = "!" ∨
              u = "~" ∨ u = "&" ∨ u = "*") ∧
            toks = FrontTok.op u :: rest₀
        · obtain ⟨u, rest₀, hu, rfl⟩ := hhead
          rcases hu with rfl | rfl | hu | hu | hu | hu | hu
          · rw [parseLExprF_lambda] at h
            cases hParams :
                parseLamParamsF fuel rest₀ with
            | none => simp [hParams] at h
            | some p =>
                obtain ⟨params, rest₁⟩ := p
                obtain ⟨hlenP, hsufP⟩ :=
                  parseLamParamsF_progress hParams
                cases rest₁ with
                | nil =>
                    simp only [hParams] at h
                    cases hBody :
                        parseLExprF fuel 1 [] with
                    | none => simp [hBody] at h
                    | some q =>
                        obtain ⟨body, rest₂⟩ := q
                        obtain ⟨hlenB, -, -, -⟩ :=
                          ihExpr 1 [] body rest₂ hBody
                        simp at hlenB
                | cons t₁ rest₂ =>
                    by_cases ht₁ : t₁ = FrontTok.op "->"
                    · subst ht₁
                      simp only [hParams] at h
                      cases hTy :
                          parseTyNameF fuel rest₂ with
                      | none => simp [hTy] at h
                      | some q =>
                          obtain ⟨ty, rest₃⟩ := q
                          obtain ⟨hlenT, hsufT⟩ :=
                            parseTyNameF_progress hTy
                          cases rest₃ with
                          | nil =>
                              simp only [hTy] at h
                              cases hBody :
                                  parseLExprF fuel 1 [] with
                              | none => simp [hBody] at h
                              | some r =>
                                  obtain ⟨body, rest₄⟩ := r
                                  obtain ⟨hlenB, -, -, -⟩ :=
                                    ihExpr 1 [] body rest₄
                                      hBody
                                  simp at hlenB
                          | cons t₂ rest₄ =>
                              by_cases ht₂ :
                                  t₂ = FrontTok.op "{"
                              · subst ht₂
                                simp [hTy] at h
                              · have hmatch :
                                    (match some
                                        (ty, t₂ :: rest₄) with
                                    | some (ty,
                                        FrontTok.op "{" ::
                                          _) => none
                                    | some (ty, rest'') =>
                                        match parseLExprF
                                            fuel 1 rest'' with
                                        | some (body,
                                            rest''') =>
                                            parseLContinueF
                                              fuel minPrec
                                              (LExpr.lambda
                                                params
                                                (some ty) body)
                                              rest'''
                                        | none => none
                                    | none => none) =
                                      match parseLExprF
                                          fuel 1
                                          (t₂ :: rest₄) with
                                      | some (body,
                                          rest''') =>
                                          parseLContinueF
                                            fuel minPrec
                                            (LExpr.lambda
                                              params (some ty)
                                              body) rest'''
                                      | none => none := by
                                  cases t₂ <;> simp [ht₂]
                                simp only [hTy] at h
                                rw [hmatch] at h
                                cases hBody : parseLExprF
                                    fuel 1 (t₂ :: rest₄) with
                                | none => simp [hBody] at h
                                | some r =>
                                    obtain ⟨body, rest₅⟩ := r
                                    simp only [hBody] at h
                                    obtain ⟨hlenB, hsufB,
                                        hwfB, -⟩ :=
                                      ihExpr 1 _ body rest₅
                                        hBody
                                    exact lExpr_of_continue
                                      (by simp at hlenP hlenT hlenB ⊢; omega)
                                      ((hsufB.trans hsufT).trans
                                        hsufP.tail |>.cons)
                                      (ihCont minPrec _ rest₅
                                        e rest
                                        (LExprWF.lambda hwfB)
                                        h)
                    · by_cases ht₂ : t₁ = FrontTok.op "{"
                      · subst ht₂
                        simp [hParams] at h
                      · have hmatch :
                            (match some
                                (params, t₁ :: rest₂) with
                            | some (params,
                                FrontTok.op "->" ::
                                  rest') =>
                                match parseTyNameF fuel
                                    rest' with
                                | some (ty,
                                    FrontTok.op "{" ::
                                      _) => none
                                | some (ty, rest'') =>
                                    match parseLExprF fuel
                                        1 rest'' with
                                    | some (body,
                                        rest''') =>
                                        parseLContinueF fuel
                                          minPrec
                                          (LExpr.lambda params
                                            (some ty) body)
                                          rest'''
                                    | none => none
                                | none => none
                            | some (params,
                                FrontTok.op "{" :: _) =>
                                none
                            | some (params, rest') =>
                                match parseLExprF fuel 1
                                    rest' with
                                | some (body, rest'') =>
                                    parseLContinueF fuel
                                      minPrec
                                      (LExpr.lambda params
                                        none body) rest''
                                | none => none
                            | none => none) =
                              match parseLExprF fuel 1
                                  (t₁ :: rest₂) with
                              | some (body, rest'') =>
                                  parseLContinueF fuel
                                    minPrec
                                    (LExpr.lambda params
                                      none body) rest''
                              | none => none := by
                          cases t₁ <;> simp [ht₁, ht₂]
                        simp only [hParams] at h
                        rw [hmatch] at h
                        cases hBody : parseLExprF fuel 1
                            (t₁ :: rest₂) with
                        | none => simp [hBody] at h
                        | some q =>
                            obtain ⟨body, rest₃⟩ := q
                            simp only [hBody] at h
                            obtain ⟨hlenB, hsufB, hwfB, -⟩ :=
                              ihExpr 1 _ body rest₃ hBody
                            exact lExpr_of_continue
                              (by simp at hlenP hlenB ⊢; omega)
                              (hsufB.trans hsufP.cons)
                              (ihCont minPrec _ rest₃ e rest
                                (LExprWF.lambda hwfB) h)
          · rw [parseLExprF_lambdaEmpty] at h
            cases rest₀ with
            | nil =>
                simp only [] at h
                cases hBody : parseLExprF fuel 1 [] with
                | none => simp [hBody] at h
                | some q =>
                    obtain ⟨body, rest₁⟩ := q
                    obtain ⟨hlenB, -, -, -⟩ :=
                      ihExpr 1 [] body rest₁ hBody
                    simp at hlenB
            | cons t₁ rest₁ =>
                by_cases ht₁ : t₁ = FrontTok.op "->"
                · subst ht₁
                  simp only [] at h
                  cases hTy : parseTyNameF fuel rest₁ with
                  | none => simp [hTy] at h
                  | some q =>
                      obtain ⟨ty, rest₂⟩ := q
                      obtain ⟨hlenT, hsufT⟩ :=
                        parseTyNameF_progress hTy
                      cases rest₂ with
                      | nil =>
                          simp only [hTy] at h
                          cases hBody :
                              parseLExprF fuel 1 [] with
                          | none => simp [hBody] at h
                          | some r =>
                              obtain ⟨body, rest₃⟩ := r
                              obtain ⟨hlenB, -, -, -⟩ :=
                                ihExpr 1 [] body rest₃ hBody
                              simp at hlenB
                      | cons t₂ rest₃ =>
                          by_cases ht₂ :
                              t₂ = FrontTok.op "{"
                          · subst ht₂
                            simp [hTy] at h
                          · have hmatch :
                                (match some
                                    (ty, t₂ :: rest₃) with
                                | some (ty,
                                    FrontTok.op "{" ::
                                      _) => none
                                | some (ty, rest'') =>
                                    match parseLExprF fuel
                                        1 rest'' with
                                    | some (body,
                                        rest''') =>
                                        parseLContinueF fuel
                                          minPrec
                                          (LExpr.lambda []
                                            (some ty) body)
                                          rest'''
                                    | none => none
                                | none => none) =
                                  match parseLExprF fuel 1
                                      (t₂ :: rest₃) with
                                  | some (body, rest''') =>
                                      parseLContinueF fuel
                                        minPrec
                                        (LExpr.lambda []
                                          (some ty) body)
                                        rest'''
                                  | none => none := by
                              cases t₂ <;> simp [ht₂]
                            simp only [hTy] at h
                            rw [hmatch] at h
                            cases hBody : parseLExprF fuel 1
                                (t₂ :: rest₃) with
                            | none => simp [hBody] at h
                            | some r =>
                                obtain ⟨body, rest₄⟩ := r
                                simp only [hBody] at h
                                obtain ⟨hlenB, hsufB,
                                    hwfB, -⟩ :=
                                  ihExpr 1 _ body rest₄ hBody
                                exact lExpr_of_continue
                                  (by simp at hlenT hlenB ⊢; omega)
                                  ((hsufB.trans hsufT).cons.cons)
                                  (ihCont minPrec _ rest₄ e
                                    rest
                                    (LExprWF.lambda hwfB) h)
                · by_cases ht₂ : t₁ = FrontTok.op "{"
                  · subst ht₂
                    simp at h
                  · have hmatch :
                        (match t₁ :: rest₁ with
                        | FrontTok.op "->" :: rest' =>
                            match parseTyNameF fuel rest' with
                            | some (ty,
                                FrontTok.op "{" :: _) =>
                                none
                            | some (ty, rest'') =>
                                match parseLExprF fuel 1
                                    rest'' with
                                | some (body, rest''') =>
                                    parseLContinueF fuel
                                      minPrec
                                      (LExpr.lambda []
                                        (some ty) body)
                                      rest'''
                                | none => none
                            | none => none
                        | FrontTok.op "{" :: _ => none
                        | _ =>
                            match parseLExprF fuel 1
                                (t₁ :: rest₁) with
                            | some (body, rest') =>
                                parseLContinueF fuel minPrec
                                  (LExpr.lambda [] none
                                    body) rest'
                            | none => none) =
                          match parseLExprF fuel 1
                              (t₁ :: rest₁) with
                          | some (body, rest') =>
                              parseLContinueF fuel minPrec
                                (LExpr.lambda [] none body)
                                rest'
                          | none => none := by
                      cases t₁ <;> simp [ht₁, ht₂]
                    rw [hmatch] at h
                    cases hBody : parseLExprF fuel 1
                        (t₁ :: rest₁) with
                    | none => simp [hBody] at h
                    | some q =>
                        obtain ⟨body, rest₂⟩ := q
                        simp only [hBody] at h
                        obtain ⟨hlenB, hsufB, hwfB, -⟩ :=
                          ihExpr 1 _ body rest₂ hBody
                        exact lExpr_of_continue
                          (by simp at hlenB ⊢; omega)
                          hsufB.cons
                          (ihCont minPrec _ rest₂ e rest
                            (LExprWF.lambda hwfB) h)
          · have hu' : u = "-" ∨ u = "!" ∨ u = "~" ∨
                u = "&" ∨ u = "*" :=
              Or.inl hu
            rw [parseLExprF_unary hu'] at h
            cases hInner : parseLExprF fuel 14 rest₀ with
            | none => simp [hInner] at h
            | some p =>
                obtain ⟨e₁, rest₁⟩ := p
                simp only [hInner] at h
                obtain ⟨hlen₁, hsuf₁, hwf₁, -⟩ :=
                  ihExpr 14 rest₀ e₁ rest₁ hInner
                exact lExpr_of_continue
                  (by simp at hlen₁ ⊢; omega) hsuf₁.cons
                  (ihCont minPrec _ rest₁ e rest
                    (LExprWF.unary hu' hwf₁) h)
          · have hu' : u = "-" ∨ u = "!" ∨ u = "~" ∨
                u = "&" ∨ u = "*" :=
              Or.inr (Or.inl hu)
            rw [parseLExprF_unary hu'] at h
            cases hInner : parseLExprF fuel 14 rest₀ with
            | none => simp [hInner] at h
            | some p =>
                obtain ⟨e₁, rest₁⟩ := p
                simp only [hInner] at h
                obtain ⟨hlen₁, hsuf₁, hwf₁, -⟩ :=
                  ihExpr 14 rest₀ e₁ rest₁ hInner
                exact lExpr_of_continue
                  (by simp at hlen₁ ⊢; omega) hsuf₁.cons
                  (ihCont minPrec _ rest₁ e rest
                    (LExprWF.unary hu' hwf₁) h)
          · have hu' : u = "-" ∨ u = "!" ∨ u = "~" ∨
                u = "&" ∨ u = "*" :=
              Or.inr (Or.inr (Or.inl hu))
            rw [parseLExprF_unary hu'] at h
            cases hInner : parseLExprF fuel 14 rest₀ with
            | none => simp [hInner] at h
            | some p =>
                obtain ⟨e₁, rest₁⟩ := p
                simp only [hInner] at h
                obtain ⟨hlen₁, hsuf₁, hwf₁, -⟩ :=
                  ihExpr 14 rest₀ e₁ rest₁ hInner
                exact lExpr_of_continue
                  (by simp at hlen₁ ⊢; omega) hsuf₁.cons
                  (ihCont minPrec _ rest₁ e rest
                    (LExprWF.unary hu' hwf₁) h)
          · have hu' : u = "-" ∨ u = "!" ∨ u = "~" ∨
                u = "&" ∨ u = "*" :=
              Or.inr (Or.inr (Or.inr (Or.inl hu)))
            rw [parseLExprF_unary hu'] at h
            cases hInner : parseLExprF fuel 14 rest₀ with
            | none => simp [hInner] at h
            | some p =>
                obtain ⟨e₁, rest₁⟩ := p
                simp only [hInner] at h
                obtain ⟨hlen₁, hsuf₁, hwf₁, -⟩ :=
                  ihExpr 14 rest₀ e₁ rest₁ hInner
                exact lExpr_of_continue
                  (by simp at hlen₁ ⊢; omega) hsuf₁.cons
                  (ihCont minPrec _ rest₁ e rest
                    (LExprWF.unary hu' hwf₁) h)
          · have hu' : u = "-" ∨ u = "!" ∨ u = "~" ∨
                u = "&" ∨ u = "*" :=
              Or.inr (Or.inr (Or.inr (Or.inr hu)))
            rw [parseLExprF_unary hu'] at h
            cases hInner : parseLExprF fuel 14 rest₀ with
            | none => simp [hInner] at h
            | some p =>
                obtain ⟨e₁, rest₁⟩ := p
                simp only [hInner] at h
                obtain ⟨hlen₁, hsuf₁, hwf₁, -⟩ :=
                  ihExpr 14 rest₀ e₁ rest₁ hInner
                exact lExpr_of_continue
                  (by simp at hlen₁ ⊢; omega) hsuf₁.cons
                  (ihCont minPrec _ rest₁ e rest
                    (LExprWF.unary hu' hwf₁) h)
        · rw [parseLExprF_primary
            (fun u rest₀ hu hcon =>
              hhead ⟨u, rest₀, hu, hcon⟩)] at h
          cases hPrim : parseLPrimaryF fuel toks with
          | none => simp [hPrim] at h
          | some p =>
              obtain ⟨e₀, rest₁⟩ := p
              simp only [hPrim] at h
              obtain ⟨hlen₁, hsuf₁, hwf₁⟩ :=
                parseLPrimaryF_spec hPrim
              exact lExpr_of_continue hlen₁ hsuf₁
                (ihCont minPrec _ rest₁ e rest hwf₁ h)
      · intro minPrec left toks e rest hwf h
        cases toks with
        | nil =>
            exact lContinue_stop_spec hwf h
              (fun _ hcons => by cases hcons)
        | cons t toks =>
            cases t with
            | op o =>
                rw [parseLContinueF_op] at h
                by_cases hprec : frontPrec o = 0
                · rw [if_pos hprec] at h
                  exact lContinue_stop_spec hwf h
                    (fun _ hcons => by
                      obtain ⟨hprec', -⟩ := hcons
                      exact absurd hprec hprec')
                · rw [if_neg hprec] at h
                  by_cases hra : frontRightAssoc o = true
                  · rw [if_pos hra] at h
                    by_cases hlt : frontPrec o < minPrec
                    · rw [if_pos hlt] at h
                      exact lContinue_stop_spec hwf h
                        (fun _ hcons => by
                          obtain ⟨-, hcase⟩ := hcons
                          rcases hcase with
                            ⟨-, hle⟩ | ⟨hra', -⟩
                          · omega
                          · rw [hra] at hra'
                            cases hra')
                    · rw [if_neg hlt] at h
                      cases hRhs : parseLExprF fuel
                          (frontPrec o - 1) toks with
                      | none => simp [hRhs] at h
                      | some p =>
                          obtain ⟨rhs, rest₁⟩ := p
                          simp only [hRhs] at h
                          obtain ⟨hlen₁, hsuf₁, hwf₁, -⟩ :=
                            ihExpr _ toks rhs rest₁ hRhs
                          have hwf' : LExprWF
                              (LExpr.binary o left rhs) :=
                            LExprWF.binary hprec
                              (isPostfixOp_eq_false_of_rightAssoc
                                hra) hwf hwf₁
                          exact lContinue_of_step
                            (by simp at hlen₁ ⊢; omega)
                            hsuf₁.cons
                            (ihCont minPrec _ rest₁ e rest
                              hwf' h)
                  · rw [if_neg hra] at h
                    by_cases hle : frontPrec o ≤ minPrec
                    · rw [if_pos hle] at h
                      exact lContinue_stop_spec hwf h
                        (fun _ hcons => by
                          obtain ⟨-, hcase⟩ := hcons
                          rcases hcase with
                            ⟨hra', -⟩ | ⟨-, hlt⟩
                          · exact absurd hra' hra
                          · omega)
                    · rw [if_neg hle] at h
                      by_cases ho1 : o = "("
                      · subst ho1
                        rw [if_pos rfl] at h
                        cases hArgs :
                            parseArgsLF fuel toks with
                        | none => simp [hArgs] at h
                        | some q =>
                            obtain ⟨args, rest₁⟩ := q
                            simp only [hArgs] at h
                            obtain ⟨hlen₁, hsuf₁, hwfArgs⟩ :=
                              ihArgs toks args rest₁ hArgs
                            exact lContinue_of_step
                              (by simp at hlen₁ ⊢; omega)
                              hsuf₁.cons
                              (ihCont minPrec _ rest₁ e
                                rest
                                (LExprWF.call hwf hwfArgs)
                                h)
                      · rw [if_neg ho1] at h
                        by_cases ho2 : o = "["
                        · subst ho2
                          rw [if_pos rfl] at h
                          cases hExpr : parseLExprF fuel 0
                              toks with
                          | none => simp [hExpr] at h
                          | some p =>
                              obtain ⟨i, rest₁⟩ := p
                              obtain ⟨hlen₁, hsuf₁,
                                  hwf₁, -⟩ :=
                                ihExpr 0 toks i rest₁ hExpr
                              cases rest₁ with
                              | nil => simp [hExpr] at h
                              | cons t₁ rest₁ =>
                                  by_cases ht₁ :
                                      t₁ = FrontTok.op "]"
                                  · subst ht₁
                                    simp only [hExpr] at h
                                    exact lContinue_of_step
                                      (by simp at hlen₁ ⊢; omega)
                                      hsuf₁.tail.cons
                                      (ihCont minPrec _
                                        rest₁ e rest
                                        (LExprWF.index hwf
                                          hwf₁) h)
                                  · have hnone :
                                        (match some
                                            (i, t₁ :: rest₁)
                                          with
                                        | some (i,
                                            FrontTok.op "]" ::
                                              rest') =>
                                            parseLContinueF
                                              fuel minPrec
                                              (LExpr.index
                                                left i)
                                              rest'
                                        | _ => none) =
                                          none := by
                                      cases t₁ <;>
                                        simp [ht₁]
                                    simp only [hExpr] at h
                                    rw [hnone] at h
                                    cases h
                        · rw [if_neg ho2] at h
                          by_cases ho3 : o = "."
                          · subst ho3
                            rw [if_pos rfl] at h
                            cases toks with
                            | nil =>
                                exact lContinue_stop_spec
                                  hwf h (fun _ _ => by
                                    simp [DotStop])
                            | cons t₁ toks₁ =>
                                cases t₁ with
                                | ident s =>
                                    change parseLContinueF
                                        fuel minPrec
                                        (LExpr.member left s)
                                        toks₁ =
                                      some (e, rest) at h
                                    exact lContinue_of_step
                                      (by simp; omega)
                                      (TokRemainder.suffix
                                        ⟨[FrontTok.op ".",
                                          FrontTok.ident s],
                                          rfl⟩)
                                      (ihCont minPrec _
                                        toks₁ e rest
                                        (LExprWF.member s
                                          hwf) h)
                                | intLit s sfx =>
                                    by_cases hsfx :
                                        sfx = ""
                                    · subst hsfx
                                      change
                                        parseLContinueF
                                          fuel minPrec
                                          (LExpr.member
                                            left s)
                                          toks₁ =
                                        some (e, rest) at h
                                      exact lContinue_of_step
                                        (by simp; omega)
                                        (TokRemainder.suffix
                                          ⟨[FrontTok.op ".",
                                            FrontTok.intLit
                                              s ""], rfl⟩)
                                        (ihCont minPrec _
                                          toks₁ e rest
                                          (LExprWF.member s
                                            hwf) h)
                                    · simp [hsfx] at h
                                      obtain ⟨rfl, rfl⟩ := h
                                      exact ⟨Nat.le_refl _,
                                        TokRemainder.suffix ⟨[], rfl⟩, hwf,
                                        fun _ _ => by
                                          simp [DotStop,
                                            hsfx]⟩
                                | _ =>
                                    exact
                                      lContinue_stop_spec
                                        hwf h (fun _ _ => by
                                          simp [DotStop])
                          · rw [if_neg ho3] at h
                            by_cases ho4 : o = "?"
                            · subst ho4
                              rw [if_pos rfl] at h
                              exact lContinue_of_step
                                (by simp)
                                (TokRemainder.suffix ⟨[FrontTok.op "?"], rfl⟩)
                                (ihCont minPrec _ toks e
                                  rest
                                  (LExprWF.propagate hwf)
                                  h)
                            · rw [if_neg ho4] at h
                              cases hRhs : parseLExprF
                                  fuel (frontPrec o)
                                  toks with
                              | none => simp [hRhs] at h
                              | some p =>
                                  obtain ⟨rhs, rest₁⟩ := p
                                  simp only [hRhs] at h
                                  obtain ⟨hlen₁, hsuf₁,
                                      hwf₁, -⟩ :=
                                    ihExpr _ toks rhs
                                      rest₁ hRhs
                                  have hwf' : LExprWF
                                      (LExpr.binary o
                                        left rhs) :=
                                    LExprWF.binary hprec
                                      (isPostfixOp_eq_false
                                        ho1 ho2 ho3 ho4)
                                      hwf hwf₁
                                  exact lContinue_of_step
                                    (by simp at hlen₁ ⊢; omega)
                                    hsuf₁.cons
                                    (ihCont minPrec _ rest₁ e
                                      rest hwf' h)
            | _ =>
                exact lContinue_stop_spec hwf h
                  (fun _ hcons => by cases hcons)
      · intro toks args rest h
        cases toks with
        | nil =>
            have heq : parseArgsLF (fuel + 1) [] =
                match parseLExprF fuel 0 [] with
                | some (e, FrontTok.op "," :: rest) =>
                    match parseArgsLF fuel rest with
                    | some (args, rest') =>
                        some (e :: args, rest')
                    | none => none
                | some (e, FrontTok.op ")" :: rest) =>
                    some ([e], rest)
                | some (e, rest) =>
                    match parseArgsLF fuel rest with
                    | some (args, rest') =>
                        some (e :: args, rest')
                    | none => none
                | none => none := rfl
            rw [heq] at h
            cases hExpr : parseLExprF fuel 0 [] with
            | none => simp [hExpr] at h
            | some p =>
                obtain ⟨e₀, rest₁⟩ := p
                obtain ⟨hlen, -, -, -⟩ :=
                  ihExpr 0 [] e₀ rest₁ hExpr
                simp at hlen
        | cons t toks =>
            by_cases ht : t = FrontTok.op ")"
            · subst ht
              simp only [parseArgsLF] at h
              injection h with h
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
              exact ⟨by simp, TokRemainder.suffix ⟨[_], rfl⟩,
                fun a ha => by cases ha⟩
            · have heq : parseArgsLF (fuel + 1)
                  (t :: toks) =
                  match parseLExprF fuel 0 (t :: toks) with
                  | some (e, FrontTok.op "," :: rest) =>
                      match parseArgsLF fuel rest with
                      | some (args, rest') =>
                          some (e :: args, rest')
                      | none => none
                  | some (e, FrontTok.op ")" :: rest) =>
                      some ([e], rest)
                  | some (e, rest) =>
                      match parseArgsLF fuel rest with
                      | some (args, rest') =>
                          some (e :: args, rest')
                      | none => none
                  | none => none := by
                cases t <;> simp [parseArgsLF, ht]
              rw [heq] at h
              cases hExpr : parseLExprF fuel 0
                  (t :: toks) with
              | none => simp [hExpr] at h
              | some p =>
                  obtain ⟨e₀, rest₁⟩ := p
                  obtain ⟨hlen₁, hsuf₁, hwf₀, -⟩ :=
                    ihExpr 0 _ e₀ rest₁ hExpr
                  cases rest₁ with
                  | nil =>
                      simp only [hExpr] at h
                      cases hArgs : parseArgsLF fuel [] with
                      | none => simp [hArgs] at h
                      | some q =>
                          obtain ⟨args₁, rest₂⟩ := q
                          obtain ⟨hlen₂, -, -⟩ :=
                            ihArgs [] args₁ rest₂ hArgs
                          simp at hlen₂
                  | cons t₁ rest₂ =>
                      by_cases ht₁ : t₁ = FrontTok.op ","
                      · subst ht₁
                        simp only [hExpr] at h
                        cases hArgs :
                            parseArgsLF fuel rest₂ with
                        | none => simp [hArgs] at h
                        | some q =>
                            obtain ⟨args₁, rest₃⟩ := q
                            simp only [hArgs] at h
                            injection h with h
                            obtain ⟨rfl, rfl⟩ :=
                              Prod.mk.inj h
                            obtain ⟨hlen₂, hsuf₂, hwfArgs⟩ :=
                              ihArgs rest₂ args₁ rest₃
                                hArgs
                            exact ⟨by simp at hlen₁ hlen₂ ⊢; omega,
                              hsuf₂.trans hsuf₁.tail,
                              fun a ha => by
                                cases ha with
                                | head => exact hwf₀
                                | tail _ ha =>
                                    exact hwfArgs a ha⟩
                      · by_cases ht₂ :
                            t₁ = FrontTok.op ")"
                        · subst ht₂
                          simp only [hExpr] at h
                          injection h with h
                          obtain ⟨rfl, rfl⟩ :=
                            Prod.mk.inj h
                          exact ⟨by simp at hlen₁ ⊢; omega,
                            hsuf₁.tail,
                            fun a ha => by
                              cases ha with
                              | head => exact hwf₀
                              | tail _ ha => cases ha⟩
                        · have hmatch :
                              (match some
                                  (e₀, t₁ :: rest₂) with
                              | some (e,
                                  FrontTok.op "," ::
                                    rest) =>
                                  match parseArgsLF fuel
                                      rest with
                                  | some (args, rest') =>
                                      some (e :: args,
                                        rest')
                                  | none => none
                              | some (e,
                                  FrontTok.op ")" ::
                                    rest) =>
                                  some ([e], rest)
                              | some (e, rest) =>
                                  match parseArgsLF fuel
                                      rest with
                                  | some (args, rest') =>
                                      some (e :: args,
                                        rest')
                                  | none => none
                              | none => none) =
                                match parseArgsLF fuel
                                    (t₁ :: rest₂) with
                                | some (args, rest') =>
                                    some (e₀ :: args, rest')
                                | none => none := by
                            cases t₁ <;> simp [ht₁, ht₂]
                          simp only [hExpr] at h
                          rw [hmatch] at h
                          cases hArgs : parseArgsLF fuel
                              (t₁ :: rest₂) with
                          | none => simp [hArgs] at h
                          | some q =>
                              obtain ⟨args₁, rest₃⟩ := q
                              simp only [hArgs] at h
                              injection h with h
                              obtain ⟨rfl, rfl⟩ :=
                                Prod.mk.inj h
                              obtain ⟨hlen₂, hsuf₂,
                                  hwfArgs⟩ :=
                                ihArgs _ args₁ rest₃ hArgs
                              exact ⟨by simp at hlen₁ hlen₂ ⊢; omega,
                                hsuf₂.trans hsuf₁,
                                fun a ha => by
                                  cases ha with
                                  | head => exact hwf₀
                                  | tail _ ha =>
                                      exact hwfArgs a ha⟩

/-- A successful lambda/generics expression parse
    strictly advances and leaves a remainder that is
    a suffix or a split-`>>` suffix of the input. -/
theorem parseLExprF_progress {fuel minPrec : Nat}
    {toks : List FrontTok} {e : LExpr}
    {rest : List FrontTok}
    (h : parseLExprF fuel minPrec toks = some (e, rest)) :
    rest.length < toks.length ∧ TokRemainder rest toks :=
  let hspec := (parseL_aux fuel).1 minPrec toks e rest h
  ⟨hspec.1, hspec.2.1⟩

/-- The loop never goes backwards. -/
theorem parseLContinueF_progress {fuel minPrec : Nat}
    {left e : LExpr} {toks rest : List FrontTok}
    (hwf : LExprWF left)
    (h : parseLContinueF fuel minPrec left toks =
      some (e, rest)) :
    rest.length ≤ toks.length ∧ TokRemainder rest toks :=
  let hspec :=
    (parseL_aux fuel).2.1 minPrec left toks e rest hwf h
  ⟨hspec.1, hspec.2.1⟩

/-- Every tree the lambda/generics parser produces is
    well-formed: binary nodes never carry a postfix
    operator, unary nodes carry one of the five prefix
    operators, generic names carry a non-empty path
    and at least one type argument, and lambda bodies
    and call arguments are well-formed recursively. -/
theorem parseLExprF_wf {fuel minPrec : Nat}
    {toks : List FrontTok} {e : LExpr}
    {rest : List FrontTok}
    (h : parseLExprF fuel minPrec toks = some (e, rest)) :
    LExprWF e :=
  ((parseL_aux fuel).1 minPrec toks e rest h).2.2.1

/-- The loop preserves well-formedness. -/
theorem parseLContinueF_wf {fuel minPrec : Nat}
    {left e : LExpr} {toks rest : List FrontTok}
    (hwf : LExprWF left)
    (h : parseLContinueF fuel minPrec left toks =
      some (e, rest)) :
    LExprWF e :=
  ((parseL_aux fuel).2.1 minPrec left toks e rest hwf
    h).2.2.1

/-- Maximality: with fuel exceeding the token count, a
    successful parse stops only where the head operator
    is not consumable at the minimum precedence, or at
    a dot with no field. -/
theorem parseLExprF_maximal {fuel minPrec : Nat}
    {toks : List FrontTok} {e : LExpr}
    {rest : List FrontTok}
    (hfuel : toks.length < fuel)
    (h : parseLExprF fuel minPrec toks = some (e, rest)) :
    frontConsumable minPrec rest → DotStop rest :=
  ((parseL_aux fuel).1 minPrec toks e rest h).2.2.2
    hfuel

/-- Maximality for the loop itself. -/
theorem parseLContinueF_maximal {fuel minPrec : Nat}
    {left e : LExpr} {toks rest : List FrontTok}
    (hwf : LExprWF left)
    (hfuel : toks.length < fuel)
    (h : parseLContinueF fuel minPrec left toks =
      some (e, rest)) :
    frontConsumable minPrec rest → DotStop rest :=
  ((parseL_aux fuel).2.1 minPrec left toks e rest hwf
    h).2.2.2 hfuel

/-- At minimum precedence at most 14, a successful
    parse with fuel exceeding the token count never
    stops in front of `?`, `.name` or `.0`: the postfix
    chain is maximal in this layer too. -/
theorem parseLExprF_not_startsSimplePostfix
    {fuel minPrec : Nat} {toks : List FrontTok}
    {e : LExpr} {rest : List FrontTok}
    (hmin : minPrec ≤ 14)
    (hfuel : toks.length < fuel)
    (h : parseLExprF fuel minPrec toks = some (e, rest)) :
    ¬ StartsSimplePostfix rest :=
  fun hstart =>
    ParserPrefixRef.dotStop_not_startsSimplePostfix
      (parseLExprF_maximal hfuel h
        (ParserPrefixRef.frontConsumable_of_startsSimplePostfix
          hmin hstart)) hstart

/-- Shape: a typed parameter and a greedy body:
    `|x: int| x * 2` is a lambda whose body is the
    product, for every parameter name. -/
theorem parseLExprF_lambda_typed (x : String) :
    parseLExprF 40 0
        [FrontTok.op "|", FrontTok.ident x,
          FrontTok.op ":", FrontTok.keyword "int",
          FrontTok.op "|", FrontTok.ident x,
          FrontTok.op "*", FrontTok.intLit "2" ""] =
      some (LExpr.lambda
        [⟨x, some (TyName.named ["int"] [])⟩] none
        (LExpr.binary "*"
          (LExpr.base (FrontExpr.var x))
          (LExpr.base (FrontExpr.intLit 2))), []) := by
  simp [parseLExprF, parseLContinueF, parseLPrimaryF,
    parseLamParamsF, parseLamParamsAfterF, parseTyNameF,
    parseTyArgsF, parsePathF, primaryOfPath, genScan,
    parsePrimaryF, frontPrec, frontRightAssoc,
    frontAssignOps, digitsValue]

/-- Shape: `|| 42` is the zero-parameter lambda. -/
theorem parseLExprF_lambda_empty :
    parseLExprF 40 0
        [FrontTok.op "||", FrontTok.intLit "42" ""] =
      some (LExpr.lambda [] none
        (LExpr.base (FrontExpr.intLit 42)), []) := rfl

/-- Shape: untyped parameters, types from the expected
    type: `|x, y| x + y`, for all names. -/
theorem parseLExprF_lambda_untyped (x y : String) :
    parseLExprF 40 0
        [FrontTok.op "|", FrontTok.ident x,
          FrontTok.op ",", FrontTok.ident y,
          FrontTok.op "|", FrontTok.ident x,
          FrontTok.op "+", FrontTok.ident y] =
      some (LExpr.lambda [⟨x, none⟩, ⟨y, none⟩] none
        (LExpr.binary "+"
          (LExpr.base (FrontExpr.var x))
          (LExpr.base (FrontExpr.var y))), []) := by
  simp [parseLExprF, parseLContinueF, parseLPrimaryF,
    parseLamParamsF, parseLamParamsAfterF, parsePathF,
    primaryOfPath, genScan, parsePrimaryF, frontPrec,
    frontRightAssoc, frontAssignOps, digitsValue]

/-- Shape: a return annotation before an expression
    body: `|x: int| -> int x + 1`. -/
example :
    parseLExprF 40 0
      [FrontTok.op "|", FrontTok.ident "x",
        FrontTok.op ":", FrontTok.keyword "int",
        FrontTok.op "|", FrontTok.op "->",
        FrontTok.keyword "int", FrontTok.ident "x",
        FrontTok.op "+", FrontTok.intLit "1" ""] =
      some (LExpr.lambda
        [⟨"x", some (TyName.named ["int"] [])⟩]
        (some (TyName.named ["int"] []))
        (LExpr.binary "+"
          (LExpr.base (FrontExpr.var "x"))
          (LExpr.base (FrontExpr.intLit 1))), []) := rfl

/-- Shape: a mode-annotated parameter type:
    `|x: own Vec<int>| x`. -/
example :
    parseLExprF 40 0
      [FrontTok.op "|", FrontTok.ident "x",
        FrontTok.op ":", FrontTok.keyword "own",
        FrontTok.ident "Vec", FrontTok.op "<",
        FrontTok.keyword "int", FrontTok.op ">",
        FrontTok.op "|", FrontTok.ident "x"] =
      some (LExpr.lambda
        [⟨"x", some (TyName.mode "own"
          (TyName.named ["Vec"]
            [TyName.named ["int"] []]))⟩] none
        (LExpr.base (FrontExpr.var "x")), []) := rfl

/-- Shape: the body is greedy at `Prec::Assign`: in
    `f = |x| x + 1` the `+ 1` is inside the body, for
    all names. -/
theorem parseLExprF_assign_lambda_greedy
    (f x : String) :
    parseLExprF 40 0
        [FrontTok.ident f, FrontTok.op "=",
          FrontTok.op "|", FrontTok.ident x,
          FrontTok.op "|", FrontTok.ident x,
          FrontTok.op "+", FrontTok.intLit "1" ""] =
      some (LExpr.binary "="
        (LExpr.base (FrontExpr.var f))
        (LExpr.lambda [⟨x, none⟩] none
          (LExpr.binary "+"
            (LExpr.base (FrontExpr.var x))
            (LExpr.base (FrontExpr.intLit 1)))), []) := by
  simp [parseLExprF, parseLContinueF, parseLPrimaryF,
    parseLamParamsF, parseLamParamsAfterF, parsePathF,
    primaryOfPath, genScan, parsePrimaryF, frontPrec,
    frontRightAssoc, frontAssignOps, digitsValue]

/-- Shape: position decides the glyph after a left
    side: `a | b` is bit-or and `a || b` is or, for
    all names. -/
theorem parseLExprF_bitor_or (a b : String) :
    parseLExprF 40 0
        [FrontTok.ident a, FrontTok.op "|",
          FrontTok.ident b] =
      some (LExpr.binary "|"
        (LExpr.base (FrontExpr.var a))
        (LExpr.base (FrontExpr.var b)), []) ∧
    parseLExprF 40 0
        [FrontTok.ident a, FrontTok.op "||",
          FrontTok.ident b] =
      some (LExpr.binary "||"
        (LExpr.base (FrontExpr.var a))
        (LExpr.base (FrontExpr.var b)), []) := by
  constructor <;>
    simp [parseLExprF, parseLContinueF, parseLPrimaryF,
      parsePathF, primaryOfPath, genScan, parsePrimaryF,
      frontPrec, frontRightAssoc, frontAssignOps, digitsValue]

/-- Shape: a lambda as a call argument, its body
    stopping at the argument comma:
    `apply(|x| x + 1, 3)`. -/
example :
    parseLExprF 60 0
      [FrontTok.ident "apply", FrontTok.op "(",
        FrontTok.op "|", FrontTok.ident "x",
        FrontTok.op "|", FrontTok.ident "x",
        FrontTok.op "+", FrontTok.intLit "1" "",
        FrontTok.op ",", FrontTok.intLit "3" "",
        FrontTok.op ")"] =
      some (LExpr.call
        (LExpr.base (FrontExpr.var "apply"))
        [LExpr.lambda [⟨"x", none⟩] none
          (LExpr.binary "+"
            (LExpr.base (FrontExpr.var "x"))
            (LExpr.base (FrontExpr.intLit 1))),
         LExpr.base (FrontExpr.intLit 3)], []) := rfl

/-- Shape: a postfix chain nested inside an argument:
    `f(g(x).y)`. -/
example :
    parseLExprF 60 0
      [FrontTok.ident "f", FrontTok.op "(",
        FrontTok.ident "g", FrontTok.op "(",
        FrontTok.ident "x", FrontTok.op ")",
        FrontTok.op ".", FrontTok.ident "y",
        FrontTok.op ")"] =
      some (LExpr.call
        (LExpr.base (FrontExpr.var "f"))
        [LExpr.member
          (LExpr.call (LExpr.base (FrontExpr.var "g"))
            [LExpr.base (FrontExpr.var "x")]) "y"],
        []) := rfl

/-- Shape: an explicit type argument call `f<T>()`,
    for all names. -/
theorem parseLExprF_generic_call (f t : String) :
    parseLExprF 40 0
        [FrontTok.ident f, FrontTok.op "<",
          FrontTok.ident t, FrontTok.op ">",
          FrontTok.op "(", FrontTok.op ")"] =
      some (LExpr.call
        (LExpr.genName [f] [TyName.named [t] []]) [],
        []) := by
  simp [parseLExprF, parseLContinueF, parseArgsLF,
    parseLPrimaryF, parsePathF, primaryOfPath, genScan,
    parseTyNameF, parseTyArgsF, parsePrimaryF, frontPrec,
    frontRightAssoc, frontAssignOps, digitsValue]

/-- Shape: several type arguments and a value
    argument: `make<str, int>(x)`. -/
example :
    parseLExprF 60 0
      [FrontTok.ident "make", FrontTok.op "<",
        FrontTok.keyword "str", FrontTok.op ",",
        FrontTok.keyword "int", FrontTok.op ">",
        FrontTok.op "(", FrontTok.ident "x",
        FrontTok.op ")"] =
      some (LExpr.call
        (LExpr.genName ["make"]
          [TyName.named ["str"] [],
           TyName.named ["int"] []])
        [LExpr.base (FrontExpr.var "x")], []) := rfl

/-- Shape: nested generic closers split the lexed
    `>>`: `f<Vec<Vec<int>>>()`. -/
example :
    parseLExprF 60 0
      [FrontTok.ident "f", FrontTok.op "<",
        FrontTok.ident "Vec", FrontTok.op "<",
        FrontTok.ident "Vec", FrontTok.op "<",
        FrontTok.keyword "int", FrontTok.op ">>",
        FrontTok.op ">", FrontTok.op "(",
        FrontTok.op ")"] =
      some (LExpr.call
        (LExpr.genName ["f"]
          [TyName.named ["Vec"]
            [TyName.named ["Vec"]
              [TyName.named ["int"] []]]]) [],
        []) := rfl

/-- Shape: a qualified generic call:
    `Realm::make<int>(x)`, and the bare path
    `Realm::make` without type arguments. -/
example :
    parseLExprF 60 0
      [FrontTok.ident "Realm", FrontTok.op "::",
        FrontTok.ident "make", FrontTok.op "<",
        FrontTok.keyword "int", FrontTok.op ">",
        FrontTok.op "(", FrontTok.ident "x",
        FrontTok.op ")"] =
      some (LExpr.call
        (LExpr.genName ["Realm", "make"]
          [TyName.named ["int"] []])
        [LExpr.base (FrontExpr.var "x")], []) ∧
    parseLExprF 40 0
      [FrontTok.ident "Realm", FrontTok.op "::",
        FrontTok.ident "make"] =
      some (LExpr.path ["Realm", "make"], []) := ⟨rfl, rfl⟩

/-- Shape: function- and tuple-type arguments:
    `zero<pulse(int) -> int>()` and `f<(int, str)>()`. -/
example :
    parseLExprF 60 0
      [FrontTok.ident "zero", FrontTok.op "<",
        FrontTok.keyword "pulse", FrontTok.op "(",
        FrontTok.keyword "int", FrontTok.op ")",
        FrontTok.op "->", FrontTok.keyword "int",
        FrontTok.op ">", FrontTok.op "(",
        FrontTok.op ")"] =
      some (LExpr.call
        (LExpr.genName ["zero"]
          [TyName.fn [TyName.named ["int"] []]
            (some (TyName.named ["int"] []))]) [],
        []) ∧
    parseLExprF 60 0
      [FrontTok.ident "f", FrontTok.op "<",
        FrontTok.op "(", FrontTok.keyword "int",
        FrontTok.op ",", FrontTok.keyword "str",
        FrontTok.op ")", FrontTok.op ">",
        FrontTok.op "(", FrontTok.op ")"] =
      some (LExpr.call
        (LExpr.genName ["f"]
          [TyName.tuple
            [TyName.named ["int"] [],
             TyName.named ["str"] []]]) [],
        []) := ⟨rfl, rfl⟩

/-- Shape: without the lookahead's call parenthesis
    the `<` stays a comparison: `a < b` and
    `a < b > c`, for all names. -/
theorem parseLExprF_comparison_fallback
    (a b c : String) :
    parseLExprF 40 0
        [FrontTok.ident a, FrontTok.op "<",
          FrontTok.ident b] =
      some (LExpr.binary "<"
        (LExpr.base (FrontExpr.var a))
        (LExpr.base (FrontExpr.var b)), []) ∧
    parseLExprF 40 0
        [FrontTok.ident a, FrontTok.op "<",
          FrontTok.ident b, FrontTok.op ">",
          FrontTok.ident c] =
      some (LExpr.binary ">"
        (LExpr.binary "<"
          (LExpr.base (FrontExpr.var a))
          (LExpr.base (FrontExpr.var b)))
        (LExpr.base (FrontExpr.var c)), []) := by
  constructor <;>
    simp [parseLExprF, parseLContinueF, parseLPrimaryF,
      parsePathF, primaryOfPath, genScan, parsePrimaryF,
      frontPrec, frontRightAssoc, frontAssignOps, digitsValue]

/-- Shape: the documented ambiguity `a < b > (c)` is
    read as the generic call `a<b>(c)`, for all
    names — the same reading the surface lookahead
    gives it. -/
theorem parseLExprF_generic_ambiguity
    (a b c : String) :
    parseLExprF 40 0
        [FrontTok.ident a, FrontTok.op "<",
          FrontTok.ident b, FrontTok.op ">",
          FrontTok.op "(", FrontTok.ident c,
          FrontTok.op ")"] =
      some (LExpr.call
        (LExpr.genName [a] [TyName.named [b] []])
        [LExpr.base (FrontExpr.var c)], []) := by
  simp [parseLExprF, parseLContinueF, parseArgsLF,
    parseLPrimaryF, parsePathF, primaryOfPath, genScan,
    parseTyNameF, parseTyArgsF, parsePrimaryF, frontPrec,
    frontRightAssoc, frontAssignOps, digitsValue]

-- Definite errors: no body, an unclosed parameter
-- list, an unclosed generic call, and a block body
-- (outside this fragment).
example :
    parseLExprF 40 0 [FrontTok.op "||"] = none := rfl

example :
    parseLExprF 40 0
      [FrontTok.op "|", FrontTok.ident "x",
        FrontTok.op ":", FrontTok.keyword "int"] =
      none := rfl

example :
    parseLExprF 40 0
      [FrontTok.ident "f", FrontTok.op "<",
        FrontTok.keyword "int", FrontTok.op ">",
        FrontTok.op "("] = none := rfl

example :
    parseLExprF 40 0
      [FrontTok.op "|", FrontTok.ident "x",
        FrontTok.op "|", FrontTok.op "{",
        FrontTok.ident "x", FrontTok.op "}"] =
      none := rfl

end ParserLambdaGenerics


end XPhageCore
