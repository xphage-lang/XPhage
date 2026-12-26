/- XPhage formal core — ParserDecl: parser
   declaration/block fragment (ParserDeclBlock).
   New layer module; imports the parser extension
   layer (ParserExt) unchanged. -/

import XPhageCore.ParserExt

namespace XPhageCore

/- ── Parser declaration/block core ─────────────────────────

   The lambda/generics layer mechanizes expressions; the
   declaration grammar and lambda block bodies stayed
   outside it.  This section mechanizes that layer: the
   generic type-parameter list (`<T: Ord + Clone, U>`,
   bounds joined by `+`, a split `>>` close) shared by
   `pulse`/`forge`/`enum`/`impl`, field declarations
   (including the `self` parameter and default values),
   the declaration forms `pulse` (async, anonymous,
   generic, optional parameter list, return annotation
   and block body), `forge`, `enum` with payload
   variants, block `realm`, `nexus`, `impl` (inherent
   and `impl Nexus for Type`) and the single-signature
   `extern` form, a statement layer (`atom`/`shadow`/
   `const`/`global`/`flux`, `if`/`elif`/`else`,
   `while`, `for .. in`, `return` with the surface's
   optional value, `break`/`continue`, `beam`, `use`,
   expression statements, and declarations as
   statements), blocks as statement sequences with
   optional semicolons, and the full lambda form whose
   body is a block or a greedy expression.  Expressions
   and type names are the lambda/generics layer's, so a
   generic call, lambda or postfix chain nests inside a
   default value, initializer or condition.

   The parsers are written with a small combinator layer
   (`bindP`/`mapP`/`altP`/`optHeadP`) over the token
   list, one parser per grammar rule in the recursive-
   descent shape of the surface parser, and each parser
   carries a specification (`Spec`/`SpecW`): a
   successful parse strictly advances (or never goes
   backwards, for the list and optional forms), leaves
   a suffix or split-`>>` remainder, and produces a
   well-formed tree (every embedded expression
   well-formed, recursively through blocks, methods and
   declarations).  Proved for every token list and
   fuel (`parseDeclF_spec`, `parseStmtF_spec`,
   `parseBlockF_spec`, `parseLambdaFullF_spec`).

   Honest scope: the remaining statement forms
   (`probe`, `vortex`, `quantum`, `scan`, `link`,
   `chronos`, `ether`, `synapse`, `matrix`, `emit`,
   `absorb`, `yield`, `unsafe`, `capsule`, `fusion`,
   `strand`, `bypass`), tuple destructuring, the
   file-scope `realm` form, the `extern` block form,
   lambda parameter defaults and a `self` lambda
   parameter, and a block lambda nested inside an
   expression (the expression layer's lambda body is
   still expression-only; the block form is this
   layer's own parser) stay outside.  Where the
   surface error-recovers (a missing name, a stray
   token in a list, a malformed body) this model is a
   definite `none`; trailing commas in parameter,
   payload and variant lists are accepted here where
   the surface recovers with a diagnostic.  Not a
   whole-language claim; the limitations section
   stays.  Sources: Aho, Lam, Sethi & Ullman,
   *Compilers: Principles, Techniques, and Tools*,
   2nd ed., 2007, §4.4 (recursive descent: one
   procedure per nonterminal); The Rust Reference,
   "Generic parameters" and "Trait and lifetime
   bounds" (angle-bracketed type parameters after the
   item name, `+`-joined bounds); Pratt, *POPL* 1973
   (the expression layer reused here).  The model and
   proofs are this project's own, no code copied. -/

namespace ParserDeclBlock

open ParserLambdaGenerics

/-- A token-list parser: success carries the value and
    the remainder. -/
abbrev P (α : Type) :=
  List FrontTok → Option (α × List FrontTok)

/-- The parser that consumes nothing. -/
def pureP {α : Type} (a : α) : P α :=
  fun toks => some (a, toks)

/-- Sequencing: run the first parser, then the parser
    chosen by its value on the remainder. -/
def bindP {α β : Type} (p : P α) (f : α → P β) : P β :=
  fun toks =>
    match p toks with
    | some (a, rest) => f a rest
    | none => none

/-- Map the value of a successful parse. -/
def mapP {α β : Type} (f : α → β) (p : P α) : P β :=
  bindP p (fun a => pureP (f a))

/-- Ordered choice: the second parser runs only when
    the first fails outright. -/
def altP {α : Type} (p q : P α) : P α :=
  fun toks =>
    match p toks with
    | some r => some r
    | none => q toks

/-- The parser that always fails. -/
def failP {α : Type} : P α := fun _ => none

/-- Match one exact token. -/
def tokP (t : FrontTok) : P Unit :=
  fun toks =>
    match toks with
    | t' :: rest => if t' = t then some ((), rest) else none
    | [] => none

/-- Match one operator token. -/
def opP (s : String) : P Unit := tokP (FrontTok.op s)

/-- Match one keyword token. -/
def keywordP (s : String) : P Unit :=
  tokP (FrontTok.keyword s)

/-- Match one identifier, returning its name. -/
def identP : P String :=
  fun toks =>
    match toks with
    | FrontTok.ident s :: rest => some (s, rest)
    | _ => none

/-- Match one string literal, returning its contents. -/
def stringP : P String :=
  fun toks =>
    match toks with
    | FrontTok.stringLit s :: rest => some (s, rest)
    | _ => none

/-- An optional form gated on the head token, as the
    surface gates on `check(...)`: when the head token
    is `t` the inner parser must succeed; otherwise
    the form is absent and nothing is consumed. -/
def optHeadP {α : Type} (t : FrontTok) (p : P α) :
    P (Option α) :=
  fun toks =>
    match toks with
    | t' :: _ =>
        if t' = t then mapP some p toks
        else some (none, toks)
    | [] => some (none, [])

/-- Head-token dispatch, as the surface `switch` on
    the peeked token: the first parser when the head
    token is `t`, the second otherwise.  Unlike
    `altP` there is no backtracking once the head
    token commits to a branch. -/
def ifHeadP {α : Type} (t : FrontTok) (p q : P α) :
    P α :=
  fun toks =>
    match toks with
    | t' :: _ => if t' = t then p toks else q toks
    | [] => q []

/-- An optional identifier (the anonymous `pulse`
    name). -/
def optIdentP : P (Option String) :=
  fun toks =>
    match toks with
    | FrontTok.ident s :: rest => some (some s, rest)
    | _ => some (none, toks)

/-- An optional string literal (the `extern` ABI). -/
def optStringP : P (Option String) :=
  fun toks =>
    match toks with
    | FrontTok.stringLit s :: rest => some (some s, rest)
    | _ => some (none, toks)

/-- The generic close, mirroring
    `expect_generic_close`: `>` is consumed, a lexed
    `>>` is split, leaving one `>` in the remainder. -/
def closeGenP : P Unit :=
  fun toks =>
    match toks with
    | FrontTok.op ">" :: rest => some ((), rest)
    | FrontTok.op ">>" :: rest =>
        some ((), FrontTok.op ">" :: rest)
    | _ => none

/-- One generic type parameter: a name and its
    `+`-joined bounds (`T: Ord + Clone` is the bounds
    list `["Ord", "Clone"]`; the surface stores the
    same bounds `+`-joined in one string). -/
structure TypeParamDecl where
  name : String
  bounds : List String
  deriving DecidableEq, Repr

/-- One field declaration: a parameter or `forge`
    field, with optional type annotation and default
    value (`self` is the bare receiver parameter). -/
structure FieldDecl where
  name : String
  ty : Option TyName
  default : Option LExpr

/-- A well-formed field: its default value, when
    present, is a well-formed expression. -/
def FieldWF (f : FieldDecl) : Prop :=
  ∀ e, f.default = some e → LExprWF e

mutual
/-- A statement of this layer. -/
inductive Stmt where
  | atom (name : String) (ty : Option TyName)
      (init : Option LExpr)
  | shadow (name : String) (ty : Option TyName)
      (init : Option LExpr)
  | constDecl (name : String) (ty : Option TyName)
      (init : LExpr)
  | global (name : String) (init : LExpr)
  | flux (name : String) (ty : Option TyName)
      (init : Option LExpr)
  | returnStmt (value : Option LExpr)
  | breakStmt
  | continueStmt
  | beam (e : LExpr)
  | ifStmt (cond : LExpr) (thenBody : List Stmt)
      (elifs : List (LExpr × List Stmt))
      (elseBody : Option (List Stmt))
  | whileStmt (cond : LExpr) (body : List Stmt)
  | forStmt (var : String) (iter : LExpr)
      (body : List Stmt)
  | exprStmt (e : LExpr)
  | decl (d : Decl)
  | useDecl (path : List String)
/-- A declaration of this layer. -/
inductive Decl where
  | pulse (isAsync : Bool) (name : Option String)
      (tparams : List TypeParamDecl)
      (params : List FieldDecl) (ret : Option TyName)
      (body : Option (List Stmt))
  | forge (name : String)
      (tparams : List TypeParamDecl)
      (fields : List FieldDecl)
  | enumDecl (name : String)
      (tparams : List TypeParamDecl)
      (variants : List (String × List TyName))
  | realm (path : List String) (body : List Stmt)
  | nexus (name : String) (methods : List Method)
  | implDecl (tparams : List TypeParamDecl)
      (nexus : Option TyName) (target : TyName)
      (methods : List Method)
  | externDecl (abi : Option String) (name : String)
      (params : List FieldDecl) (ret : Option TyName)
/-- A method: the plain `name(params) -> ret { }`
    form (no type parameters) or the `pulse` form. -/
structure Method where
  name : Option String
  tparams : List TypeParamDecl
  params : List FieldDecl
  ret : Option TyName
  body : Option (List Stmt)
end

mutual
/-- A well-formed statement: every embedded
    expression is well-formed and every nested
    statement and declaration is well-formed
    recursively. -/
inductive StmtWF : Stmt → Prop where
  | atom {name : String} {ty : Option TyName}
      {init : Option LExpr} :
      (∀ e, init = some e → LExprWF e) →
      StmtWF (Stmt.atom name ty init)
  | shadow {name : String} {ty : Option TyName}
      {init : Option LExpr} :
      (∀ e, init = some e → LExprWF e) →
      StmtWF (Stmt.shadow name ty init)
  | constDecl {name : String} {ty : Option TyName}
      {init : LExpr} :
      LExprWF init → StmtWF (Stmt.constDecl name ty init)
  | global {name : String} {init : LExpr} :
      LExprWF init → StmtWF (Stmt.global name init)
  | flux {name : String} {ty : Option TyName}
      {init : Option LExpr} :
      (∀ e, init = some e → LExprWF e) →
      StmtWF (Stmt.flux name ty init)
  | returnStmt {value : Option LExpr} :
      (∀ e, value = some e → LExprWF e) →
      StmtWF (Stmt.returnStmt value)
  | breakStmt : StmtWF Stmt.breakStmt
  | continueStmt : StmtWF Stmt.continueStmt
  | beam {e : LExpr} :
      LExprWF e → StmtWF (Stmt.beam e)
  | ifStmt {cond : LExpr} {thenBody : List Stmt}
      {elifs : List (LExpr × List Stmt)}
      {elseBody : Option (List Stmt)} :
      LExprWF cond → (∀ s ∈ thenBody, StmtWF s) →
      (∀ p ∈ elifs, ElifWF p) →
      (∀ ss, elseBody = some ss →
        ∀ s ∈ ss, StmtWF s) →
      StmtWF (Stmt.ifStmt cond thenBody elifs elseBody)
  | whileStmt {cond : LExpr} {body : List Stmt} :
      LExprWF cond → (∀ s ∈ body, StmtWF s) →
      StmtWF (Stmt.whileStmt cond body)
  | forStmt {var : String} {iter : LExpr}
      {body : List Stmt} :
      LExprWF iter → (∀ s ∈ body, StmtWF s) →
      StmtWF (Stmt.forStmt var iter body)
  | exprStmt {e : LExpr} :
      LExprWF e → StmtWF (Stmt.exprStmt e)
  | decl {d : Decl} :
      DeclWF d → StmtWF (Stmt.decl d)
  | useDecl (path : List String) :
      StmtWF (Stmt.useDecl path)
/-- A well-formed declaration: parameters and fields
    are well-formed and bodies are well-formed
    statement sequences. -/
inductive DeclWF : Decl → Prop where
  | pulse {isAsync : Bool} {name : Option String}
      {tparams : List TypeParamDecl}
      {params : List FieldDecl} {ret : Option TyName}
      {body : Option (List Stmt)} :
      (∀ f ∈ params, FieldWF f) →
      (∀ ss, body = some ss → ∀ s ∈ ss, StmtWF s) →
      DeclWF (Decl.pulse isAsync name tparams params
        ret body)
  | forge {name : String}
      {tparams : List TypeParamDecl}
      {fields : List FieldDecl} :
      (∀ f ∈ fields, FieldWF f) →
      DeclWF (Decl.forge name tparams fields)
  | enumDecl (name : String)
      (tparams : List TypeParamDecl)
      (variants : List (String × List TyName)) :
      DeclWF (Decl.enumDecl name tparams variants)
  | realm {path : List String} {body : List Stmt} :
      (∀ s ∈ body, StmtWF s) →
      DeclWF (Decl.realm path body)
  | nexus {name : String} {methods : List Method} :
      (∀ m ∈ methods, MethodWF m) →
      DeclWF (Decl.nexus name methods)
  | implDecl {tparams : List TypeParamDecl}
      {nexus : Option TyName} {target : TyName}
      {methods : List Method} :
      (∀ m ∈ methods, MethodWF m) →
      DeclWF (Decl.implDecl tparams nexus target methods)
  | externDecl {abi : Option String} {name : String}
      {params : List FieldDecl} {ret : Option TyName} :
      (∀ f ∈ params, FieldWF f) →
      DeclWF (Decl.externDecl abi name params ret)
/-- A well-formed method. -/
inductive MethodWF : Method → Prop where
  | mk {m : Method} :
      (∀ f ∈ m.params, FieldWF f) →
      (∀ ss, m.body = some ss → ∀ s ∈ ss, StmtWF s) →
      MethodWF m
/-- A well-formed `elif` arm. -/
inductive ElifWF : LExpr × List Stmt → Prop where
  | mk {cond : LExpr} {body : List Stmt} :
      LExprWF cond → (∀ s ∈ body, StmtWF s) →
      ElifWF (cond, body)
end

/-- A lambda body in this layer: a block of
    statements or a greedy expression. -/
inductive LamBody where
  | block (body : List Stmt)
  | expr (e : LExpr)

/-- The full lambda form, block body included. -/
structure BlockLambda where
  params : List LamParam
  ret : Option TyName
  body : LamBody

/-- A well-formed block lambda. -/
def BlockLambdaWF (l : BlockLambda) : Prop :=
  match l.body with
  | LamBody.block ss => ∀ s ∈ ss, StmtWF s
  | LamBody.expr e => LExprWF e

/-- Parser specification, strict form: a successful
    parse strictly advances, leaves a suffix or
    split-`>>` remainder, and the value satisfies
    `Q`. -/
def Spec {α : Type} (p : P α) (Q : α → Prop) : Prop :=
  ∀ toks a rest, p toks = some (a, rest) →
    rest.length < toks.length ∧
    TokRemainder rest toks ∧ Q a

/-- Parser specification, weak form: the parse never
    goes backwards (the list and optional forms). -/
def SpecW {α : Type} (p : P α) (Q : α → Prop) : Prop :=
  ∀ toks a rest, p toks = some (a, rest) →
    rest.length ≤ toks.length ∧
    TokRemainder rest toks ∧ Q a

theorem Spec.toSpecW {α : Type} {p : P α}
    {Q : α → Prop} (h : Spec p Q) : SpecW p Q :=
  fun toks a rest hp =>
    let h' := h toks a rest hp
    ⟨Nat.le_of_lt h'.1, h'.2⟩

theorem SpecW.mono {α : Type} {p : P α}
    {Q R : α → Prop} (h : SpecW p Q)
    (hQR : ∀ a, Q a → R a) : SpecW p R :=
  fun toks a rest hp =>
    let h' := h toks a rest hp
    ⟨h'.1, h'.2.1, hQR a h'.2.2⟩

theorem pureP_specW {α : Type} {a : α} {Q : α → Prop}
    (hQ : Q a) : SpecW (pureP a) Q := by
  intro toks b rest h
  simp only [pureP] at h
  injection h with h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  exact ⟨Nat.le_refl _, TokRemainder.suffix ⟨[], rfl⟩, hQ⟩

theorem bindP_spec {α β : Type} {p : P α}
    {f : α → P β} {Q : α → Prop} {R : β → Prop}
    (hp : Spec p Q)
    (hf : ∀ a, Q a → SpecW (f a) R) :
    Spec (bindP p f) R := by
  intro toks b rest h
  simp only [bindP] at h
  cases hp' : p toks with
  | none => simp [hp'] at h
  | some q =>
      obtain ⟨a, rest₁⟩ := q
      simp only [hp'] at h
      obtain ⟨hlen₁, hsuf₁, hQ⟩ := hp toks a rest₁ hp'
      obtain ⟨hlen₂, hsuf₂, hR⟩ := hf a hQ rest₁ b rest h
      exact ⟨by omega, hsuf₂.trans hsuf₁, hR⟩

theorem bindP_specW_spec {α β : Type} {p : P α}
    {f : α → P β} {Q : α → Prop} {R : β → Prop}
    (hp : SpecW p Q)
    (hf : ∀ a, Q a → Spec (f a) R) :
    Spec (bindP p f) R := by
  intro toks b rest h
  simp only [bindP] at h
  cases hp' : p toks with
  | none => simp [hp'] at h
  | some q =>
      obtain ⟨a, rest₁⟩ := q
      simp only [hp'] at h
      obtain ⟨hlen₁, hsuf₁, hQ⟩ := hp toks a rest₁ hp'
      obtain ⟨hlen₂, hsuf₂, hR⟩ := hf a hQ rest₁ b rest h
      exact ⟨by omega, hsuf₂.trans hsuf₁, hR⟩

theorem bindP_specW {α β : Type} {p : P α}
    {f : α → P β} {Q : α → Prop} {R : β → Prop}
    (hp : SpecW p Q)
    (hf : ∀ a, Q a → SpecW (f a) R) :
    SpecW (bindP p f) R := by
  intro toks b rest h
  simp only [bindP] at h
  cases hp' : p toks with
  | none => simp [hp'] at h
  | some q =>
      obtain ⟨a, rest₁⟩ := q
      simp only [hp'] at h
      obtain ⟨hlen₁, hsuf₁, hQ⟩ := hp toks a rest₁ hp'
      obtain ⟨hlen₂, hsuf₂, hR⟩ := hf a hQ rest₁ b rest h
      exact ⟨by omega, hsuf₂.trans hsuf₁, hR⟩

theorem mapP_spec {α β : Type} {f : α → β} {p : P α}
    {Q : α → Prop} {R : β → Prop}
    (hp : Spec p Q) (hR : ∀ a, Q a → R (f a)) :
    Spec (mapP f p) R :=
  bindP_spec hp (fun a hQ => pureP_specW (hR a hQ))

theorem mapP_specW {α β : Type} {f : α → β} {p : P α}
    {Q : α → Prop} {R : β → Prop}
    (hp : SpecW p Q) (hR : ∀ a, Q a → R (f a)) :
    SpecW (mapP f p) R :=
  bindP_specW hp (fun a hQ => pureP_specW (hR a hQ))

theorem altP_spec {α : Type} {p q : P α}
    {Q : α → Prop}
    (hp : Spec p Q) (hq : Spec q Q) :
    Spec (altP p q) Q := by
  intro toks a rest h
  simp only [altP] at h
  cases hp' : p toks with
  | none =>
      simp only [hp'] at h
      exact hq toks a rest h
  | some r =>
      obtain ⟨a₁, rest₁⟩ := r
      simp only [hp'] at h
      injection h with h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact hp toks a₁ rest₁ hp'

theorem altP_specW {α : Type} {p q : P α}
    {Q : α → Prop}
    (hp : SpecW p Q) (hq : SpecW q Q) :
    SpecW (altP p q) Q := by
  intro toks a rest h
  simp only [altP] at h
  cases hp' : p toks with
  | none =>
      simp only [hp'] at h
      exact hq toks a rest h
  | some r =>
      obtain ⟨a₁, rest₁⟩ := r
      simp only [hp'] at h
      injection h with h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact hp toks a₁ rest₁ hp'

theorem failP_spec {α : Type} {Q : α → Prop} :
    Spec (failP : P α) Q := by
  intro toks a rest h
  simp [failP] at h

theorem tokP_spec (t : FrontTok) :
    Spec (tokP t) (fun _ => True) := by
  intro toks a rest h
  cases toks with
  | nil => simp [tokP] at h
  | cons t' toks =>
      simp only [tokP] at h
      by_cases ht : t' = t
      · rw [if_pos ht] at h
        injection h with h
        obtain ⟨-, rfl⟩ := Prod.mk.inj h
        exact ⟨by simp, TokRemainder.suffix ⟨[t'], rfl⟩,
          trivial⟩
      · rw [if_neg ht] at h
        cases h

theorem opP_spec (s : String) :
    Spec (opP s) (fun _ => True) := tokP_spec _

theorem keywordP_spec (s : String) :
    Spec (keywordP s) (fun _ => True) := tokP_spec _

theorem identP_spec :
    Spec identP (fun _ => True) := by
  intro toks a rest h
  cases toks with
  | nil => simp [identP] at h
  | cons t toks =>
      by_cases ht : ∃ s, t = FrontTok.ident s
      · obtain ⟨s, rfl⟩ := ht
        simp only [identP] at h
        injection h with h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact ⟨by simp,
          TokRemainder.suffix ⟨[_], rfl⟩, trivial⟩
      · have heq : identP (t :: toks) = none := by
          cases t <;> simp [identP] at ht ⊢
        rw [heq] at h
        cases h

theorem stringP_spec :
    Spec stringP (fun _ => True) := by
  intro toks a rest h
  cases toks with
  | nil => simp [stringP] at h
  | cons t toks =>
      by_cases ht : ∃ s, t = FrontTok.stringLit s
      · obtain ⟨s, rfl⟩ := ht
        simp only [stringP] at h
        injection h with h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact ⟨by simp,
          TokRemainder.suffix ⟨[_], rfl⟩, trivial⟩
      · have heq : stringP (t :: toks) = none := by
          cases t <;> simp [stringP] at ht ⊢
        rw [heq] at h
        cases h

theorem optHeadP_specW {α : Type} {t : FrontTok}
    {p : P α} {Q : α → Prop}
    (hp : SpecW p Q) :
    SpecW (optHeadP t p)
      (fun o => ∀ a, o = some a → Q a) := by
  intro toks o rest h
  cases toks with
  | nil =>
      simp only [optHeadP] at h
      injection h with h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨Nat.le_refl _,
        TokRemainder.suffix ⟨[], rfl⟩,
        fun a ha => by cases ha⟩
  | cons t' toks =>
      simp only [optHeadP] at h
      by_cases ht : t' = t
      · rw [if_pos ht] at h
        obtain ⟨hlen, hsuf, hQ⟩ :=
          mapP_specW (R := fun o => ∀ a, o = some a → Q a)
            hp
            (fun a hQa b hb => by
              injection hb with hb
              rw [← hb]
              exact hQa) (t' :: toks) o rest h
        exact ⟨hlen, hsuf, hQ⟩
      · rw [if_neg ht] at h
        injection h with h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact ⟨Nat.le_refl _,
          TokRemainder.suffix ⟨[], rfl⟩,
          fun a ha => by cases ha⟩

theorem ifHeadP_specW {α : Type} {t : FrontTok}
    {p q : P α} {Q : α → Prop}
    (hp : SpecW p Q) (hq : SpecW q Q) :
    SpecW (ifHeadP t p q) Q := by
  intro toks a rest h
  cases toks with
  | nil =>
      simp only [ifHeadP] at h
      exact hq [] a rest h
  | cons t' toks =>
      simp only [ifHeadP] at h
      by_cases ht : t' = t
      · rw [if_pos ht] at h
        exact hp _ a rest h
      · rw [if_neg ht] at h
        exact hq _ a rest h

theorem ifHeadP_spec {α : Type} {t : FrontTok}
    {p q : P α} {Q : α → Prop}
    (hp : Spec p Q) (hq : Spec q Q) :
    Spec (ifHeadP t p q) Q := by
  intro toks a rest h
  cases toks with
  | nil =>
      simp only [ifHeadP] at h
      exact hq [] a rest h
  | cons t' toks =>
      simp only [ifHeadP] at h
      by_cases ht : t' = t
      · rw [if_pos ht] at h
        exact hp _ a rest h
      · rw [if_neg ht] at h
        exact hq _ a rest h

theorem optIdentP_specW :
    SpecW optIdentP (fun _ => True) := by
  intro toks o rest h
  cases toks with
  | nil =>
      simp only [optIdentP] at h
      injection h with h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨Nat.le_refl _,
        TokRemainder.suffix ⟨[], rfl⟩, trivial⟩
  | cons t toks =>
      by_cases ht : ∃ s, t = FrontTok.ident s
      · obtain ⟨s, rfl⟩ := ht
        simp only [optIdentP] at h
        injection h with h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact ⟨by simp,
          TokRemainder.suffix ⟨[_], rfl⟩, trivial⟩
      · have heq : optIdentP (t :: toks) =
            some (none, t :: toks) := by
          cases t <;> simp [optIdentP] at ht ⊢
        rw [heq] at h
        injection h with h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact ⟨Nat.le_refl _,
          TokRemainder.suffix ⟨[], rfl⟩, trivial⟩

theorem optStringP_specW :
    SpecW optStringP (fun _ => True) := by
  intro toks o rest h
  cases toks with
  | nil =>
      simp only [optStringP] at h
      injection h with h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨Nat.le_refl _,
        TokRemainder.suffix ⟨[], rfl⟩, trivial⟩
  | cons t toks =>
      by_cases ht : ∃ s, t = FrontTok.stringLit s
      · obtain ⟨s, rfl⟩ := ht
        simp only [optStringP] at h
        injection h with h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact ⟨by simp,
          TokRemainder.suffix ⟨[_], rfl⟩, trivial⟩
      · have heq : optStringP (t :: toks) =
            some (none, t :: toks) := by
          cases t <;> simp [optStringP] at ht ⊢
        rw [heq] at h
        injection h with h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact ⟨Nat.le_refl _,
          TokRemainder.suffix ⟨[], rfl⟩, trivial⟩

theorem closeGenP_specW :
    SpecW closeGenP (fun _ => True) := by
  intro toks a rest h
  cases toks with
  | nil => simp [closeGenP] at h
  | cons t toks =>
      cases t with
      | op o =>
          by_cases ho : o = ">" ∨ o = ">>"
          · rcases ho with rfl | rfl <;>
              simp only [closeGenP] at h <;>
              injection h with h <;>
              obtain ⟨-, rfl⟩ := Prod.mk.inj h
            · exact ⟨by simp,
                TokRemainder.suffix ⟨[_], rfl⟩, trivial⟩
            · exact ⟨Nat.le_refl _,
                TokRemainder.split ⟨[], rfl⟩, trivial⟩
          · have hne : ¬ o = ">" ∧ ¬ o = ">>" :=
              ⟨fun h' => ho (Or.inl h'),
                fun h' => ho (Or.inr h')⟩
            have heq : closeGenP (FrontTok.op o :: toks) =
                none := by simp [closeGenP, hne.1, hne.2]
            rw [heq] at h
            cases h
      | _ => simp [closeGenP] at h

/-- An expression of the lambda/generics layer as a
    parser of this layer, at the given minimum
    precedence. -/
def exprP (fuel minPrec : Nat) : P LExpr :=
  parseLExprF fuel minPrec

theorem exprP_spec (fuel minPrec : Nat) :
    Spec (exprP fuel minPrec) LExprWF := by
  intro toks e rest h
  obtain ⟨hlen, hsuf⟩ := parseLExprF_progress h
  exact ⟨hlen, hsuf, parseLExprF_wf h⟩

/-- A type name of the lambda/generics layer as a
    parser of this layer. -/
def tyP (fuel : Nat) : P TyName := parseTyNameF fuel

theorem tyP_spec (fuel : Nat) :
    Spec (tyP fuel) (fun _ => True) := by
  intro toks ty rest h
  obtain ⟨hlen, hsuf⟩ := parseTyNameF_progress h
  exact ⟨hlen, hsuf, trivial⟩

theorem parseLamParamsF_specW (fuel : Nat) :
    SpecW (parseLamParamsF fuel) (fun _ => True) := by
  intro toks params rest h
  obtain ⟨hlen, hsuf⟩ := parseLamParamsF_progress h
  exact ⟨Nat.le_of_lt hlen, hsuf, trivial⟩

/-- The bound list after the first bound:
    (`+` identifier)*, as in `T: Ord + Clone`. -/
def parseBoundsTailF : Nat → P (List String)
  | 0 => pureP []
  | fuel + 1 =>
      altP
        (bindP (opP "+")
          (fun _ => bindP identP
            (fun b => mapP (b :: ·)
              (parseBoundsTailF fuel))))
        (pureP [])

theorem parseBoundsTailF_specW : ∀ fuel : Nat,
    SpecW (parseBoundsTailF fuel) (fun _ => True) := by
  intro fuel
  induction fuel with
  | zero =>
      simp only [parseBoundsTailF]
      exact pureP_specW trivial
  | succ fuel ih =>
      simp only [parseBoundsTailF]
      exact altP_specW
        (Spec.toSpecW (bindP_spec (opP_spec "+")
          (fun _ _ => Spec.toSpecW (bindP_spec identP_spec
            (fun b _ => mapP_specW (f := (b :: ·)) ih
              (fun _ _ => trivial))))))
        (pureP_specW trivial)

/-- One type parameter: identifier, optional
    `:` bound (`+` bound)*. -/
def parseTypeParamF (fuel : Nat) : P TypeParamDecl :=
  bindP identP
    (fun name =>
      bindP
        (optHeadP (FrontTok.op ":")
          (bindP (opP ":")
            (fun _ => bindP identP
              (fun b => mapP (b :: ·)
                (parseBoundsTailF fuel)))))
        (fun bounds =>
          pureP ⟨name, bounds.getD []⟩))

theorem parseTypeParamF_spec (fuel : Nat) :
    Spec (parseTypeParamF fuel) (fun _ => True) :=
  bindP_spec identP_spec
    (fun _ _ => bindP_specW
      (optHeadP_specW
        (Spec.toSpecW (bindP_spec (opP_spec ":")
          (fun _ _ => Spec.toSpecW (bindP_spec identP_spec
            (fun b _ => mapP_specW (f := (b :: ·)) (R := fun _ => True)
              (parseBoundsTailF_specW fuel)
              (fun _ _ => trivial)))))))
      (fun _ _ => pureP_specW trivial))

/-- The type-parameter list after the opening `<`,
    comma-separated, stopping at the generic close. -/
def parseTypeParamListF : Nat → P (List TypeParamDecl)
  | 0 =>
      ifHeadP (FrontTok.op ">") (pureP [])
        (ifHeadP (FrontTok.op ">>") (pureP []) failP)
  | fuel + 1 =>
      ifHeadP (FrontTok.op ">") (pureP [])
        (ifHeadP (FrontTok.op ">>") (pureP [])
          (bindP (parseTypeParamF fuel)
            (fun tp =>
              bindP
                (optHeadP (FrontTok.op ",") (opP ","))
                (fun _ => mapP (tp :: ·)
                  (parseTypeParamListF fuel)))))

theorem parseTypeParamListF_specW : ∀ fuel : Nat,
    SpecW (parseTypeParamListF fuel) (fun _ => True) := by
  intro fuel
  induction fuel with
  | zero =>
      simp only [parseTypeParamListF]
      exact ifHeadP_specW (pureP_specW trivial)
        (ifHeadP_specW (pureP_specW trivial)
          failP_spec.toSpecW)
  | succ fuel ih =>
      simp only [parseTypeParamListF]
      exact ifHeadP_specW (pureP_specW trivial)
        (ifHeadP_specW (pureP_specW trivial)
          (bindP_spec (parseTypeParamF_spec fuel)
            (fun _ _ => bindP_specW
              (optHeadP_specW (opP_spec ",").toSpecW)
              (fun _ _ => mapP_specW ih
                (fun _ _ => trivial)))).toSpecW)

/-- The optional generic type-parameter list after a
    declaration name: `<T: Bound, U>` with the split
    `>>` close, or absent.  In declaration position
    `<` can only open this list, so no lookahead is
    needed, as on the surface. -/
def parseTypeParamsF (fuel : Nat) :
    P (List TypeParamDecl) :=
  mapP (fun o => o.getD [])
    (optHeadP (FrontTok.op "<")
      (bindP (opP "<")
        (fun _ => bindP (parseTypeParamListF fuel)
          (fun tps => mapP (fun _ => tps) closeGenP))))

theorem parseTypeParamsF_specW (fuel : Nat) :
    SpecW (parseTypeParamsF fuel) (fun _ => True) :=
  mapP_specW
    (optHeadP_specW
      (bindP_spec (opP_spec "<")
        (fun _ _ => bindP_specW
          (parseTypeParamListF_specW fuel)
          (fun _ _ => mapP_specW closeGenP_specW
            (fun _ _ => trivial)))).toSpecW)
    (fun _ _ => trivial)

/-- A `::`-separated path of identifiers (the `realm`
    name), at least one segment. -/
def parsePathSegsF : Nat → P (List String)
  | 0 => failP
  | fuel + 1 =>
      bindP identP
        (fun seg =>
          bindP
            (optHeadP (FrontTok.op "::")
              (bindP (opP "::")
                (fun _ => parsePathSegsF fuel)))
            (fun rest => pureP (seg :: rest.getD [])))

theorem parsePathSegsF_spec : ∀ fuel : Nat,
    Spec (parsePathSegsF fuel) (fun path => path ≠ []) := by
  intro fuel
  induction fuel with
  | zero =>
      simp only [parsePathSegsF]
      exact failP_spec
  | succ fuel ih =>
      simp only [parsePathSegsF]
      exact bindP_spec identP_spec
        (fun seg _ => bindP_specW
          (optHeadP_specW
            (bindP_spec (opP_spec "::")
              (fun _ _ => ih.toSpecW)).toSpecW)
          (fun _ _ => pureP_specW (by simp)))

/-- The `use` path: identifiers, `::` and `*`
    segments, as the surface consumes them. -/
def parseUsePathF : Nat → P (List String)
  | 0 => pureP []
  | fuel + 1 =>
      altP
        (bindP identP
          (fun seg => mapP (seg :: ·)
            (parseUsePathF fuel)))
        (altP
          (bindP (opP "::")
            (fun _ => mapP ("::" :: ·)
              (parseUsePathF fuel)))
          (altP
            (bindP (opP "*")
              (fun _ => mapP ("*" :: ·)
                (parseUsePathF fuel)))
            (pureP [])))

theorem parseUsePathF_specW : ∀ fuel : Nat,
    SpecW (parseUsePathF fuel) (fun _ => True) := by
  intro fuel
  induction fuel with
  | zero =>
      simp only [parseUsePathF]
      exact pureP_specW trivial
  | succ fuel ih =>
      simp only [parseUsePathF]
      exact altP_specW
        (bindP_spec identP_spec
          (fun _ _ => mapP_specW ih
            (fun _ _ => trivial))).toSpecW
        (altP_specW
          (bindP_spec (opP_spec "::")
            (fun _ _ => mapP_specW ih
              (fun _ _ => trivial))).toSpecW
          (altP_specW
            (bindP_spec (opP_spec "*")
              (fun _ _ => mapP_specW ih
                (fun _ _ => trivial))).toSpecW
            (pureP_specW trivial)))

/-- A comma-separated type-name list stopping at `)`
    (an enum variant's payload types). -/
def parseTyListF : Nat → P (List TyName)
  | 0 =>
      ifHeadP (FrontTok.op ")") (pureP []) failP
  | fuel + 1 =>
      ifHeadP (FrontTok.op ")") (pureP [])
        (bindP (tyP fuel)
          (fun ty =>
            bindP
              (optHeadP (FrontTok.op ",") (opP ","))
              (fun _ => mapP (ty :: ·)
                (parseTyListF fuel))))

theorem parseTyListF_specW : ∀ fuel : Nat,
    SpecW (parseTyListF fuel) (fun _ => True) := by
  intro fuel
  induction fuel with
  | zero =>
      simp only [parseTyListF]
      exact ifHeadP_specW (pureP_specW trivial)
        failP_spec.toSpecW
  | succ fuel ih =>
      simp only [parseTyListF]
      exact ifHeadP_specW (pureP_specW trivial)
        (bindP_spec (tyP_spec fuel)
          (fun _ _ => bindP_specW
            (optHeadP_specW (opP_spec ",").toSpecW)
            (fun _ _ => mapP_specW ih
              (fun _ _ => trivial)))).toSpecW

/-- The optional parameter list `(field, ...)` shared
    by `pulse`, methods and `extern`; absent means no
    parameters, as on the surface.  The list parser is
    supplied by the mutual block below. -/
def optParamsP (paramsP : P (List FieldDecl)) :
    P (List FieldDecl) :=
  mapP (fun o => o.getD [])
    (optHeadP (FrontTok.op "(")
      (bindP (opP "(")
        (fun _ => bindP paramsP
          (fun params =>
            mapP (fun _ => params) (opP ")")))))

theorem optParamsP_specW {paramsP : P (List FieldDecl)}
    (h : SpecW paramsP (fun ps => ∀ f ∈ ps, FieldWF f)) :
    SpecW (optParamsP paramsP)
      (fun ps => ∀ f ∈ ps, FieldWF f) :=
  mapP_specW
    (optHeadP_specW
      (Spec.toSpecW (bindP_spec (opP_spec "(")
        (fun _ _ => bindP_specW h
          (fun _ hps => mapP_specW (opP_spec ")").toSpecW
            (fun _ _ => hps))))))
    (fun o ho f hf => by
      cases o with
      | none => simp at hf
      | some ps =>
          simp only [Option.getD_some] at hf
          exact ho ps rfl f hf)

/-- The optional return annotation `-> Type`. -/
def optRetP (fuel : Nat) : P (Option TyName) :=
  optHeadP (FrontTok.op "->")
    (bindP (opP "->") (fun _ => tyP fuel))

theorem optRetP_specW (fuel : Nat) :
    SpecW (optRetP fuel) (fun _ => True) :=
  (optHeadP_specW
    (Spec.toSpecW (bindP_spec (opP_spec "->")
      (fun _ _ => (tyP_spec fuel).toSpecW)))).mono
    (fun _ _ => trivial)

/-- The optional type annotation `: Type`. -/
def optTyAnnotP (fuel : Nat) : P (Option TyName) :=
  optHeadP (FrontTok.op ":")
    (bindP (opP ":") (fun _ => tyP fuel))

theorem optTyAnnotP_specW (fuel : Nat) :
    SpecW (optTyAnnotP fuel) (fun _ => True) :=
  (optHeadP_specW
    (Spec.toSpecW (bindP_spec (opP_spec ":")
      (fun _ _ => (tyP_spec fuel).toSpecW)))).mono
    (fun _ _ => trivial)

/-- The optional initializer/default `= expr`. -/
def optInitP (fuel : Nat) : P (Option LExpr) :=
  optHeadP (FrontTok.op "=")
    (bindP (opP "=") (fun _ => exprP fuel 0))

theorem optInitP_specW (fuel : Nat) :
    SpecW (optInitP fuel)
      (fun o => ∀ e, o = some e → LExprWF e) :=
  optHeadP_specW
    (Spec.toSpecW (bindP_spec (opP_spec "=")
      (fun _ _ => (exprP_spec fuel 0).toSpecW)))

/-- The optional trailing semicolon. -/
def optSemiP : P (Option Unit) :=
  optHeadP (FrontTok.op ";") (opP ";")

theorem optSemiP_specW :
    SpecW optSemiP (fun _ => True) :=
  (optHeadP_specW (opP_spec ";").toSpecW).mono
    (fun _ _ => trivial)

mutual
/-- One field declaration, mirroring
    `parse_field_decl`: the bare `self` receiver, or
    `name [: Type] [= expr]`. -/
def parseFieldF : Nat → P FieldDecl
  | 0 => failP
  | fuel + 1 =>
      altP
        (mapP (fun _ => ⟨"self", none, none⟩)
          (keywordP "self"))
        (bindP identP
          (fun name =>
            bindP (optTyAnnotP fuel)
              (fun ty =>
                bindP (optInitP fuel)
                  (fun init =>
                    pureP ⟨name, ty, init⟩))))
/-- The parameter list after the opening `(`,
    comma-separated, stopping at `)`. -/
def parseParamsF : Nat → P (List FieldDecl)
  | 0 =>
      ifHeadP (FrontTok.op ")") (pureP []) failP
  | fuel + 1 =>
      ifHeadP (FrontTok.op ")") (pureP [])
        (bindP (parseFieldF fuel)
          (fun x => (bindP
                (optHeadP (FrontTok.op ",") (opP ","))
                (fun _ => mapP (x :: ·)
                  (parseParamsF fuel)))))
/-- The `forge` field list after the opening `{`,
    semicolon-separated, stopping at `}`. -/
def parseForgeFieldsF : Nat → P (List FieldDecl)
  | 0 =>
      ifHeadP (FrontTok.op "}") (pureP []) failP
  | fuel + 1 =>
      ifHeadP (FrontTok.op "}") (pureP [])
        (bindP (parseFieldF fuel)
          (fun x => (bindP
                (optHeadP (FrontTok.op ";") (opP ";"))
                (fun _ => mapP (x :: ·)
                  (parseForgeFieldsF fuel)))))
/-- One enum variant: a name with an optional
    parenthesized payload type list. -/
def parseVariantF : Nat → P (String × List TyName)
  | 0 => failP
  | fuel + 1 =>
      bindP identP
        (fun name =>
          mapP (fun o => (name, o.getD []))
            (optHeadP (FrontTok.op "(")
              (bindP (opP "(")
                (fun _ => bindP (parseTyListF fuel)
                  (fun tys =>
                    mapP (fun _ => tys) (opP ")"))))))
/-- The variant list after the opening `{`,
    comma-separated, stopping at `}`. -/
def parseVariantsF : Nat → P (List (String × List TyName))
  | 0 =>
      ifHeadP (FrontTok.op "}") (pureP []) failP
  | fuel + 1 =>
      ifHeadP (FrontTok.op "}") (pureP [])
        (bindP (parseVariantF fuel)
          (fun x => (bindP
                (optHeadP (FrontTok.op ",") (opP ","))
                (fun _ => mapP (x :: ·)
                  (parseVariantsF fuel)))))
/-- One method, mirroring `parse_method_decl`: the
    `pulse` form (generic, name optional) or the plain
    `name [(params)] [-> Type] [{ body }] [;]` form. -/
def parseMethodF : Nat → P Method
  | 0 => failP
  | fuel + 1 =>
      altP
        (bindP (keywordP "pulse")
          (fun _ =>
            bindP optIdentP
              (fun name =>
                bindP (parseTypeParamsF fuel)
                  (fun tparams =>
                    bindP
                      (optParamsP (parseParamsF fuel))
                      (fun params =>
                        bindP (optRetP fuel)
                          (fun ret =>
                            mapP
                              (fun body =>
                                ⟨name, tparams, params,
                                  ret, body⟩)
                              (optHeadP
                                (FrontTok.op "{")
                                (parseBlockF fuel))))))))
        (bindP identP
          (fun name =>
            bindP (optParamsP (parseParamsF fuel))
              (fun params =>
                bindP (optRetP fuel)
                  (fun ret =>
                    bindP
                      (optHeadP (FrontTok.op "{")
                        (parseBlockF fuel))
                      (fun body =>
                        mapP
                          (fun _ =>
                            ⟨some name, [], params, ret,
                              body⟩)
                          optSemiP)))))
/-- The method list after the opening `{`,
    semicolon-separated, stopping at `}`. -/
def parseMethodsF : Nat → P (List Method)
  | 0 =>
      ifHeadP (FrontTok.op "}") (pureP []) failP
  | fuel + 1 =>
      ifHeadP (FrontTok.op "}") (pureP [])
        (bindP (parseMethodF fuel)
          (fun x => (bindP
                (optHeadP (FrontTok.op ";") (opP ";"))
                (fun _ => mapP (x :: ·)
                  (parseMethodsF fuel)))))
/-- A block: `{` statements `}`. -/
def parseBlockF : Nat → P (List Stmt)
  | 0 => failP
  | fuel + 1 =>
      bindP (opP "{")
        (fun _ => bindP (parseStmtsF fuel)
          (fun ss => mapP (fun _ => ss) (opP "}")))
/-- A statement sequence stopping at `}` (the closing
    brace itself is the caller's). -/
def parseStmtsF : Nat → P (List Stmt)
  | 0 =>
      ifHeadP (FrontTok.op "}") (pureP []) failP
  | fuel + 1 =>
      ifHeadP (FrontTok.op "}") (pureP [])
        (bindP (parseStmtF fuel)
          (fun x => (mapP (x :: ·) (parseStmtsF fuel))))
/-- The `elif` chain of an `if` statement. -/
def parseElifsF : Nat → P (List (LExpr × List Stmt))
  | 0 => pureP []
  | fuel + 1 =>
      ifHeadP (FrontTok.keyword "elif")
        (bindP (keywordP "elif")
          (fun _ => bindP (exprP fuel 0)
            (fun cond =>
              bindP (parseBlockF fuel)
                (fun body =>
                  mapP ((cond, body) :: ·)
                    (parseElifsF fuel)))))
        (pureP [])
/-- One statement, mirroring the modelled arms of
    `parse_stmt`: leading semicolons are skipped, the
    keyword forms dispatch on their keyword, and
    anything else is an expression statement. -/
def parseStmtF : Nat → P Stmt
  | 0 => failP
  | fuel + 1 =>
      ifHeadP (FrontTok.op ";")
        (
            bindP (opP ";") (fun _ => parseStmtF fuel)
        )
        (ifHeadP (FrontTok.keyword "atom")
        (
            bindP (keywordP "atom")
              (fun _ => bindP identP
                (fun name =>
                  bindP (optTyAnnotP fuel)
                    (fun ty =>
                      bindP (optInitP fuel)
                        (fun init =>
                          bindP optSemiP
                            (fun _ =>
                              pureP
                                (Stmt.atom name ty init))))))
        )
        (ifHeadP (FrontTok.keyword "shadow")
        (
            bindP (keywordP "shadow")
              (fun _ => bindP identP
                (fun name =>
                  bindP (optTyAnnotP fuel)
                    (fun ty =>
                      bindP (optInitP fuel)
                        (fun init =>
                          bindP optSemiP
                            (fun _ =>
                              pureP
                                (Stmt.shadow name ty
                                  init))))))
        )
        (ifHeadP (FrontTok.keyword "const")
        (
            bindP (keywordP "const")
              (fun _ => bindP identP
                (fun name =>
                  bindP (optTyAnnotP fuel)
                    (fun ty =>
                      bindP (opP "=")
                        (fun _ => bindP (exprP fuel 0)
                          (fun init =>
                            bindP optSemiP
                              (fun _ =>
                                pureP
                                  (Stmt.constDecl name ty
                                    init)))))))
        )
        (ifHeadP (FrontTok.keyword "global")
        (
            bindP (keywordP "global")
              (fun _ => bindP identP
                (fun name =>
                  bindP (opP "=")
                    (fun _ => bindP (exprP fuel 0)
                      (fun init =>
                        pureP (Stmt.global name init)))))
        )
        (ifHeadP (FrontTok.keyword "flux")
        (
            bindP (keywordP "flux")
              (fun _ => bindP identP
                (fun name =>
                  bindP (optTyAnnotP fuel)
                    (fun ty =>
                      bindP (optInitP fuel)
                        (fun init =>
                          bindP optSemiP
                            (fun _ =>
                              pureP
                                (Stmt.flux name ty init))))))
        )
        (ifHeadP (FrontTok.keyword "if")
        (
            bindP (keywordP "if")
              (fun _ => bindP (exprP fuel 0)
                (fun cond =>
                  bindP (parseBlockF fuel)
                    (fun thenBody =>
                      bindP (parseElifsF fuel)
                        (fun elifs =>
                          mapP
                            (fun elseBody =>
                              Stmt.ifStmt cond thenBody
                                elifs elseBody)
                            (optHeadP
                              (FrontTok.keyword "else")
                              (bindP (keywordP "else")
                                (fun _ =>
                                  parseBlockF fuel)))))))
        )
        (ifHeadP (FrontTok.keyword "while")
        (
            bindP (keywordP "while")
              (fun _ => bindP (exprP fuel 0)
                (fun cond =>
                  mapP (Stmt.whileStmt cond)
                    (parseBlockF fuel)))
        )
        (ifHeadP (FrontTok.keyword "for")
        (
            bindP (keywordP "for")
              (fun _ => bindP identP
                (fun var =>
                  bindP (keywordP "in")
                    (fun _ => bindP (exprP fuel 0)
                      (fun iter =>
                        mapP (Stmt.forStmt var iter)
                          (parseBlockF fuel)))))
        )
        (ifHeadP (FrontTok.keyword "return")
        (
            bindP (keywordP "return")
              (fun _ =>
                bindP
                  (altP (mapP some (exprP fuel 0))
                    (pureP none))
                  (fun value =>
                    bindP optSemiP
                      (fun _ =>
                        pureP (Stmt.returnStmt value))))
        )
        (ifHeadP (FrontTok.keyword "break")
        (
            bindP (keywordP "break")
              (fun _ => mapP (fun _ => Stmt.breakStmt)
                optSemiP)
        )
        (ifHeadP (FrontTok.keyword "continue")
        (
            bindP (keywordP "continue")
              (fun _ => mapP (fun _ => Stmt.continueStmt)
                optSemiP)
        )
        (ifHeadP (FrontTok.keyword "beam")
        (
            bindP (keywordP "beam")
              (fun _ => bindP (exprP fuel 0)
                (fun e =>
                  bindP optSemiP
                    (fun _ => pureP (Stmt.beam e))))
        )
        (ifHeadP (FrontTok.keyword "use")
        (
            bindP (keywordP "use")
              (fun _ => bindP (parseUsePathF fuel)
                (fun path =>
                  bindP optSemiP
                    (fun _ =>
                      pureP (Stmt.useDecl path))))
        )
        (ifHeadP (FrontTok.keyword "pulse")
        (
            mapP Stmt.decl (parseDeclF fuel)
        )
        (ifHeadP (FrontTok.keyword "async")
        (
            mapP Stmt.decl (parseDeclF fuel)
        )
        (ifHeadP (FrontTok.keyword "forge")
        (
            mapP Stmt.decl (parseDeclF fuel)
        )
        (ifHeadP (FrontTok.keyword "enum")
        (
            mapP Stmt.decl (parseDeclF fuel)
        )
        (ifHeadP (FrontTok.keyword "realm")
        (
            mapP Stmt.decl (parseDeclF fuel)
        )
        (ifHeadP (FrontTok.keyword "nexus")
        (
            mapP Stmt.decl (parseDeclF fuel)
        )
        (ifHeadP (FrontTok.keyword "impl")
        (
            mapP Stmt.decl (parseDeclF fuel)
        )
        (ifHeadP (FrontTok.keyword "extern")
        (
            mapP Stmt.decl (parseDeclF fuel)
        )
        (
            bindP (exprP fuel 0)
              (fun e =>
                bindP optSemiP
                  (fun _ => pureP (Stmt.exprStmt e)))
        )
      )))))))))))))))))))))
/-- One declaration, mirroring the modelled
    declaration parsers. -/
def parseDeclF : Nat → P Decl
  | 0 => failP
  | fuel + 1 =>
      ifHeadP (FrontTok.keyword "async")
        (
            bindP (keywordP "async")
              (fun _ =>
                mapP
                  (fun d =>
                    match d with
                    | Decl.pulse _ name tparams params ret
                        body =>
                        Decl.pulse true name tparams params
                          ret body
                    | d => d)
                  (parseDeclF fuel))
        )
        (ifHeadP (FrontTok.keyword "pulse")
        (
            bindP (keywordP "pulse")
              (fun _ =>
                bindP optIdentP
                  (fun name =>
                    bindP (parseTypeParamsF fuel)
                      (fun tparams =>
                        bindP
                          (optParamsP (parseParamsF fuel))
                          (fun params =>
                            bindP (optRetP fuel)
                              (fun ret =>
                                mapP
                                  (fun body =>
                                    Decl.pulse false name
                                      tparams params ret
                                      body)
                                  (optHeadP
                                    (FrontTok.op "{")
                                    (parseBlockF
                                      fuel)))))))
        )
        (ifHeadP (FrontTok.keyword "forge")
        (
            bindP (keywordP "forge")
              (fun _ =>
                bindP identP
                  (fun name =>
                    bindP (parseTypeParamsF fuel)
                      (fun tparams =>
                        bindP (opP "{")
                          (fun _ =>
                            bindP
                              (parseForgeFieldsF fuel)
                              (fun fields =>
                                mapP
                                  (fun _ =>
                                    Decl.forge name tparams
                                      fields)
                                  (opP "}"))))))
        )
        (ifHeadP (FrontTok.keyword "enum")
        (
            bindP (keywordP "enum")
              (fun _ =>
                bindP identP
                  (fun name =>
                    bindP (parseTypeParamsF fuel)
                      (fun tparams =>
                        bindP (opP "{")
                          (fun _ =>
                            bindP (parseVariantsF fuel)
                              (fun variants =>
                                mapP
                                  (fun _ =>
                                    Decl.enumDecl name
                                      tparams variants)
                                  (opP "}"))))))
        )
        (ifHeadP (FrontTok.keyword "realm")
        (
            bindP (keywordP "realm")
              (fun _ =>
                bindP (parsePathSegsF fuel)
                  (fun path =>
                    mapP (Decl.realm path)
                      (parseBlockF fuel)))
        )
        (ifHeadP (FrontTok.keyword "nexus")
        (
            bindP (keywordP "nexus")
              (fun _ =>
                bindP identP
                  (fun name =>
                    bindP (opP "{")
                      (fun _ =>
                        bindP (parseMethodsF fuel)
                          (fun methods =>
                            mapP
                              (fun _ =>
                                Decl.nexus name methods)
                              (opP "}")))))
        )
        (ifHeadP (FrontTok.keyword "impl")
        (
            bindP (keywordP "impl")
              (fun _ =>
                bindP (parseTypeParamsF fuel)
                  (fun tparams =>
                    bindP (tyP fuel)
                      (fun first =>
                        bindP
                          (optHeadP
                            (FrontTok.keyword "for")
                            (bindP (keywordP "for")
                              (fun _ => tyP fuel)))
                          (fun second =>
                            bindP (opP "{")
                              (fun _ =>
                                bindP
                                  (parseMethodsF fuel)
                                  (fun methods =>
                                    mapP
                                      (fun _ =>
                                        match second with
                                        | some target =>
                                            Decl.implDecl
                                              tparams
                                              (some first)
                                              target methods
                                        | none =>
                                            Decl.implDecl
                                              tparams none
                                              first methods)
                                      (opP "}")))))))
        )
        (ifHeadP (FrontTok.keyword "extern")
        (
            bindP (keywordP "extern")
              (fun _ =>
                bindP optStringP
                  (fun abi =>
                    bindP (keywordP "pulse")
                      (fun _ =>
                        bindP identP
                          (fun name =>
                            bindP
                              (optParamsP
                                (parseParamsF fuel))
                              (fun params =>
                                bindP (optRetP fuel)
                                  (fun ret =>
                                    bindP optSemiP
                                      (fun _ =>
                                        pureP
                                          (Decl.externDecl
                                            abi name params
                                            ret))))))))
        )
        (
            failP
        )
      )))))))
/-- The full lambda form: `|params| [-> Type]` then a
    block body or a greedy expression body at
    `Prec::Assign`, mirroring `parse_lambda`. -/
def parseLambdaFullF : Nat → P BlockLambda
  | 0 => failP
  | fuel + 1 =>
      bindP
        (altP (mapP (fun _ => []) (opP "||"))
          (bindP (opP "|")
            (fun _ => parseLamParamsF fuel)))
        (fun params =>
          bindP (optRetP fuel)
            (fun ret =>
              bindP
                (optHeadP (FrontTok.op "{")
                  (parseBlockF fuel))
                (fun body =>
                  match body with
                  | some ss =>
                      pureP ⟨params, ret, LamBody.block ss⟩
                  | none =>
                      mapP
                        (fun e =>
                          ⟨params, ret, LamBody.expr e⟩)
                        (exprP fuel 1))))
end







/-- The declaration/block specifications at once, by
    fuel induction: every parser of the mutual block
    strictly advances or never goes backwards, leaves
    a suffix or split-`>>` remainder, and produces a
    well-formed tree. -/
theorem parseDeclBlock_aux : ∀ fuel : Nat,
    Spec (parseFieldF fuel) FieldWF ∧
    SpecW (parseParamsF fuel) (fun ps => ∀ f ∈ ps, FieldWF f) ∧
    SpecW (parseForgeFieldsF fuel) (fun ps => ∀ f ∈ ps, FieldWF f) ∧
    Spec (parseVariantF fuel) (fun _ => True) ∧
    SpecW (parseVariantsF fuel) (fun _ => True) ∧
    Spec (parseMethodF fuel) MethodWF ∧
    SpecW (parseMethodsF fuel) (fun ms => ∀ m ∈ ms, MethodWF m) ∧
    Spec (parseBlockF fuel) (fun ss => ∀ s ∈ ss, StmtWF s) ∧
    SpecW (parseStmtsF fuel) (fun ss => ∀ s ∈ ss, StmtWF s) ∧
    SpecW (parseElifsF fuel) (fun es => ∀ p ∈ es, ElifWF p) ∧
    Spec (parseStmtF fuel) StmtWF ∧
    Spec (parseDeclF fuel) DeclWF ∧
    Spec (parseLambdaFullF fuel) BlockLambdaWF := by
  intro fuel
  induction fuel with
  | zero =>
      refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ ,
        ?_ ⟩
      · simp only [parseFieldF]
        exact failP_spec
      · simp only [parseParamsF]
        exact ifHeadP_specW (pureP_specW (by simp)) failP_spec.toSpecW
      · simp only [parseForgeFieldsF]
        exact ifHeadP_specW (pureP_specW (by simp)) failP_spec.toSpecW
      · simp only [parseVariantF]
        exact failP_spec
      · simp only [parseVariantsF]
        exact ifHeadP_specW (pureP_specW trivial) failP_spec.toSpecW
      · simp only [parseMethodF]
        exact failP_spec
      · simp only [parseMethodsF]
        exact ifHeadP_specW (pureP_specW (by simp)) failP_spec.toSpecW
      · simp only [parseBlockF]
        exact failP_spec
      · simp only [parseStmtsF]
        exact ifHeadP_specW (pureP_specW (by simp)) failP_spec.toSpecW
      · simp only [parseElifsF]
        exact pureP_specW (by simp)
      · simp only [parseStmtF]
        exact failP_spec
      · simp only [parseDeclF]
        exact failP_spec
      · simp only [parseLambdaFullF]
        exact failP_spec
  | succ fuel ih =>
      obtain ⟨ihField, ihParams, ihForgeFields, ihVariant, ihVariants,
        ihMethod, ihMethods, ihBlock, ihStmts, ihElifs, ihStmt, ihDecl,
        ihLambda⟩ := ih
      refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ ,
        ?_ ⟩
      · simp only [parseFieldF]
        exact altP_spec (mapP_spec (keywordP_spec "self" ) (fun _ _ e he
          => by cases he)) (bindP_spec (identP_spec) (fun name _ =>
          bindP_specW (optTyAnnotP_specW fuel) (fun ty _ => bindP_specW
          (optInitP_specW fuel) (fun init hinit => pureP_specW hinit))))
      · simp only [parseParamsF]
        exact ifHeadP_specW (pureP_specW (by simp)) (bindP_spec (ihField)
          (fun x hx => bindP_specW (optHeadP_specW (opP_spec ","
          ).toSpecW) (fun _ _ => mapP_specW (f := (x :: ·)) ihParams (fun
          xs hxs y hy => by cases hy with | head => exact hx | tail _ hy => exact hxs y hy)))).toSpecW
      · simp only [parseForgeFieldsF]
        exact ifHeadP_specW (pureP_specW (by simp)) (bindP_spec (ihField)
          (fun x hx => bindP_specW (optHeadP_specW (opP_spec ";"
          ).toSpecW) (fun _ _ => mapP_specW (f := (x :: ·)) ihForgeFields
          (fun xs hxs y hy => by cases hy with | head => exact hx | tail _ hy => exact hxs y hy)))).toSpecW
      · simp only [parseVariantF]
        exact bindP_spec (identP_spec) (fun name _ => mapP_specW
          (optHeadP_specW (bindP_spec (opP_spec "(" ) (fun _ _ =>
          bindP_specW (parseTyListF_specW fuel) (fun tys _ => mapP_specW
          (opP_spec ")" ).toSpecW (fun _ _ => trivial)))).toSpecW) (fun _
          _ => trivial))
      · simp only [parseVariantsF]
        exact ifHeadP_specW (pureP_specW trivial) (bindP_spec (ihVariant)
          (fun x hx => bindP_specW (optHeadP_specW (opP_spec ","
          ).toSpecW) (fun _ _ => mapP_specW ihVariants (fun _ _ =>
          trivial)))).toSpecW
      · simp only [parseMethodF]
        exact altP_spec (bindP_spec (keywordP_spec "pulse" ) (fun _ _ =>
          bindP_specW (optIdentP_specW) (fun name _ => bindP_specW
          (parseTypeParamsF_specW fuel) (fun tparams _ => bindP_specW
          (optParamsP_specW ihParams) (fun params hparams => bindP_specW
          (optRetP_specW fuel) (fun ret _ => mapP_specW (optHeadP_specW
          ihBlock.toSpecW) (fun body hbody => MethodWF.mk hparams
          hbody))))))) (bindP_spec (identP_spec) (fun name _ =>
          bindP_specW (optParamsP_specW ihParams) (fun params hparams =>
          bindP_specW (optRetP_specW fuel) (fun ret _ => bindP_specW
          (optHeadP_specW ihBlock.toSpecW) (fun body hbody => mapP_specW
          optSemiP_specW (fun _ _ => MethodWF.mk hparams hbody))))))
      · simp only [parseMethodsF]
        exact ifHeadP_specW (pureP_specW (by simp)) (bindP_spec (ihMethod)
          (fun x hx => bindP_specW (optHeadP_specW (opP_spec ";"
          ).toSpecW) (fun _ _ => mapP_specW (f := (x :: ·)) ihMethods (fun
          xs hxs y hy => by cases hy with | head => exact hx | tail _ hy => exact hxs y hy)))).toSpecW
      · simp only [parseBlockF]
        exact bindP_spec (opP_spec "{" ) (fun _ _ => bindP_specW (ihStmts)
          (fun ss hss => mapP_specW (opP_spec "}" ).toSpecW (fun _ _ =>
          hss)))
      · simp only [parseStmtsF]
        exact ifHeadP_specW (pureP_specW (by simp)) (bindP_spec (ihStmt)
          (fun x hx => mapP_specW (f := (x :: ·)) ihStmts (fun xs hxs y hy
          => by cases hy with | head => exact hx | tail _ hy => exact hxs y hy))).toSpecW
      · simp only [parseElifsF]
        exact ifHeadP_specW (bindP_spec (keywordP_spec "elif" ) (fun _ _
          => Spec.toSpecW (bindP_spec (exprP_spec fuel 0) (fun cond hcond
          => Spec.toSpecW (bindP_spec (ihBlock) (fun body hbody =>
          mapP_specW (f := ((cond, body) :: ·)) ihElifs (fun elifs helifs
          p hp => by cases hp with | head => exact ElifWF.mk hcond hbody | tail _ hp => exact helifs p hp))))))).toSpecW
          (pureP_specW (by simp))
      · simp only [parseStmtF]
        exact ifHeadP_spec (bindP_spec (opP_spec ";" ) (fun _ _ =>
          ihStmt.toSpecW)) (ifHeadP_spec (bindP_spec (keywordP_spec "atom"
          ) (fun _ _ => Spec.toSpecW (bindP_spec (identP_spec) (fun name _
          => bindP_specW (optTyAnnotP_specW fuel) (fun ty _ => bindP_specW
          (optInitP_specW fuel) (fun init hinit => bindP_specW
          (optSemiP_specW) (fun _ _ => pureP_specW (StmtWF.atom
          hinit)))))))) (ifHeadP_spec (bindP_spec (keywordP_spec "shadow"
          ) (fun _ _ => Spec.toSpecW (bindP_spec (identP_spec) (fun name _
          => bindP_specW (optTyAnnotP_specW fuel) (fun ty _ => bindP_specW
          (optInitP_specW fuel) (fun init hinit => bindP_specW
          (optSemiP_specW) (fun _ _ => pureP_specW (StmtWF.shadow
          hinit)))))))) (ifHeadP_spec (bindP_spec (keywordP_spec "const" )
          (fun _ _ => Spec.toSpecW (bindP_spec (identP_spec) (fun name _
          => bindP_specW (optTyAnnotP_specW fuel) (fun ty _ =>
          Spec.toSpecW (bindP_spec (opP_spec "=" ) (fun _ _ =>
          Spec.toSpecW (bindP_spec (exprP_spec fuel 0) (fun init hinit =>
          bindP_specW (optSemiP_specW) (fun _ _ => pureP_specW
          (StmtWF.constDecl hinit))))))))))) (ifHeadP_spec (bindP_spec
          (keywordP_spec "global" ) (fun _ _ => Spec.toSpecW (bindP_spec
          (identP_spec) (fun name _ => Spec.toSpecW (bindP_spec (opP_spec
          "=" ) (fun _ _ => Spec.toSpecW (bindP_spec (exprP_spec fuel 0)
          (fun init hinit => pureP_specW (StmtWF.global hinit)))))))))
          (ifHeadP_spec (bindP_spec (keywordP_spec "flux" ) (fun _ _ =>
          Spec.toSpecW (bindP_spec (identP_spec) (fun name _ =>
          bindP_specW (optTyAnnotP_specW fuel) (fun ty _ => bindP_specW
          (optInitP_specW fuel) (fun init hinit => bindP_specW
          (optSemiP_specW) (fun _ _ => pureP_specW (StmtWF.flux
          hinit)))))))) (ifHeadP_spec (bindP_spec (keywordP_spec "if" )
          (fun _ _ => Spec.toSpecW (bindP_spec (exprP_spec fuel 0) (fun
          cond hcond => Spec.toSpecW (bindP_spec (ihBlock) (fun thenBody
          hthen => bindP_specW (ihElifs) (fun elifs helifs => mapP_specW
          (optHeadP_specW (bindP_spec (keywordP_spec "else" ) (fun _ _ =>
          ihBlock.toSpecW)).toSpecW) (fun elseBody helse => StmtWF.ifStmt
          hcond hthen helifs helse)))))))) (ifHeadP_spec (bindP_spec
          (keywordP_spec "while" ) (fun _ _ => Spec.toSpecW (bindP_spec
          (exprP_spec fuel 0) (fun cond hcond => Spec.toSpecW (mapP_spec
          (f := Stmt.whileStmt cond) ihBlock (fun body hbody =>
          StmtWF.whileStmt hcond hbody)))))) (ifHeadP_spec (bindP_spec
          (keywordP_spec "for" ) (fun _ _ => Spec.toSpecW (bindP_spec
          (identP_spec) (fun var _ => Spec.toSpecW (bindP_spec
          (keywordP_spec "in" ) (fun _ _ => Spec.toSpecW (bindP_spec
          (exprP_spec fuel 0) (fun iter hiter => Spec.toSpecW (mapP_spec
          (f := Stmt.forStmt var iter) ihBlock (fun body hbody =>
          StmtWF.forStmt hiter hbody)))))))))) (ifHeadP_spec (bindP_spec
          (keywordP_spec "return" ) (fun _ _ => bindP_specW (altP_specW
          (mapP_spec (exprP_spec fuel 0) (fun e he o ho => by injection ho with ho; rw [← ho]; exact he)).toSpecW
          (pureP_specW (fun e he => by cases he))) (fun value hvalue =>
          bindP_specW (optSemiP_specW) (fun _ _ => pureP_specW
          (StmtWF.returnStmt hvalue))))) (ifHeadP_spec (bindP_spec
          (keywordP_spec "break" ) (fun _ _ => mapP_specW optSemiP_specW
          (fun _ _ => StmtWF.breakStmt))) (ifHeadP_spec (bindP_spec
          (keywordP_spec "continue" ) (fun _ _ => mapP_specW
          optSemiP_specW (fun _ _ => StmtWF.continueStmt))) (ifHeadP_spec
          (bindP_spec (keywordP_spec "beam" ) (fun _ _ => Spec.toSpecW
          (bindP_spec (exprP_spec fuel 0) (fun e he => bindP_specW
          (optSemiP_specW) (fun _ _ => pureP_specW (StmtWF.beam he))))))
          (ifHeadP_spec (bindP_spec (keywordP_spec "use" ) (fun _ _ =>
          bindP_specW (parseUsePathF_specW fuel) (fun path _ =>
          bindP_specW (optSemiP_specW) (fun _ _ => pureP_specW
          (StmtWF.useDecl path))))) (ifHeadP_spec (mapP_spec ihDecl (fun d
          hd => StmtWF.decl hd)) (ifHeadP_spec (mapP_spec ihDecl (fun d hd
          => StmtWF.decl hd)) (ifHeadP_spec (mapP_spec ihDecl (fun d hd =>
          StmtWF.decl hd)) (ifHeadP_spec (mapP_spec ihDecl (fun d hd =>
          StmtWF.decl hd)) (ifHeadP_spec (mapP_spec ihDecl (fun d hd =>
          StmtWF.decl hd)) (ifHeadP_spec (mapP_spec ihDecl (fun d hd =>
          StmtWF.decl hd)) (ifHeadP_spec (mapP_spec ihDecl (fun d hd =>
          StmtWF.decl hd)) (ifHeadP_spec (mapP_spec ihDecl (fun d hd =>
          StmtWF.decl hd)) (bindP_spec (exprP_spec fuel 0) (fun e he =>
          bindP_specW (optSemiP_specW) (fun _ _ => pureP_specW
          (StmtWF.exprStmt he)))))))))))))))))))))))))
      · simp only [parseDeclF]
        exact ifHeadP_spec (bindP_spec (keywordP_spec "async" ) (fun _ _
          => Spec.toSpecW (mapP_spec ihDecl (fun d hd => by cases d <;> first | exact hd | (cases hd with | pulse h1 h2 => exact DeclWF.pulse h1 h2)))))
          (ifHeadP_spec (bindP_spec (keywordP_spec "pulse" ) (fun _ _ =>
          bindP_specW (optIdentP_specW) (fun name _ => bindP_specW
          (parseTypeParamsF_specW fuel) (fun tparams _ => bindP_specW
          (optParamsP_specW ihParams) (fun params hparams => bindP_specW
          (optRetP_specW fuel) (fun ret _ => mapP_specW (optHeadP_specW
          ihBlock.toSpecW) (fun body hbody => DeclWF.pulse hparams
          hbody))))))) (ifHeadP_spec (bindP_spec (keywordP_spec "forge" )
          (fun _ _ => Spec.toSpecW (bindP_spec (identP_spec) (fun name _
          => bindP_specW (parseTypeParamsF_specW fuel) (fun tparams _ =>
          Spec.toSpecW (bindP_spec (opP_spec "{" ) (fun _ _ => bindP_specW
          (ihForgeFields) (fun fields hfields => mapP_specW (opP_spec "}"
          ).toSpecW (fun _ _ => DeclWF.forge hfields)))))))))
          (ifHeadP_spec (bindP_spec (keywordP_spec "enum" ) (fun _ _ =>
          Spec.toSpecW (bindP_spec (identP_spec) (fun name _ =>
          bindP_specW (parseTypeParamsF_specW fuel) (fun tparams _ =>
          Spec.toSpecW (bindP_spec (opP_spec "{" ) (fun _ _ => bindP_specW
          (ihVariants) (fun variants _ => mapP_specW (opP_spec "}"
          ).toSpecW (fun _ _ => DeclWF.enumDecl name tparams
          variants))))))))) (ifHeadP_spec (bindP_spec (keywordP_spec
          "realm" ) (fun _ _ => Spec.toSpecW (bindP_spec
          (parsePathSegsF_spec fuel) (fun path _ => Spec.toSpecW
          (mapP_spec (f := Decl.realm path) ihBlock (fun body hbody =>
          DeclWF.realm hbody)))))) (ifHeadP_spec (bindP_spec
          (keywordP_spec "nexus" ) (fun _ _ => Spec.toSpecW (bindP_spec
          (identP_spec) (fun name _ => Spec.toSpecW (bindP_spec (opP_spec
          "{" ) (fun _ _ => bindP_specW (ihMethods) (fun methods hm =>
          mapP_specW (opP_spec "}" ).toSpecW (fun _ _ => DeclWF.nexus
          hm)))))))) (ifHeadP_spec (bindP_spec (keywordP_spec "impl" )
          (fun _ _ => bindP_specW (parseTypeParamsF_specW fuel) (fun
          tparams _ => Spec.toSpecW (bindP_spec (tyP_spec fuel) (fun first
          _ => bindP_specW (optHeadP_specW (bindP_spec (keywordP_spec
          "for" ) (fun _ _ => (tyP_spec fuel).toSpecW)).toSpecW) (fun
          second _ => Spec.toSpecW (bindP_spec (opP_spec "{" ) (fun _ _ =>
          bindP_specW (ihMethods) (fun methods hm => mapP_specW (opP_spec
          "}" ).toSpecW (fun _ _ => by cases second <;> exact DeclWF.implDecl hm))))))))))
          (ifHeadP_spec (bindP_spec (keywordP_spec "extern" ) (fun _ _ =>
          bindP_specW (optStringP_specW) (fun abi _ => Spec.toSpecW
          (bindP_spec (keywordP_spec "pulse" ) (fun _ _ => Spec.toSpecW
          (bindP_spec (identP_spec) (fun name _ => bindP_specW
          (optParamsP_specW ihParams) (fun params hparams => bindP_specW
          (optRetP_specW fuel) (fun ret _ => bindP_specW (optSemiP_specW)
          (fun _ _ => pureP_specW (DeclWF.externDecl hparams)))))))))))
          (failP_spec))))))))
      · simp only [parseLambdaFullF]
        exact bindP_spec (altP_spec (mapP_spec (opP_spec "||" ) (fun _ _
          => trivial)) (bindP_spec (opP_spec "|" ) (fun _ _ =>
          parseLamParamsF_specW fuel))) (fun params _ => bindP_specW
          (optRetP_specW fuel) (fun ret _ => bindP_specW (optHeadP_specW
          ihBlock.toSpecW) (fun body hbody => by cases body with | some ss => exact pureP_specW (fun s hs => hbody ss rfl s hs) | none => exact mapP_specW (exprP_spec fuel 1).toSpecW (fun e he => he))))

/-- A successful declaration parse strictly advances,
    leaves a suffix or split-`>>` remainder, and is
    well-formed, for every token list and fuel. -/
theorem parseDeclF_spec (fuel : Nat) :
    Spec (parseDeclF fuel) DeclWF :=
  (parseDeclBlock_aux fuel).2.2.2.2.2.2.2.2.2.2.2.1

/-- A successful statement parse strictly advances,
    leaves a suffix or split-`>>` remainder, and is
    well-formed, for every token list and fuel. -/
theorem parseStmtF_spec (fuel : Nat) :
    Spec (parseStmtF fuel) StmtWF :=
  (parseDeclBlock_aux fuel).2.2.2.2.2.2.2.2.2.2.1

/-- A successful block parse strictly advances,
    leaves a suffix or split-`>>` remainder, and every
    statement in it is well-formed. -/
theorem parseBlockF_spec (fuel : Nat) :
    Spec (parseBlockF fuel)
      (fun ss => ∀ s ∈ ss, StmtWF s) :=
  (parseDeclBlock_aux fuel).2.2.2.2.2.2.2.1

/-- A successful full-lambda parse (block or
    expression body) strictly advances, leaves a
    suffix or split-`>>` remainder, and is
    well-formed. -/
theorem parseLambdaFullF_spec (fuel : Nat) :
    Spec (parseLambdaFullF fuel) BlockLambdaWF :=
  (parseDeclBlock_aux fuel).2.2.2.2.2.2.2.2.2.2.2.2

/-- Shape: a generic pulse declaration:
    `pulse identity<T>(x: T) -> T { return x }`. -/
example :
    parseDeclF 60
        [FrontTok.keyword "pulse",
          FrontTok.ident "identity", FrontTok.op "<",
          FrontTok.ident "T", FrontTok.op ">",
          FrontTok.op "(", FrontTok.ident "x",
          FrontTok.op ":", FrontTok.ident "T",
          FrontTok.op ")", FrontTok.op "->",
          FrontTok.ident "T", FrontTok.op "{",
          FrontTok.keyword "return", FrontTok.ident "x",
          FrontTok.op "}"] =
      some (Decl.pulse false (some "identity")
        [⟨"T", []⟩]
        [⟨"x", some (TyName.named ["T"] []), none⟩]
        (some (TyName.named ["T"] []))
        (some [Stmt.returnStmt
          (some (LExpr.base (FrontExpr.var "x")))]),
        []) := rfl

/-- Shape: bounded type parameters with `+`-joined
    bounds: `pulse pick<T: Ord + Clone>(x: T) -> T
    { return x }`. -/
example :
    parseDeclF 60
        [FrontTok.keyword "pulse",
          FrontTok.ident "pick", FrontTok.op "<",
          FrontTok.ident "T", FrontTok.op ":",
          FrontTok.ident "Ord", FrontTok.op "+",
          FrontTok.ident "Clone", FrontTok.op ">",
          FrontTok.op "(", FrontTok.ident "x",
          FrontTok.op ":", FrontTok.ident "T",
          FrontTok.op ")", FrontTok.op "->",
          FrontTok.ident "T", FrontTok.op "{",
          FrontTok.keyword "return", FrontTok.ident "x",
          FrontTok.op "}"] =
      some (Decl.pulse false (some "pick")
        [⟨"T", ["Ord", "Clone"]⟩]
        [⟨"x", some (TyName.named ["T"] []), none⟩]
        (some (TyName.named ["T"] []))
        (some [Stmt.returnStmt
          (some (LExpr.base (FrontExpr.var "x")))]),
        []) := rfl

/-- Shape: a generic forge whose field type nests
    generic closers: `forge Pair<T> { inner:
    Vec<Vec<T>> }`, the lexed `>>` split by the inner
    type name. -/
example :
    parseDeclF 60
        [FrontTok.keyword "forge",
          FrontTok.ident "Pair", FrontTok.op "<",
          FrontTok.ident "T", FrontTok.op ">",
          FrontTok.op "{", FrontTok.ident "inner",
          FrontTok.op ":", FrontTok.ident "Vec",
          FrontTok.op "<", FrontTok.ident "Vec",
          FrontTok.op "<", FrontTok.ident "T",
          FrontTok.op ">>", FrontTok.op "}"] =
      some (Decl.forge "Pair" [⟨"T", []⟩]
        [⟨"inner",
          some (TyName.named ["Vec"]
            [TyName.named ["Vec"]
              [TyName.named ["T"] []]]), none⟩], []) := rfl

/-- Shape: a generic enum with payload and unit
    variants: `enum Option<T> { Some(T), None }`. -/
example :
    parseDeclF 60
        [FrontTok.keyword "enum",
          FrontTok.ident "Option", FrontTok.op "<",
          FrontTok.ident "T", FrontTok.op ">",
          FrontTok.op "{", FrontTok.ident "Some",
          FrontTok.op "(", FrontTok.ident "T",
          FrontTok.op ")", FrontTok.op ",",
          FrontTok.ident "None", FrontTok.op "}"] =
      some (Decl.enumDecl "Option" [⟨"T", []⟩]
        [("Some", [TyName.named ["T"] []]),
          ("None", [])], []) := rfl

/-- Shape: a generic inherent impl with a `self`
    method: `impl<T> Box<T> { get(self) -> T
    { return value } }` (a `self` receiver
    expression is the expression layer's gap, not
    this layer's). -/
example :
    parseDeclF 80
        [FrontTok.keyword "impl", FrontTok.op "<",
          FrontTok.ident "T", FrontTok.op ">",
          FrontTok.ident "Box", FrontTok.op "<",
          FrontTok.ident "T", FrontTok.op ">",
          FrontTok.op "{", FrontTok.ident "get",
          FrontTok.op "(", FrontTok.keyword "self",
          FrontTok.op ")", FrontTok.op "->",
          FrontTok.ident "T", FrontTok.op "{",
          FrontTok.keyword "return",
          FrontTok.ident "value", FrontTok.op "}",
          FrontTok.op "}"] =
      some (Decl.implDecl [⟨"T", []⟩] none
        (TyName.named ["Box"] [TyName.named ["T"] []])
        [⟨some "get", [],
          [⟨"self", none, none⟩],
          some (TyName.named ["T"] []),
          some [Stmt.returnStmt
            (some (LExpr.base
              (FrontExpr.var "value")))]⟩],
        []) := rfl

/-- Shape: a nexus impl on a primitive:
    `impl Ord for int { compare(self, other: int)
    -> int { return 0 } }`. -/
example :
    parseDeclF 80
        [FrontTok.keyword "impl",
          FrontTok.ident "Ord", FrontTok.keyword "for",
          FrontTok.keyword "int", FrontTok.op "{",
          FrontTok.ident "compare", FrontTok.op "(",
          FrontTok.keyword "self", FrontTok.op ",",
          FrontTok.ident "other", FrontTok.op ":",
          FrontTok.keyword "int", FrontTok.op ")",
          FrontTok.op "->", FrontTok.keyword "int",
          FrontTok.op "{", FrontTok.keyword "return",
          FrontTok.intLit "0" "", FrontTok.op "}",
          FrontTok.op "}"] =
      some (Decl.implDecl []
        (some (TyName.named ["Ord"] []))
        (TyName.named ["int"] [])
        [⟨some "compare", [],
          [⟨"self", none, none⟩,
            ⟨"other",
              some (TyName.named ["int"] []), none⟩],
          some (TyName.named ["int"] []),
          some [Stmt.returnStmt
            (some (LExpr.base
              (FrontExpr.intLit 0)))]⟩], []) := rfl

/-- Shape: a nexus with an abstract method:
    `nexus Ord { compare(self, other: int) -> int; }`. -/
example :
    parseDeclF 60
        [FrontTok.keyword "nexus",
          FrontTok.ident "Ord", FrontTok.op "{",
          FrontTok.ident "compare", FrontTok.op "(",
          FrontTok.keyword "self", FrontTok.op ",",
          FrontTok.ident "other", FrontTok.op ":",
          FrontTok.keyword "int", FrontTok.op ")",
          FrontTok.op "->", FrontTok.keyword "int",
          FrontTok.op ";", FrontTok.op "}"] =
      some (Decl.nexus "Ord"
        [⟨some "compare", [],
          [⟨"self", none, none⟩,
            ⟨"other",
              some (TyName.named ["int"] []), none⟩],
          some (TyName.named ["int"] []), none⟩],
        []) := rfl

/-- Shape: a qualified realm grouping declarations:
    `realm AeonCoreX::Capsid { pulse main()
    { beam 1 } }`. -/
example :
    parseDeclF 80
        [FrontTok.keyword "realm",
          FrontTok.ident "AeonCoreX",
          FrontTok.op "::", FrontTok.ident "Capsid",
          FrontTok.op "{", FrontTok.keyword "pulse",
          FrontTok.ident "main", FrontTok.op "(",
          FrontTok.op ")", FrontTok.op "{",
          FrontTok.keyword "beam",
          FrontTok.intLit "1" "", FrontTok.op "}",
          FrontTok.op "}"] =
      some (Decl.realm ["AeonCoreX", "Capsid"]
        [Stmt.decl (Decl.pulse false (some "main") []
          [] none
          (some [Stmt.beam
            (LExpr.base (FrontExpr.intLit 1))]))],
        []) := rfl

/-- Shape: an async pulse and a default parameter
    value: `async pulse greet(name: str = "hi")`. -/
example :
    parseDeclF 60
        [FrontTok.keyword "async",
          FrontTok.keyword "pulse",
          FrontTok.ident "greet", FrontTok.op "(",
          FrontTok.ident "name", FrontTok.op ":",
          FrontTok.keyword "str", FrontTok.op "=",
          FrontTok.stringLit "hi", FrontTok.op ")"] =
      some (Decl.pulse true (some "greet") []
        [⟨"name", some (TyName.named ["str"] []),
          some (LExpr.base
            (FrontExpr.stringLit "hi"))⟩]
        none none, []) := rfl

/-- Shape: the single-signature extern form:
    `extern "C" pulse puts(s: str) -> int;`. -/
example :
    parseDeclF 60
        [FrontTok.keyword "extern",
          FrontTok.stringLit "C",
          FrontTok.keyword "pulse",
          FrontTok.ident "puts", FrontTok.op "(",
          FrontTok.ident "s", FrontTok.op ":",
          FrontTok.keyword "str", FrontTok.op ")",
          FrontTok.op "->", FrontTok.keyword "int",
          FrontTok.op ";"] =
      some (Decl.externDecl (some "C") "puts"
        [⟨"s", some (TyName.named ["str"] []), none⟩]
        (some (TyName.named ["int"] [])), []) := rfl

/-- Shape: a lambda block body, the form the
    expression layer leaves as a definite `none`:
    `|x: int| -> int { shadow y = x + 1; return y }`. -/
example :
    parseLambdaFullF 80
        [FrontTok.op "|", FrontTok.ident "x",
          FrontTok.op ":", FrontTok.keyword "int",
          FrontTok.op "|", FrontTok.op "->",
          FrontTok.keyword "int", FrontTok.op "{",
          FrontTok.keyword "shadow",
          FrontTok.ident "y", FrontTok.op "=",
          FrontTok.ident "x", FrontTok.op "+",
          FrontTok.intLit "1" "", FrontTok.op ";",
          FrontTok.keyword "return",
          FrontTok.ident "y", FrontTok.op "}"] =
      some (⟨[⟨"x",
          some (TyName.named ["int"] [])⟩],
        some (TyName.named ["int"] []),
        LamBody.block
          [Stmt.shadow "y" none
            (some (LExpr.binary "+"
              (LExpr.base (FrontExpr.var "x"))
              (LExpr.base (FrontExpr.intLit 1)))),
            Stmt.returnStmt
              (some (LExpr.base
                (FrontExpr.var "y")))]⟩, []) := rfl

/-- Shape: the expression-body lambda through the
    same parser: `|| 42`. -/
example :
    parseLambdaFullF 40
        [FrontTok.op "||", FrontTok.intLit "42" ""] =
      some (⟨[], none,
        LamBody.expr
          (LExpr.base (FrontExpr.intLit 42))⟩,
        []) := rfl

/-- Shape: `if`/`elif`/`else`, `while` and `for`
    statements in one body, semicolons optional:
    `pulse main() { if x { beam 1 } elif y
    { beam 2 } else { beam 3 } while x { break }
    for i in xs { continue } }`. -/
example :
    parseDeclF 120
        [FrontTok.keyword "pulse",
          FrontTok.ident "main", FrontTok.op "(",
          FrontTok.op ")", FrontTok.op "{",
          FrontTok.keyword "if", FrontTok.ident "x",
          FrontTok.op "{", FrontTok.keyword "beam",
          FrontTok.intLit "1" "", FrontTok.op "}",
          FrontTok.keyword "elif", FrontTok.ident "y",
          FrontTok.op "{", FrontTok.keyword "beam",
          FrontTok.intLit "2" "", FrontTok.op "}",
          FrontTok.keyword "else", FrontTok.op "{",
          FrontTok.keyword "beam",
          FrontTok.intLit "3" "", FrontTok.op "}",
          FrontTok.keyword "while", FrontTok.ident "x",
          FrontTok.op "{", FrontTok.keyword "break",
          FrontTok.op "}",
          FrontTok.keyword "for", FrontTok.ident "i",
          FrontTok.keyword "in", FrontTok.ident "xs",
          FrontTok.op "{",
          FrontTok.keyword "continue",
          FrontTok.op "}", FrontTok.op "}"] =
      some (Decl.pulse false (some "main") [] [] none
        (some
          [Stmt.ifStmt
              (LExpr.base (FrontExpr.var "x"))
              [Stmt.beam
                (LExpr.base (FrontExpr.intLit 1))]
              [(LExpr.base (FrontExpr.var "y"),
                [Stmt.beam
                  (LExpr.base (FrontExpr.intLit 2))])]
              (some [Stmt.beam
                (LExpr.base (FrontExpr.intLit 3))]),
            Stmt.whileStmt
              (LExpr.base (FrontExpr.var "x"))
              [Stmt.breakStmt],
            Stmt.forStmt "i"
              (LExpr.base (FrontExpr.var "xs"))
              [Stmt.continueStmt]]), []) := rfl

/-- Shape: a bare `return` before a statement
    keyword ends the return, as on the surface:
    `pulse main() { return beam "never" }` is a bare
    return followed by the beam statement. -/
example :
    parseDeclF 80
        [FrontTok.keyword "pulse",
          FrontTok.ident "main", FrontTok.op "(",
          FrontTok.op ")", FrontTok.op "{",
          FrontTok.keyword "return",
          FrontTok.keyword "beam",
          FrontTok.stringLit "never",
          FrontTok.op "}"] =
      some (Decl.pulse false (some "main") [] [] none
        (some [Stmt.returnStmt none,
          Stmt.beam
            (LExpr.base
              (FrontExpr.stringLit "never"))]),
        []) := rfl

/-- Shape: the split generic close leaves one `>`
    for an enclosing generic, as
    `expect_generic_close` rewrites the token. -/
example :
    parseTypeParamsF 20
        [FrontTok.op "<", FrontTok.ident "T",
          FrontTok.op ">>"] =
      some ([⟨"T", []⟩], [FrontTok.op ">"]) := rfl

/-- Shape: a `use` statement with a `::` path. -/
example :
    parseStmtF 40
        [FrontTok.keyword "use",
          FrontTok.ident "core", FrontTok.op "::",
          FrontTok.ident "types", FrontTok.op ";"] =
      some (Stmt.useDecl ["core", "::", "types"],
        []) := rfl

/-- Honest scope: tuple destructuring is outside
    this layer, a definite `none` where the surface
    parses `atom (lo, hi) = ...`. -/
example :
    parseStmtF 40
        [FrontTok.keyword "atom", FrontTok.op "(",
          FrontTok.ident "lo", FrontTok.op ",",
          FrontTok.ident "hi", FrontTok.op ")",
          FrontTok.op "=", FrontTok.ident "pair"] =
      none := rfl

end ParserDeclBlock

end XPhageCore
