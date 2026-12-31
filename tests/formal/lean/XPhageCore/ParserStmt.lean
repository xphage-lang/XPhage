/- XPhage formal core — ParserStmt: statement-form
   fragment (`probe`/`diverge` pattern matching and
   `vortex` try/catch).  New layer module; imports the
   declaration/block layer (ParserDecl) unchanged. -/

import XPhageCore.ParserDecl

namespace XPhageCore

/- ── Parser statement-form core ────────────────────────────

   The declaration/block layer mechanizes declarations
   and the statement forms `atom`/`shadow`/`const`/
   `global`/`flux`, `if`/`elif`/`else`, `while`,
   `for .. in`, `return`, `break`/`continue`, `beam`,
   `use`, expression statements and declarations as
   statements, and states honestly that the remaining
   statement forms stay outside it.  This layer takes
   two of those remaining forms: `probe`/`diverge`
   pattern matching and `vortex` (the surface
   try/catch statement — `vortex { body }` with an
   optional `catch`, `catch { body }` or
   `catch (e) { body }` clause; it is not a loop).

   `probe subject { diverge Pattern -> body … }`
   mirrors `parse_probe_stmt`: the subject is a full
   expression of the lambda/generics layer, each arm
   must start with `diverge` (the Rust-style
   `Pattern => body` form and a bare pattern are a
   definite `none` here, where the surface reports a
   diagnostic and recovers at the next arm), the arrow
   is `->` (a `=>` after `diverge Pattern` is likewise
   `none`, where the surface diagnoses and consumes
   it), and an arm body is a block, one statement of
   the modelled keyword forms (`beam`, `return`,
   `break`, `continue` — the surface also allows
   `bypass`, `scan`, `chronos`, `emit`, `quantum` and
   `yield` there, which stay outside), or an
   expression.  Patterns mirror the surface pattern
   grammar: a wildcard `_`, a bare binding name, a
   qualified enum-variant pattern (`Shape.Circle(r)`,
   `Geo::Shape::Circle(r)`, `Geo::Shape.Circle(r)` —
   `::`-joined segments with an optional final
   `.Variant`, payload bindings in parentheses when
   present), and literal patterns (string, integer and
   float with an optional leading `-`, char, `true`,
   `false`).  Semicolons between arms are skipped, as
   on the surface.

   `vortex` mirrors `parse_vortex_stmt`: a block, then
   an optional catch clause whose head is the plain
   identifier `catch` (not a keyword on the surface),
   with an optional parenthesised error-variable name
   (`catch (e)`, `catch ()` and bare `catch` are all
   accepted, as on the surface) and a catch block.
   Blocks in this layer are sequences of this layer's
   statements, so `probe` and `vortex` nest inside
   each other and inside arm blocks; every other
   statement is the declaration/block layer's own
   statement parser unchanged, so a `probe` nested
   inside an `if`/`while`/`for` body or a declaration
   body (whose blocks are that layer's statement
   lists) stays outside this layer.

   Each parser carries the declaration/block layer's
   specification (`Spec`/`SpecW`): a successful parse
   strictly advances (or never goes backwards, for the
   list forms), leaves a suffix or split-`>>`
   remainder, and produces a well-formed tree — every
   embedded expression well-formed, every nested
   statement, arm and catch block well-formed
   recursively, and every qualified pattern carrying
   at least two path segments.  Proved for every token
   list and fuel (`parseXStmtF_spec`,
   `parseXBlockF_spec`, `parsePatternF_spec`).

   Honest scope: this is the grammar of the two
   statement forms only.  Pattern exhaustiveness and
   usefulness, binding scope and types, the runtime
   matching and exception semantics, and the remaining
   statement forms (`quantum`, `scan`, `link`,
   `chronos`, `ether`, `synapse`, `matrix`, `emit`,
   `absorb`, `yield`, `unsafe`, `capsule`, `fusion`,
   `strand`, `bypass`) stay outside; where the surface
   error-recovers this model is a definite `none`, and
   a trailing comma in a binding list is accepted here
   as on the surface.  Not a whole-language claim; the
   limitations section stays.  Sources: Aho, Lam, Sethi
   & Ullman, *Compilers: Principles, Techniques, and
   Tools*, 2nd ed., 2007, §4.4 (recursive descent: one
   procedure per nonterminal, head-token dispatch with
   no backtracking once a branch commits); Maranget,
   "Compiling Pattern Matching to Good Decision
   Trees", *Proc. ACM SIGPLAN Workshop on ML*, 2008
   (the pattern/arm shape: a scrutinee tested against
   ordered clauses whose patterns bind payload names —
   the decision-tree compilation itself is not
   modelled here); The Rust Reference, "Patterns" and
   "`match` expressions" (literal patterns with an
   optional leading `-`, the wildcard `_`, enum-variant
   patterns binding payload fields); ECMA-262,
   §14.15 "The `try` Statement" (a try block with an
   optional catch clause carrying an optional binding
   identifier; the compiler also accepts a `finally`
   cleanup block after the catch clause — its
   completion semantics and XP2079 escape scan are
   mechanized in the Finally layer, while this
   layer's modelled fragment is the try/catch parse
   shape only).  The model
   and proofs are this project's own, no code copied. -/

namespace ParserStmtForms

open ParserDeclBlock
open ParserLambdaGenerics

/-- A `diverge` pattern, mirroring the surface pattern
    grammar: wildcard, bare binding, qualified
    enum-variant pattern with optional payload
    bindings, and the literal forms. -/
inductive Pattern where
  | wildcard
  | bind (name : String)
  | qualified (path : List String)
      (bindings : Option (List String))
  | stringLit (s : String)
  | intLit (neg : Bool) (s suffix : String)
  | floatLit (neg : Bool) (s suffix : String)
  | charLit (n : Nat)
  | boolLit (b : Bool)

/-- A well-formed pattern: a qualified pattern carries
    at least two path segments (an enum name and a
    variant, possibly realm-qualified). -/
inductive PatternWF : Pattern → Prop where
  | wildcard : PatternWF Pattern.wildcard
  | bind (name : String) : PatternWF (Pattern.bind name)
  | qualified {path : List String}
      {bindings : Option (List String)} :
      2 ≤ path.length →
      PatternWF (Pattern.qualified path bindings)
  | stringLit (s : String) :
      PatternWF (Pattern.stringLit s)
  | intLit (neg : Bool) (s suffix : String) :
      PatternWF (Pattern.intLit neg s suffix)
  | floatLit (neg : Bool) (s suffix : String) :
      PatternWF (Pattern.floatLit neg s suffix)
  | charLit (n : Nat) : PatternWF (Pattern.charLit n)
  | boolLit (b : Bool) : PatternWF (Pattern.boolLit b)

mutual
/-- A statement of this layer: a statement of the
    declaration/block layer, a `probe`, or a
    `vortex`. -/
inductive XStmt where
  | base (s : Stmt)
  | probe (subject : LExpr) (arms : List ProbeArm)
  | vortex (body : List XStmt)
      (catchVar : Option String)
      (catchBody : Option (List XStmt))
/-- One `diverge` arm: a pattern and its body. -/
structure ProbeArm where
  pattern : Pattern
  body : ArmBody
/-- An arm body: a block of this layer's statements,
    one modelled keyword statement, or an
    expression. -/
inductive ArmBody where
  | block (body : List XStmt)
  | stmt (s : Stmt)
  | expr (e : LExpr)
end

mutual
/-- A well-formed statement of this layer: the subject
    expression is well-formed and every arm, nested
    statement and catch block is well-formed
    recursively. -/
inductive XStmtWF : XStmt → Prop where
  | base {s : Stmt} :
      StmtWF s → XStmtWF (XStmt.base s)
  | probe {subject : LExpr} {arms : List ProbeArm} :
      LExprWF subject → (∀ a ∈ arms, ArmWF a) →
      XStmtWF (XStmt.probe subject arms)
  | vortex {body : List XStmt}
      {catchVar : Option String}
      {catchBody : Option (List XStmt)} :
      (∀ s ∈ body, XStmtWF s) →
      (∀ ss, catchBody = some ss →
        ∀ s ∈ ss, XStmtWF s) →
      XStmtWF (XStmt.vortex body catchVar catchBody)
/-- A well-formed arm body. -/
inductive ArmBodyWF : ArmBody → Prop where
  | block {body : List XStmt} :
      (∀ s ∈ body, XStmtWF s) →
      ArmBodyWF (ArmBody.block body)
  | stmt {s : Stmt} :
      StmtWF s → ArmBodyWF (ArmBody.stmt s)
  | expr {e : LExpr} :
      LExprWF e → ArmBodyWF (ArmBody.expr e)
/-- A well-formed arm. -/
inductive ArmWF : ProbeArm → Prop where
  | mk {a : ProbeArm} :
      PatternWF a.pattern → ArmBodyWF a.body →
      ArmWF a
end

/-- Match one integer literal token, returning its
    text and suffix. -/
def intTokP : P (String × String) :=
  fun toks =>
    match toks with
    | FrontTok.intLit s sfx :: rest => some ((s, sfx), rest)
    | _ => none

theorem intTokP_spec :
    Spec intTokP (fun _ => True) := by
  intro toks a rest h
  cases toks with
  | nil => simp [intTokP] at h
  | cons t toks =>
      by_cases ht : ∃ s sfx, t = FrontTok.intLit s sfx
      · obtain ⟨s, sfx, rfl⟩ := ht
        simp only [intTokP] at h
        injection h with h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact ⟨by simp,
          TokRemainder.suffix ⟨[_], rfl⟩, trivial⟩
      · have heq : intTokP (t :: toks) = none := by
          cases t <;> simp [intTokP] at ht ⊢
        rw [heq] at h
        cases h

/-- Match one float literal token, returning its text
    and suffix. -/
def floatTokP : P (String × String) :=
  fun toks =>
    match toks with
    | FrontTok.floatLit s sfx :: rest =>
        some ((s, sfx), rest)
    | _ => none

theorem floatTokP_spec :
    Spec floatTokP (fun _ => True) := by
  intro toks a rest h
  cases toks with
  | nil => simp [floatTokP] at h
  | cons t toks =>
      by_cases ht : ∃ s sfx, t = FrontTok.floatLit s sfx
      · obtain ⟨s, sfx, rfl⟩ := ht
        simp only [floatTokP] at h
        injection h with h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact ⟨by simp,
          TokRemainder.suffix ⟨[_], rfl⟩, trivial⟩
      · have heq : floatTokP (t :: toks) = none := by
          cases t <;> simp [floatTokP] at ht ⊢
        rw [heq] at h
        cases h

/-- Match one char literal token, returning its
    codepoint. -/
def charTokP : P Nat :=
  fun toks =>
    match toks with
    | FrontTok.charLit n :: rest => some (n, rest)
    | _ => none

theorem charTokP_spec :
    Spec charTokP (fun _ => True) := by
  intro toks a rest h
  cases toks with
  | nil => simp [charTokP] at h
  | cons t toks =>
      by_cases ht : ∃ n, t = FrontTok.charLit n
      · obtain ⟨n, rfl⟩ := ht
        simp only [charTokP] at h
        injection h with h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact ⟨by simp,
          TokRemainder.suffix ⟨[_], rfl⟩, trivial⟩
      · have heq : charTokP (t :: toks) = none := by
          cases t <;> simp [charTokP] at ht ⊢
        rw [heq] at h
        cases h

/-- The payload binding list inside a qualified
    pattern's parentheses: comma-separated names, a
    trailing comma accepted as on the surface, the
    empty list allowed. -/
def parseBindingsF : Nat → P (List String)
  | 0 => pureP []
  | fuel + 1 =>
      altP
        (bindP identP
          (fun x =>
            mapP (fun rest => x :: rest.getD [])
              (optHeadP (FrontTok.op ",")
                (bindP (opP ",")
                  (fun _ => parseBindingsF fuel)))))
        (pureP [])

theorem parseBindingsF_specW (fuel : Nat) :
    SpecW (parseBindingsF fuel) (fun _ => True) := by
  induction fuel with
  | zero =>
      simp only [parseBindingsF]
      exact pureP_specW trivial
  | succ fuel ih =>
      simp only [parseBindingsF]
      exact altP_specW
        (bindP_specW identP_spec.toSpecW
          (fun _ _ =>
            mapP_specW
              (optHeadP_specW
                (bindP_spec (opP_spec ",")
                  (fun _ _ => ih)).toSpecW)
              (fun _ _ => trivial)))
        (pureP_specW trivial)

/-- The qualified tail after a pattern's first
    segment: `::`-joined segments with an optional
    final `.Variant`, as the surface normalises
    `Geo::Shape::Circle` and `Geo::Shape.Circle` to
    the same qualified name.  A `.` segment ends the
    path, so `A.B.C` is not a pattern here, as on the
    surface. -/
def parseQualTailF : Nat → P (List String)
  | 0 => pureP []
  | fuel + 1 =>
      ifHeadP (FrontTok.op "::")
        (bindP (opP "::")
          (fun _ => bindP identP
            (fun seg =>
              mapP (seg :: ·) (parseQualTailF fuel))))
        (ifHeadP (FrontTok.op ".")
          (bindP (opP ".")
            (fun _ => mapP (fun seg => [seg]) identP))
          (pureP []))

theorem parseQualTailF_specW (fuel : Nat) :
    SpecW (parseQualTailF fuel) (fun _ => True) := by
  induction fuel with
  | zero =>
      simp only [parseQualTailF]
      exact pureP_specW trivial
  | succ fuel ih =>
      simp only [parseQualTailF]
      exact ifHeadP_specW
        (bindP_spec (opP_spec "::")
          (fun _ _ =>
            Spec.toSpecW
              (bindP_spec identP_spec
                (fun _ _ =>
                  mapP_specW ih
                    (fun _ _ => trivial))))).toSpecW
        (ifHeadP_specW
          (bindP_spec (opP_spec ".")
            (fun _ _ =>
              mapP_specW identP_spec.toSpecW
                (fun _ _ => trivial))).toSpecW
          (pureP_specW trivial))

/-- One `diverge` pattern. -/
def parsePatternF : Nat → P Pattern
  | 0 => failP
  | fuel + 1 =>
      altP
        (bindP identP
          (fun name =>
            bindP (parseQualTailF fuel)
              (fun tail =>
                match tail with
                | [] =>
                    pureP
                      (if name = "_" then Pattern.wildcard
                       else Pattern.bind name)
                | _ :: _ =>
                    mapP
                      (fun bindings =>
                        Pattern.qualified (name :: tail)
                          bindings)
                      (optHeadP (FrontTok.op "(")
                        (bindP (opP "(")
                          (fun _ =>
                            bindP (parseBindingsF fuel)
                              (fun bs =>
                                mapP (fun _ => bs)
                                  (opP ")"))))))))
        (altP (mapP Pattern.stringLit stringP)
          (altP
            (mapP (fun p => Pattern.intLit false p.1 p.2)
              intTokP)
            (altP
              (mapP
                (fun p => Pattern.floatLit false p.1 p.2)
                floatTokP)
              (altP (mapP Pattern.charLit charTokP)
                (altP
                  (mapP (fun _ => Pattern.boolLit true)
                    (keywordP "true"))
                  (altP
                    (mapP (fun _ => Pattern.boolLit false)
                      (keywordP "false"))
                    (bindP (opP "-")
                      (fun _ =>
                        altP
                          (mapP
                            (fun p =>
                              Pattern.intLit true p.1 p.2)
                            intTokP)
                          (mapP
                            (fun p =>
                              Pattern.floatLit true p.1 p.2)
                            floatTokP)))))))))

/-- A successful pattern parse strictly advances,
    leaves a suffix or split-`>>` remainder, and is
    well-formed, for every token list and fuel. -/
theorem parsePatternF_spec (fuel : Nat) :
    Spec (parsePatternF fuel) PatternWF := by
  cases fuel with
  | zero =>
      simp only [parsePatternF]
      exact failP_spec
  | succ fuel =>
      simp only [parsePatternF]
      refine altP_spec ?_ ?_
      · refine bindP_spec identP_spec (fun name _ => ?_)
        refine bindP_specW (parseQualTailF_specW fuel)
          (fun tail _ => ?_)
        cases tail with
        | nil =>
            by_cases hname : name = "_"
            · rw [if_pos hname]
              exact pureP_specW PatternWF.wildcard
            · rw [if_neg hname]
              exact pureP_specW (PatternWF.bind name)
        | cons seg tail =>
            exact mapP_specW
              (optHeadP_specW
                (bindP_spec (opP_spec "(")
                  (fun _ _ =>
                    bindP_specW (parseBindingsF_specW fuel)
                      (fun _ _ =>
                        mapP_specW (opP_spec ")").toSpecW
                          (fun _ _ => trivial)))).toSpecW)
              (fun _ _ => PatternWF.qualified (by simp))
      · refine altP_spec ?_ ?_
        · exact mapP_spec stringP_spec
            (fun s _ => PatternWF.stringLit s)
        · refine altP_spec ?_ ?_
          · exact mapP_spec intTokP_spec
              (fun p _ => PatternWF.intLit false p.1 p.2)
          · refine altP_spec ?_ ?_
            · exact mapP_spec floatTokP_spec
                (fun p _ =>
                  PatternWF.floatLit false p.1 p.2)
            · refine altP_spec ?_ ?_
              · exact mapP_spec charTokP_spec
                  (fun n _ => PatternWF.charLit n)
              · refine altP_spec ?_ ?_
                · exact mapP_spec (keywordP_spec "true")
                    (fun _ _ => PatternWF.boolLit true)
                · refine altP_spec ?_ ?_
                  · exact mapP_spec (keywordP_spec "false")
                      (fun _ _ => PatternWF.boolLit false)
                  · refine bindP_spec (opP_spec "-")
                      (fun _ _ => ?_)
                    exact (altP_spec
                      (mapP_spec intTokP_spec
                        (fun p _ =>
                          PatternWF.intLit true p.1 p.2))
                      (mapP_spec floatTokP_spec
                        (fun p _ =>
                          PatternWF.floatLit true p.1
                            p.2))).toSpecW

mutual
/-- One statement of this layer: leading semicolons
    are skipped, `probe` and `vortex` dispatch on
    their keyword, and anything else is a statement of
    the declaration/block layer. -/
def parseXStmtF : Nat → P XStmt
  | 0 => failP
  | fuel + 1 =>
      ifHeadP (FrontTok.op ";")
        (bindP (opP ";") (fun _ => parseXStmtF fuel))
        (ifHeadP (FrontTok.keyword "probe")
          (bindP (keywordP "probe")
            (fun _ => bindP (exprP fuel 0)
              (fun subject => bindP (opP "{")
                (fun _ => bindP (parseArmsF fuel)
                  (fun arms =>
                    mapP
                      (fun _ => XStmt.probe subject arms)
                      (opP "}"))))))
          (ifHeadP (FrontTok.keyword "vortex")
            (bindP (keywordP "vortex")
              (fun _ => bindP (parseXBlockF fuel)
                (fun body =>
                  mapP
                    (fun clause =>
                      match clause with
                      | some (var, catchBody) =>
                          XStmt.vortex body var
                            (some catchBody)
                      | none =>
                          XStmt.vortex body none none)
                    (optHeadP (FrontTok.ident "catch")
                      (parseCatchF fuel)))))
            (mapP XStmt.base (ParserDeclBlock.parseStmtF fuel))))
/-- A block of this layer: `{` statements `}`. -/
def parseXBlockF : Nat → P (List XStmt)
  | 0 => failP
  | fuel + 1 =>
      bindP (opP "{")
        (fun _ => bindP (parseXStmtsF fuel)
          (fun ss => mapP (fun _ => ss) (opP "}")))
/-- A statement sequence stopping at `}` (the closing
    brace itself is the caller's). -/
def parseXStmtsF : Nat → P (List XStmt)
  | 0 =>
      ifHeadP (FrontTok.op "}") (pureP []) failP
  | fuel + 1 =>
      ifHeadP (FrontTok.op "}") (pureP [])
        (bindP (parseXStmtF fuel)
          (fun x =>
            mapP (x :: ·) (parseXStmtsF fuel)))
/-- The arm sequence of a `probe`, stopping at `}`;
    semicolons between arms are skipped, as on the
    surface. -/
def parseArmsF : Nat → P (List ProbeArm)
  | 0 =>
      ifHeadP (FrontTok.op "}") (pureP []) failP
  | fuel + 1 =>
      ifHeadP (FrontTok.op "}") (pureP [])
        (ifHeadP (FrontTok.op ";")
          (bindP (opP ";") (fun _ => parseArmsF fuel))
          (bindP (parseArmF fuel)
            (fun arm =>
              mapP (arm :: ·) (parseArmsF fuel))))
/-- One `diverge` arm: `diverge Pattern -> body`, an
    optional trailing semicolon. -/
def parseArmF : Nat → P ProbeArm
  | 0 => failP
  | fuel + 1 =>
      bindP (keywordP "diverge")
        (fun _ => bindP (parsePatternF fuel)
          (fun pattern => bindP (opP "->")
            (fun _ => bindP (parseArmBodyF fuel)
              (fun body => bindP optSemiP
                (fun _ => pureP ⟨pattern, body⟩)))))
/-- An arm body: a block, one modelled keyword
    statement, or an expression. -/
def parseArmBodyF : Nat → P ArmBody
  | 0 => failP
  | fuel + 1 =>
      ifHeadP (FrontTok.op "{")
        (mapP ArmBody.block (parseXBlockF fuel))
        (ifHeadP (FrontTok.keyword "beam")
          (mapP ArmBody.stmt (ParserDeclBlock.parseStmtF fuel))
          (ifHeadP (FrontTok.keyword "return")
            (mapP ArmBody.stmt (ParserDeclBlock.parseStmtF fuel))
            (ifHeadP (FrontTok.keyword "break")
              (mapP ArmBody.stmt (ParserDeclBlock.parseStmtF fuel))
              (ifHeadP (FrontTok.keyword "continue")
                (mapP ArmBody.stmt (ParserDeclBlock.parseStmtF fuel))
                (mapP ArmBody.expr (exprP fuel 0))))))
/-- A catch clause: the plain identifier `catch`, an
    optional parenthesised error-variable name, and a
    block. -/
def parseCatchF : Nat → P (Option String × List XStmt)
  | 0 => failP
  | fuel + 1 =>
      bindP (tokP (FrontTok.ident "catch"))
        (fun _ =>
          bindP
            (optHeadP (FrontTok.op "(")
              (bindP (opP "(")
                (fun _ => bindP optIdentP
                  (fun var =>
                    mapP (fun _ => var) (opP ")")))))
            (fun varOpt =>
              mapP
                (fun catchBody =>
                  ((match varOpt with
                    | some var => var
                    | none => none), catchBody))
                (parseXBlockF fuel)))
end

/-- The statement-form specifications at once, by fuel
    induction: every parser of the mutual block
    strictly advances or never goes backwards, leaves
    a suffix or split-`>>` remainder, and produces a
    well-formed tree. -/
theorem parseStmtForms_aux : ∀ fuel : Nat,
    Spec (parseXStmtF fuel) XStmtWF ∧
    SpecW (parseXStmtsF fuel)
      (fun ss => ∀ s ∈ ss, XStmtWF s) ∧
    Spec (parseXBlockF fuel)
      (fun ss => ∀ s ∈ ss, XStmtWF s) ∧
    SpecW (parseArmsF fuel)
      (fun arms => ∀ a ∈ arms, ArmWF a) ∧
    Spec (parseArmF fuel) ArmWF ∧
    Spec (parseArmBodyF fuel) ArmBodyWF ∧
    Spec (parseCatchF fuel)
      (fun clause => ∀ s ∈ clause.2, XStmtWF s) := by
  intro fuel
  induction fuel with
  | zero =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [parseXStmtF]
        exact failP_spec
      · simp only [parseXStmtsF]
        exact ifHeadP_specW (pureP_specW (by simp))
          failP_spec.toSpecW
      · simp only [parseXBlockF]
        exact failP_spec
      · simp only [parseArmsF]
        exact ifHeadP_specW (pureP_specW (by simp))
          failP_spec.toSpecW
      · simp only [parseArmF]
        exact failP_spec
      · simp only [parseArmBodyF]
        exact failP_spec
      · simp only [parseCatchF]
        exact failP_spec
  | succ fuel ih =>
      obtain ⟨ihXStmt, ihXStmts, ihXBlock, ihArms, ihArm,
        ihArmBody, ihCatch⟩ := ih
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [parseXStmtF]
        exact ifHeadP_spec
          (bindP_spec (opP_spec ";")
            (fun _ _ => ihXStmt.toSpecW))
          (ifHeadP_spec
            (bindP_spec (keywordP_spec "probe")
              (fun _ _ =>
                Spec.toSpecW
                  (bindP_spec (exprP_spec fuel 0)
                    (fun subject hsubject =>
                      Spec.toSpecW
                        (bindP_spec (opP_spec "{")
                          (fun _ _ =>
                            bindP_specW ihArms
                              (fun arms harms =>
                                mapP_specW
                                  (opP_spec "}").toSpecW
                                  (fun _ _ =>
                                    XStmtWF.probe hsubject
                                      harms))))))))
            (ifHeadP_spec
              (bindP_spec (keywordP_spec "vortex")
                (fun _ _ =>
                  bindP_specW ihXBlock.toSpecW
                    (fun body hbody =>
                      mapP_specW
                        (optHeadP_specW ihCatch.toSpecW)
                        (fun clause hclause => by
                          cases clause with
                          | none =>
                              exact XStmtWF.vortex hbody
                                (fun ss hss => by
                                  cases hss)
                          | some clause =>
                              obtain ⟨var, catchBody⟩ :=
                                clause
                              exact XStmtWF.vortex hbody
                                (fun ss hss => by
                                  injection hss with hss
                                  rw [← hss]
                                  exact hclause
                                    (var, catchBody)
                                    rfl)))))
              (mapP_spec (ParserDeclBlock.parseStmtF_spec fuel)
                (fun s hs => XStmtWF.base hs))))
      · simp only [parseXStmtsF]
        exact ifHeadP_specW (pureP_specW (by simp))
          (bindP_spec ihXStmt
            (fun x hx =>
              mapP_specW ihXStmts
                (fun xs hxs y hy => by
                  cases hy with
                  | head => exact hx
                  | tail _ hy => exact hxs y hy))).toSpecW
      · simp only [parseXBlockF]
        exact bindP_spec (opP_spec "{")
          (fun _ _ =>
            bindP_specW ihXStmts
              (fun ss hss =>
                mapP_specW (opP_spec "}").toSpecW
                  (fun _ _ => hss)))
      · simp only [parseArmsF]
        exact ifHeadP_specW (pureP_specW (by simp))
          (ifHeadP_specW
            (bindP_spec (opP_spec ";")
              (fun _ _ => ihArms)).toSpecW
            (bindP_spec ihArm
              (fun arm harm =>
                mapP_specW ihArms
                  (fun arms harms a ha => by
                    cases ha with
                    | head => exact harm
                    | tail _ ha =>
                        exact harms a ha))).toSpecW)
      · simp only [parseArmF]
        exact bindP_spec (keywordP_spec "diverge")
          (fun _ _ =>
            Spec.toSpecW
              (bindP_spec (parsePatternF_spec fuel)
                (fun pattern hpattern =>
                  Spec.toSpecW
                    (bindP_spec (opP_spec "->")
                      (fun _ _ =>
                        bindP_specW ihArmBody.toSpecW
                          (fun body hbody =>
                            bindP_specW optSemiP_specW
                              (fun _ _ =>
                                pureP_specW
                                  (ArmWF.mk hpattern
                                    hbody))))))))
      · simp only [parseArmBodyF]
        exact ifHeadP_spec
          (mapP_spec ihXBlock
            (fun body hbody => ArmBodyWF.block hbody))
          (ifHeadP_spec
            (mapP_spec (ParserDeclBlock.parseStmtF_spec fuel)
              (fun s hs => ArmBodyWF.stmt hs))
            (ifHeadP_spec
              (mapP_spec (ParserDeclBlock.parseStmtF_spec fuel)
                (fun s hs => ArmBodyWF.stmt hs))
              (ifHeadP_spec
                (mapP_spec (ParserDeclBlock.parseStmtF_spec fuel)
                  (fun s hs => ArmBodyWF.stmt hs))
                (ifHeadP_spec
                  (mapP_spec (ParserDeclBlock.parseStmtF_spec fuel)
                    (fun s hs => ArmBodyWF.stmt hs))
                  (mapP_spec (exprP_spec fuel 0)
                    (fun e he =>
                      ArmBodyWF.expr he))))))
      · simp only [parseCatchF]
        exact bindP_spec
          (tokP_spec (FrontTok.ident "catch"))
          (fun _ _ =>
            bindP_specW
              (optHeadP_specW
                (bindP_spec (opP_spec "(")
                  (fun _ _ =>
                    bindP_specW optIdentP_specW
                      (fun _ _ =>
                        mapP_specW (opP_spec ")").toSpecW
                          (fun _ _ =>
                            trivial)))).toSpecW)
              (fun _ _ =>
                mapP_specW ihXBlock.toSpecW
                  (fun catchBody hcatchBody s hs =>
                    hcatchBody s hs)))

/-- A successful statement-form parse strictly
    advances, leaves a suffix or split-`>>` remainder,
    and is well-formed, for every token list and
    fuel. -/
theorem parseXStmtF_spec (fuel : Nat) :
    Spec (parseXStmtF fuel) XStmtWF :=
  (parseStmtForms_aux fuel).1

/-- A successful block parse in this layer strictly
    advances, leaves a suffix or split-`>>` remainder,
    and every statement in it is well-formed, for
    every token list and fuel. -/
theorem parseXBlockF_spec (fuel : Nat) :
    Spec (parseXBlockF fuel)
      (fun ss => ∀ s ∈ ss, XStmtWF s) :=
  (parseStmtForms_aux fuel).2.2.1

/-- Shape: an enum `probe` with a payload-binding arm,
    a unit-variant arm and a wildcard arm:
    `probe shape { diverge Shape.Circle(r) -> beam r
    diverge Shape.Dot -> beam "dot" diverge _ ->
    beam "other" }`. -/
example :
    parseXStmtF 80
        [FrontTok.keyword "probe",
          FrontTok.ident "shape", FrontTok.op "{",
          FrontTok.keyword "diverge",
          FrontTok.ident "Shape", FrontTok.op ".",
          FrontTok.ident "Circle", FrontTok.op "(",
          FrontTok.ident "r", FrontTok.op ")",
          FrontTok.op "->",
          FrontTok.keyword "beam", FrontTok.ident "r",
          FrontTok.keyword "diverge",
          FrontTok.ident "Shape", FrontTok.op ".",
          FrontTok.ident "Dot", FrontTok.op "->",
          FrontTok.keyword "beam",
          FrontTok.stringLit "dot",
          FrontTok.keyword "diverge",
          FrontTok.ident "_", FrontTok.op "->",
          FrontTok.keyword "beam",
          FrontTok.stringLit "other",
          FrontTok.op "}"] =
      some (XStmt.probe
        (LExpr.base (FrontExpr.var "shape"))
        [⟨Pattern.qualified ["Shape", "Circle"]
            (some ["r"]),
          ArmBody.stmt (Stmt.beam
            (LExpr.base (FrontExpr.var "r")))⟩,
         ⟨Pattern.qualified ["Shape", "Dot"] none,
          ArmBody.stmt (Stmt.beam
            (LExpr.base (FrontExpr.stringLit "dot")))⟩,
         ⟨Pattern.wildcard,
          ArmBody.stmt (Stmt.beam
            (LExpr.base
              (FrontExpr.stringLit "other")))⟩],
        []) := rfl

/-- Shape: literal patterns with a block arm body and
    expression arm bodies, a realm-qualified pattern
    with two bindings, and a bare binding pattern:
    `probe n { diverge -1 -> { beam "neg" }
    diverge true -> 1 diverge "x" -> 2
    diverge Geo::Shape::Rect(w, h) -> w
    diverge other -> other }`. -/
example :
    parseXStmtF 100
        [FrontTok.keyword "probe",
          FrontTok.ident "n", FrontTok.op "{",
          FrontTok.keyword "diverge", FrontTok.op "-",
          FrontTok.intLit "1" "", FrontTok.op "->",
          FrontTok.op "{",
          FrontTok.keyword "beam",
          FrontTok.stringLit "neg", FrontTok.op "}",
          FrontTok.op ";",
          FrontTok.keyword "diverge",
          FrontTok.keyword "true", FrontTok.op "->",
          FrontTok.intLit "1" "",
          FrontTok.keyword "diverge",
          FrontTok.stringLit "x", FrontTok.op "->",
          FrontTok.intLit "2" "",
          FrontTok.keyword "diverge",
          FrontTok.ident "Geo", FrontTok.op "::",
          FrontTok.ident "Shape", FrontTok.op "::",
          FrontTok.ident "Rect", FrontTok.op "(",
          FrontTok.ident "w", FrontTok.op ",",
          FrontTok.ident "h", FrontTok.op ")",
          FrontTok.op "->", FrontTok.ident "w",
          FrontTok.keyword "diverge",
          FrontTok.ident "other", FrontTok.op "->",
          FrontTok.ident "other",
          FrontTok.op "}"] =
      some (XStmt.probe
        (LExpr.base (FrontExpr.var "n"))
        [⟨Pattern.intLit true "1" "",
          ArmBody.block
            [XStmt.base (Stmt.beam
              (LExpr.base
                (FrontExpr.stringLit "neg")))]⟩,
         ⟨Pattern.boolLit true,
          ArmBody.expr
            (LExpr.base (FrontExpr.intLit 1))⟩,
         ⟨Pattern.stringLit "x",
          ArmBody.expr
            (LExpr.base (FrontExpr.intLit 2))⟩,
         ⟨Pattern.qualified ["Geo", "Shape", "Rect"]
            (some ["w", "h"]),
          ArmBody.expr
            (LExpr.base (FrontExpr.var "w"))⟩,
         ⟨Pattern.bind "other",
          ArmBody.expr
            (LExpr.base (FrontExpr.var "other"))⟩],
        []) := rfl

/-- Shape: a `vortex` with a named catch variable and
    a `probe` nested in the try block:
    `vortex { probe x { diverge _ -> beam 1 } }
    catch (e) { beam e }`. -/
example :
    parseXStmtF 80
        [FrontTok.keyword "vortex", FrontTok.op "{",
          FrontTok.keyword "probe",
          FrontTok.ident "x", FrontTok.op "{",
          FrontTok.keyword "diverge",
          FrontTok.ident "_", FrontTok.op "->",
          FrontTok.keyword "beam",
          FrontTok.intLit "1" "", FrontTok.op "}",
          FrontTok.op "}",
          FrontTok.ident "catch", FrontTok.op "(",
          FrontTok.ident "e", FrontTok.op ")",
          FrontTok.op "{",
          FrontTok.keyword "beam", FrontTok.ident "e",
          FrontTok.op "}"] =
      some (XStmt.vortex
        [XStmt.probe (LExpr.base (FrontExpr.var "x"))
          [⟨Pattern.wildcard,
            ArmBody.stmt (Stmt.beam
              (LExpr.base (FrontExpr.intLit 1)))⟩]]
        (some "e")
        (some [XStmt.base (Stmt.beam
          (LExpr.base (FrontExpr.var "e")))]),
        []) := rfl

/-- Shape: a `vortex` with no catch clause, followed
    by a base statement in the same block:
    `{ vortex { beam 1 } beam 2 }`. -/
example :
    parseXBlockF 60
        [FrontTok.op "{",
          FrontTok.keyword "vortex", FrontTok.op "{",
          FrontTok.keyword "beam",
          FrontTok.intLit "1" "", FrontTok.op "}",
          FrontTok.keyword "beam",
          FrontTok.intLit "2" "", FrontTok.op "}"] =
      some ([XStmt.vortex
          [XStmt.base (Stmt.beam
            (LExpr.base (FrontExpr.intLit 1)))]
          none none,
        XStmt.base (Stmt.beam
          (LExpr.base (FrontExpr.intLit 2)))],
        []) := rfl

/-- Shape: a bare `catch` with no parenthesised
    variable: `vortex { beam 1 } catch { beam 0 }`. -/
example :
    parseXStmtF 60
        [FrontTok.keyword "vortex", FrontTok.op "{",
          FrontTok.keyword "beam",
          FrontTok.intLit "1" "", FrontTok.op "}",
          FrontTok.ident "catch", FrontTok.op "{",
          FrontTok.keyword "beam",
          FrontTok.intLit "0" "", FrontTok.op "}"] =
      some (XStmt.vortex
        [XStmt.base (Stmt.beam
          (LExpr.base (FrontExpr.intLit 1)))]
        none
        (some [XStmt.base (Stmt.beam
          (LExpr.base (FrontExpr.intLit 0)))]),
        []) := rfl

/-- Honest scope: an arm without `diverge` is a
    definite `none` here, where the surface reports
    that probe arms are written `diverge Pattern ->
    ...` and recovers at the next arm. -/
example :
    parseXStmtF 60
        [FrontTok.keyword "probe",
          FrontTok.ident "x", FrontTok.op "{",
          FrontTok.ident "Shape", FrontTok.op ".",
          FrontTok.ident "Dot", FrontTok.op "->",
          FrontTok.keyword "beam",
          FrontTok.intLit "1" "", FrontTok.op "}"] =
      none := rfl

/-- Honest scope: `diverge Pattern => body` is a
    definite `none` here, where the surface diagnoses
    `probe arms use ->, not =>` and still parses the
    arm body. -/
example :
    parseXStmtF 60
        [FrontTok.keyword "probe",
          FrontTok.ident "x", FrontTok.op "{",
          FrontTok.keyword "diverge",
          FrontTok.ident "_", FrontTok.op "=>",
          FrontTok.keyword "beam",
          FrontTok.intLit "1" "", FrontTok.op "}"] =
      none := rfl

end ParserStmtForms

end XPhageCore
