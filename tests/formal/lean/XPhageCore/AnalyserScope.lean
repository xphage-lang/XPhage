/- XPhage formal core — AnalyserScope: name
   resolution, lexical scopes and shadowing.
   New layer module; imports the analyser
   placeholder layer (XP3021) above it. -/

import XPhageCore.AnalyserPlaceholder

namespace XPhageCore

/- ── Analyser scope core: resolution and shadowing ──

   Research grounding (ideas in XPhage's own form, no
   code copied): Néron, Tolmach, Visser & Wachsmuth,
   "A Theory of Name Resolution", ESOP 2015 — name
   resolution as a separate, specifiable step:
   declarations live in scopes, scopes nest, and a
   reference resolves to the visible declaration,
   with inner declarations hiding outer ones; this
   layer is that calculus specialised to XPhage's
   scope chain (a stack of frames, innermost first,
   no import edges).  Levenshtein, "Binary codes
   capable of correcting deletions, insertions, and
   reversals", Doklady 163(4), 1965 (English
   translation Soviet Physics–Doklady 10(8), 1966),
   for the insertion/deletion/substitution distance
   behind "did you mean"; Wagner & Fischer, "The
   String-to-String Correction Problem", JACM
   21(1), 1974, for the dynamic-programming
   recurrence the C++ table fills.  Pnueli, Siegel
   & Singerman, TACAS 1998, grounds the linkage
   table below, as in the join, loan and
   placeholder layers.

   Why this gap, and why it is honestly provable:
   the loan and placeholder layers left the C++
   solver's front half unmechanized — name
   resolution, scopes/shadowing, callee summaries,
   place-suffix construction and lambda capture
   regions.  Of those, resolution is the foundation
   the others stand on (a shadowed loan is a
   distinct loan only because resolution says so),
   and reading `symbol_table.hpp` it is a pure
   data structure: a chain of name-to-symbol frames,
   declare replacing in the innermost frame, lookup
   walking outward, push/pop following blocks, and
   `suggest_similar` scanning the visible symbols
   by edit distance.  The diagnostic rules that
   read it (`check_identifier`, the XP2020 warning
   in `check_stmt`, callee resolution) are pure
   functions of the lookup result.  Callee
   summaries, place suffixes and lambda capture
   regions stay for later chunks.

   What this layer adds: the scope chain itself
   (`ScopeChain`, innermost frame first, root last)
   with declare/lookup/lookup-local/push/pop as the
   C++ `SymbolTable` computes them; the XP2020
   same-frame shadowing warning (nested shadowing
   and the root frame never warn); identifier use
   resolution (XP2001 unresolved, XP2062 a
   non-global variable from another boundary,
   XP2066 an initializer naming its own binding
   with no previous binding to see); callee
   resolution (XP2002, XP2003); a block-structured
   statement walk in the analyser's order
   (initializer resolved before the binding exists,
   then the warning, then replacement; block
   declarations do not survive the block); and
   `suggest_similar` with its edit distance,
   threshold `max 2 (length / 3)`, kind filter,
   exact-name exclusion and closest-wins fold,
   plus the variable-then-function suggestion
   order of `check_identifier`.

   Headline facts, proved for every chain, frame
   and name: resolution is innermost-first (the
   first frame declaring a name wins and every
   frame inside it does not declare it —
   `chainLookup_split`, with the converse);
   unresolved exactly when no frame declares the
   name; declaring replaces in the innermost frame
   and leaves every other name's resolution
   untouched; pushing a frame changes no
   resolution, and popping a block restores
   resolution exactly, whatever was declared
   inside, so sibling blocks cannot see each
   other; the root frame is never popped; frame
   names stay duplicate-free under declare; the
   edit distance is zero exactly on equal names,
   symmetric, bounded by the longer length and
   below by the length difference; a suggestion is
   always a visible, same-kind, non-target name
   within threshold at minimal distance among
   candidates, and no suggestion exactly when no
   candidate is within threshold.

   Honest scope: the root frame's contents are an
   input — the declaration-collection pass that
   registers top-level pulses, forges, enums and
   globals before bodies are checked (so a pulse
   is callable before its textual declaration) is
   not mechanized, and neither are duplicate
   top-level definitions (XP2010/XP2011), module
   and realm paths, method and field resolution,
   type-name resolution, or the boundary/global-
   storage classification itself (the entry fields
   are inputs; which declarations get global
   storage is the analyser's).  A closure-typed
   variable is callable in the C++ analyser through
   its type; the entry here carries no type, so
   callee resolution models function entries only
   and XP2003 for the rest.  Within one frame the
   C++ suggestion walk is unordered_map order, so
   equal-distance ties there are not a language
   guarantee; here ties keep the earlier list
   entry, the same strict-`<` rule.  Edit distance
   is over characters; the C++ table is over bytes,
   which agree on the ASCII identifiers the corpus
   uses.  Callee summaries, place-suffix
   construction and lambda capture regions remain
   unmechanized.  The linkage table ties generated
   program shapes to the real C++ analyser; that is
   a corpus differential over those shapes, not a
   refinement proof over all programs.  Not a
   whole-language or Rust-level claim; the
   limitations section stays. -/


inductive SymKind where
  | variable | function | type | module | enumKind
  deriving DecidableEq, Repr

structure SymEntry where
  name : String
  kind : SymKind
  boundary : Nat
  globalStorage : Bool
  tag : Nat
  deriving DecidableEq, Repr

abbrev ScopeFrame := List SymEntry
abbrev ScopeChain := List ScopeFrame

def frameLookup : ScopeFrame → String → Option SymEntry
  | [], _ => none
  | e :: rest, name =>
      if e.name = name then some e else frameLookup rest name

def declareFrame (e : SymEntry) (f : ScopeFrame) : ScopeFrame :=
  e :: f.filter (fun x => x.name != e.name)

def chainLookup : ScopeChain → String → Option SymEntry
  | [], _ => none
  | f :: rest, name =>
      match frameLookup f name with
      | some e => some e
      | none => chainLookup rest name

def lookupLocal : ScopeChain → String → Option SymEntry
  | [], _ => none
  | f :: _, name => frameLookup f name

def pushScope (chain : ScopeChain) : ScopeChain := [] :: chain

def popScope : ScopeChain → ScopeChain
  | [] => []
  | [f] => [f]
  | _ :: rest => rest

def declareSym (e : SymEntry) : ScopeChain → ScopeChain
  | [] => [[e]]
  | f :: rest => declareFrame e f :: rest

def atRoot (chain : ScopeChain) : Bool := chain.length == 1

def shadowWarn (chain : ScopeChain) (name : String) : Bool :=
  !atRoot chain && (lookupLocal chain name).isSome

def visibleEntries (chain : ScopeChain) : List SymEntry :=
  chain.flatten

theorem frameLookup_cons_self {e : SymEntry} {f : ScopeFrame} :
    frameLookup (e :: f) e.name = some e := by
  simp [frameLookup]

theorem frameLookup_cons_ne {e : SymEntry} {f : ScopeFrame}
    {name : String} (h : e.name ≠ name) :
    frameLookup (e :: f) name = frameLookup f name := by
  simp [frameLookup, h]

theorem frameLookup_eq_none_iff {f : ScopeFrame} {name : String} :
    frameLookup f name = none ↔ ∀ e ∈ f, e.name ≠ name := by
  induction f with
  | nil => simp [frameLookup]
  | cons e rest ih =>
      by_cases h : e.name = name
      · simp [frameLookup, h]
      · simp only [frameLookup, ite_eq_right h]
        rw [ih]
        constructor
        · intro hall x hx
          cases hx with
          | head => exact h
          | tail _ hx => exact hall x hx
        · intro hall x hx
          exact hall x (List.mem_cons_of_mem _ hx)

theorem frameLookup_eq_some_name {f : ScopeFrame} {name : String}
    {e : SymEntry} (h : frameLookup f name = some e) :
    e ∈ f ∧ e.name = name := by
  induction f with
  | nil => simp [frameLookup] at h
  | cons x rest ih =>
      by_cases hx : x.name = name
      · simp [frameLookup, hx] at h
        subst h
        exact ⟨List.mem_cons_self, hx⟩
      · rw [frameLookup_cons_ne hx] at h
        obtain ⟨hmem, hname⟩ := ih h
        exact ⟨List.mem_cons_of_mem _ hmem, hname⟩

theorem frameLookup_split {f : ScopeFrame} {name : String}
    {e : SymEntry} (h : frameLookup f name = some e) :
    ∃ pre post, f = pre ++ e :: post ∧
      ∀ x ∈ pre, x.name ≠ name := by
  induction f with
  | nil => simp [frameLookup] at h
  | cons x rest ih =>
      by_cases hx : x.name = name
      · simp [frameLookup, hx] at h
        subst h
        exact ⟨[], rest, rfl, by simp⟩
      · rw [frameLookup_cons_ne hx] at h
        obtain ⟨pre, post, hsplit, hpre⟩ := ih h
        refine ⟨x :: pre, post, by simp [hsplit], ?_⟩
        intro y hy
        cases hy with
        | head => exact hx
        | tail _ hy => exact hpre y hy

theorem frameLookup_of_split {pre post : ScopeFrame}
    {e : SymEntry} {name : String} (hname : e.name = name)
    (hpre : ∀ x ∈ pre, x.name ≠ name) :
    frameLookup (pre ++ e :: post) name = some e := by
  induction pre with
  | nil => simp [frameLookup, hname]
  | cons x rest ih =>
      have hx : x.name ≠ name := hpre x (List.mem_cons_self)
      simp only [List.cons_append]
      rw [frameLookup_cons_ne hx]
      exact ih (fun y hy => hpre y (List.mem_cons_of_mem _ hy))

theorem mem_declareFrame {e x : SymEntry} {f : ScopeFrame} :
    x ∈ declareFrame e f ↔
      x = e ∨ (x ∈ f ∧ x.name ≠ e.name) := by
  unfold declareFrame
  simp only [List.mem_cons, List.mem_filter]
  constructor
  · rintro (rfl | ⟨hmem, hne⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨hmem, ?_⟩
      intro h
      rw [h] at hne
      simp at hne
  · rintro (rfl | ⟨hmem, hne⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨hmem, by simp [hne]⟩

theorem frameLookup_declareFrame_self {e : SymEntry}
    {f : ScopeFrame} :
    frameLookup (declareFrame e f) e.name = some e := by
  simp [declareFrame, frameLookup]

theorem frameLookup_declareFrame_ne {e : SymEntry}
    {f : ScopeFrame} {name : String} (h : name ≠ e.name) :
    frameLookup (declareFrame e f) name =
      frameLookup f name := by
  unfold declareFrame
  rw [frameLookup_cons_ne (fun hh => h hh.symm)]
  induction f with
  | nil => rfl
  | cons x rest ih =>
      by_cases hx : x.name = e.name
      · have hfilter : (x :: rest).filter
            (fun y => y.name != e.name) =
            rest.filter (fun y => y.name != e.name) := by
          simp [hx]
        rw [hfilter, ih]
        by_cases hxn : x.name = name
        · exact absurd (hxn.symm.trans hx) h
        · rw [frameLookup_cons_ne hxn]
      · have hfilter : (x :: rest).filter
            (fun y => y.name != e.name) =
            x :: rest.filter (fun y => y.name != e.name) := by
          simp [hx]
        rw [hfilter]
        by_cases hxn : x.name = name
        · simp [frameLookup, hxn]
        · rw [frameLookup_cons_ne hxn, frameLookup_cons_ne hxn, ih]

theorem declareFrame_names_nodup {e : SymEntry} {f : ScopeFrame}
    (h : (f.map SymEntry.name).Nodup) :
    ((declareFrame e f).map SymEntry.name).Nodup := by
  unfold declareFrame
  simp only [List.map_cons]
  rw [List.nodup_cons]
  constructor
  · intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨x, hxmem, hxname⟩ := hmem
    rw [List.mem_filter] at hxmem
    have hne : x.name ≠ e.name := by
      intro hh
      rw [hh] at hxmem
      simp at hxmem
    exact hne hxname
  · have hsub : ((f.filter (fun x => x.name != e.name)).map
        SymEntry.name).Sublist (f.map SymEntry.name) :=
      List.Sublist.map _ List.filter_sublist
    exact hsub.nodup h

/- ── Scope chain: innermost-first resolution ── -/

theorem chainLookup_nil {name : String} :
    chainLookup [] name = none := rfl

theorem chainLookup_cons_some {f : ScopeFrame}
    {rest : ScopeChain} {name : String} {e : SymEntry}
    (h : frameLookup f name = some e) :
    chainLookup (f :: rest) name = some e := by
  simp [chainLookup, h]

theorem chainLookup_cons_none {f : ScopeFrame}
    {rest : ScopeChain} {name : String}
    (h : frameLookup f name = none) :
    chainLookup (f :: rest) name = chainLookup rest name := by
  simp [chainLookup, h]

/-- Resolution is innermost-first: the first frame
    (from the inside) that declares the name wins,
    and every frame inside it does not declare it.
    This is the hiding/shadowing rule. -/
theorem chainLookup_split {chain : ScopeChain}
    {name : String} {e : SymEntry}
    (h : chainLookup chain name = some e) :
    ∃ inner f outer, chain = inner ++ f :: outer ∧
      (∀ g ∈ inner, frameLookup g name = none) ∧
      frameLookup f name = some e := by
  induction chain with
  | nil =>
      have hnone : chainLookup ([] : ScopeChain) name =
          none := rfl
      rw [hnone] at h
      cases h
  | cons f rest ih =>
      by_cases hf : ∃ e', frameLookup f name = some e'
      · obtain ⟨e', he'⟩ := hf
        rw [chainLookup_cons_some he'] at h
        injection h with h
        subst h
        exact ⟨[], f, rest, rfl, by simp, he'⟩
      · have hnone : frameLookup f name = none := by
          cases hfl : frameLookup f name with
          | none => rfl
          | some e' => exact absurd ⟨e', hfl⟩ hf
        rw [chainLookup_cons_none hnone] at h
        obtain ⟨inner, g, outer, hsplit, hinner, hg⟩ := ih h
        refine ⟨f :: inner, g, outer, by simp [hsplit], ?_, hg⟩
        intro x hx
        cases hx with
        | head => exact hnone
        | tail _ hx => exact hinner x hx

theorem chainLookup_of_split {inner outer : ScopeChain}
    {f : ScopeFrame} {name : String} {e : SymEntry}
    (hinner : ∀ g ∈ inner, frameLookup g name = none)
    (hf : frameLookup f name = some e) :
    chainLookup (inner ++ f :: outer) name = some e := by
  induction inner with
  | nil => exact chainLookup_cons_some hf
  | cons g rest ih =>
      simp only [List.cons_append]
      rw [chainLookup_cons_none
        (hinner g List.mem_cons_self)]
      exact ih (fun x hx =>
        hinner x (List.mem_cons_of_mem _ hx))

theorem chainLookup_eq_none_iff {chain : ScopeChain}
    {name : String} :
    chainLookup chain name = none ↔
      ∀ f ∈ chain, frameLookup f name = none := by
  induction chain with
  | nil =>
      constructor
      · intro _ f hf
        cases hf
      · intro _
        rfl
  | cons f rest ih =>
      by_cases hf : ∃ e, frameLookup f name = some e
      · obtain ⟨e, he⟩ := hf
        rw [chainLookup_cons_some he]
        simp [he]
      · have hnone : frameLookup f name = none := by
          cases hfl : frameLookup f name with
          | none => rfl
          | some e => exact absurd ⟨e, hfl⟩ hf
        rw [chainLookup_cons_none hnone, ih]
        constructor
        · intro hall x hx
          cases hx with
          | head => exact hnone
          | tail _ hx => exact hall x hx
        · intro hall x hx
          exact hall x (List.mem_cons_of_mem _ hx)

theorem chainLookup_eq_some_visible {chain : ScopeChain}
    {name : String} {e : SymEntry}
    (h : chainLookup chain name = some e) :
    e ∈ visibleEntries chain ∧ e.name = name := by
  obtain ⟨inner, f, outer, hsplit, -, hf⟩ :=
    chainLookup_split h
  obtain ⟨hmem, hname⟩ := frameLookup_eq_some_name hf
  refine ⟨?_, hname⟩
  unfold visibleEntries
  rw [hsplit, List.mem_flatten]
  exact ⟨f, by simp, hmem⟩

theorem mem_visibleEntries {chain : ScopeChain}
    {e : SymEntry} :
    e ∈ visibleEntries chain ↔
      ∃ f ∈ chain, e ∈ f := by
  unfold visibleEntries
  rw [List.mem_flatten]

/- ── Push, pop, declare ── -/

theorem lookupLocal_push {chain : ScopeChain}
    {name : String} :
    lookupLocal (pushScope chain) name = none := rfl

theorem chainLookup_push {chain : ScopeChain}
    {name : String} :
    chainLookup (pushScope chain) name =
      chainLookup chain name := rfl

theorem popScope_pushScope {chain : ScopeChain}
    (h : chain ≠ []) :
    popScope (pushScope chain) = chain := by
  cases chain with
  | nil => exact absurd rfl h
  | cons f rest =>
      cases rest with
      | nil => rfl
      | cons g rest => rfl

theorem popScope_singleton {f : ScopeFrame} :
    popScope [f] = [f] := rfl

theorem popScope_ne_nil {chain : ScopeChain}
    (h : chain ≠ []) : popScope chain ≠ [] := by
  cases chain with
  | nil => exact absurd rfl h
  | cons f rest =>
      cases rest with
      | nil => simp [popScope]
      | cons g rest => simp [popScope]

theorem declareSym_ne_nil {e : SymEntry}
    {chain : ScopeChain} : declareSym e chain ≠ [] := by
  cases chain with
  | nil => simp [declareSym]
  | cons f rest => simp [declareSym]

theorem chainLookup_declareSym_self {e : SymEntry}
    {chain : ScopeChain} :
    chainLookup (declareSym e chain) e.name = some e := by
  cases chain with
  | nil =>
      exact chainLookup_cons_some frameLookup_cons_self
  | cons f rest =>
      exact chainLookup_cons_some
        frameLookup_declareFrame_self

theorem lookupLocal_declareSym_self {e : SymEntry}
    {chain : ScopeChain} :
    lookupLocal (declareSym e chain) e.name = some e := by
  cases chain with
  | nil => exact frameLookup_cons_self
  | cons f rest => exact frameLookup_declareFrame_self

theorem chainLookup_declareSym_ne {e : SymEntry}
    {chain : ScopeChain} {name : String}
    (h : name ≠ e.name) :
    chainLookup (declareSym e chain) name =
      chainLookup chain name := by
  cases chain with
  | nil =>
      rw [show declareSym e ([] : ScopeChain) = [[e]] from rfl]
      rw [chainLookup_cons_none (by
        simp [frameLookup,
          show e.name ≠ name from fun hh => h hh.symm])]
  | cons f rest =>
      show chainLookup (declareFrame e f :: rest) name = _
      by_cases hf : ∃ e', frameLookup f name = some e'
      · obtain ⟨e', he'⟩ := hf
        rw [chainLookup_cons_some he']
        apply chainLookup_cons_some
        rw [frameLookup_declareFrame_ne h]
        exact he'
      · have hnone : frameLookup f name = none := by
          cases hfl : frameLookup f name with
          | none => rfl
          | some e' => exact absurd ⟨e', hfl⟩ hf
        rw [chainLookup_cons_none hnone]
        apply chainLookup_cons_none
        rw [frameLookup_declareFrame_ne h]
        exact hnone

/-- Scope exit restores resolution exactly: whatever
    was declared in a pushed block, popping it makes
    every name resolve as it did before the block.
    Sibling blocks therefore cannot see each other. -/
theorem popScope_declareSym_pushScope {e : SymEntry}
    {chain : ScopeChain} (h : chain ≠ []) :
    popScope (declareSym e (pushScope chain)) = chain := by
  cases chain with
  | nil => exact absurd rfl h
  | cons f rest =>
      cases rest with
      | nil => rfl
      | cons g rest => rfl

theorem chainLookup_after_block {e : SymEntry}
    {chain : ScopeChain} (h : chain ≠ []) {name : String} :
    chainLookup
        (popScope (declareSym e (pushScope chain))) name =
      chainLookup chain name := by
  rw [popScope_declareSym_pushScope h]

/-- Redeclaring in the same frame replaces: the new
    declaration is what resolves, by tag. -/
theorem chainLookup_redeclare {e₁ e₂ : SymEntry}
    {chain : ScopeChain} (h : e₂.name = e₁.name) :
    chainLookup (declareSym e₂ (declareSym e₁ chain))
        e₁.name = some e₂ := by
  rw [← h]
  exact chainLookup_declareSym_self

/- ── The XP2020 shadowing warning ── -/

theorem shadowWarn_iff {chain : ScopeChain}
    {name : String} :
    shadowWarn chain name = true ↔
      atRoot chain = false ∧
        ∃ e, lookupLocal chain name = some e := by
  unfold shadowWarn
  cases atRoot chain <;>
    cases lookupLocal chain name <;> simp

/-- Shadowing an outer frame's name is not XP2020:
    the warning is same-frame only, and the root
    frame never warns (top-level declarations are
    collected by the earlier pass). -/
theorem shadowWarn_nested {f : ScopeFrame}
    {rest : ScopeChain} {name : String}
    (h : frameLookup f name = none) :
    shadowWarn (f :: rest) name = false := by
  unfold shadowWarn lookupLocal
  simp [h]

theorem shadowWarn_root {f : ScopeFrame} {name : String} :
    shadowWarn [f] name = false := by
  unfold shadowWarn atRoot
  simp


/- ── Identifier use: XP2001 / XP2062 / XP2066 ──

   `check_identifier` in typecheck.cpp: resolve
   innermost-first; a resolved variable with no
   global storage from another function-like
   boundary is XP2062; an unresolved name equal to
   the binding being declared (its initializer is
   checked before the binding exists) is XP2066;
   any other unresolved name is XP2001. -/

inductive UseOutcome where
  | ok (e : SymEntry)
  | notFound
  | crossBoundary (e : SymEntry)
  | selfCapture
  deriving DecidableEq, Repr

def resolveUse (chain : ScopeChain) (boundary : Nat)
    (declName : Option String) (name : String) :
    UseOutcome :=
  match chainLookup chain name with
  | some e =>
      if e.kind = .variable ∧ e.globalStorage = false ∧
          e.boundary ≠ boundary then
        .crossBoundary e
      else .ok e
  | none =>
      if declName = some name then .selfCapture
      else .notFound

def useCode : UseOutcome → Option Nat
  | .ok _ => none
  | .notFound => some 2001
  | .crossBoundary _ => some 2062
  | .selfCapture => some 2066

theorem resolveUse_ok_iff {chain : ScopeChain}
    {boundary : Nat} {declName : Option String}
    {name : String} {e : SymEntry} :
    resolveUse chain boundary declName name = .ok e ↔
      chainLookup chain name = some e ∧
        ¬ (e.kind = .variable ∧
          e.globalStorage = false ∧
          e.boundary ≠ boundary) := by
  unfold resolveUse
  cases h : chainLookup chain name with
  | none =>
      by_cases hd : declName = some name <;> simp [hd]
  | some e' =>
      by_cases hcond : e'.kind = .variable ∧
          e'.globalStorage = false ∧
          e'.boundary ≠ boundary <;> simp [hcond]
      · intro he
        subst he
        exact hcond
      · intro he
        subst he
        intro hk hg
        by_cases hb : e'.boundary = boundary
        · exact hb
        · exact absurd ⟨hk, hg, hb⟩ hcond

theorem resolveUse_crossBoundary_iff {chain : ScopeChain}
    {boundary : Nat} {declName : Option String}
    {name : String} {e : SymEntry} :
    resolveUse chain boundary declName name =
        .crossBoundary e ↔
      chainLookup chain name = some e ∧
        e.kind = .variable ∧
        e.globalStorage = false ∧
        e.boundary ≠ boundary := by
  unfold resolveUse
  cases h : chainLookup chain name with
  | none =>
      by_cases hd : declName = some name <;> simp [hd]
  | some e' =>
      by_cases hcond : e'.kind = .variable ∧
          e'.globalStorage = false ∧
          e'.boundary ≠ boundary <;> simp [hcond]
      · intro he
        subst he
        exact hcond
      · intro he
        subst he
        intro hk hg
        by_cases hb : e'.boundary = boundary
        · exact hb
        · exact absurd ⟨hk, hg, hb⟩ hcond

theorem resolveUse_notFound_iff {chain : ScopeChain}
    {boundary : Nat} {declName : Option String}
    {name : String} :
    resolveUse chain boundary declName name =
        .notFound ↔
      chainLookup chain name = none ∧
        declName ≠ some name := by
  unfold resolveUse
  cases h : chainLookup chain name with
  | none =>
      by_cases hd : declName = some name <;> simp [hd]
  | some e =>
      by_cases hcond : e.kind = .variable ∧
          e.globalStorage = false ∧
          e.boundary ≠ boundary <;> simp [hcond]

theorem resolveUse_selfCapture_iff {chain : ScopeChain}
    {boundary : Nat} {declName : Option String}
    {name : String} :
    resolveUse chain boundary declName name =
        .selfCapture ↔
      chainLookup chain name = none ∧
        declName = some name := by
  unfold resolveUse
  cases h : chainLookup chain name with
  | none =>
      by_cases hd : declName = some name <;> simp [hd]
  | some e =>
      by_cases hcond : e.kind = .variable ∧
          e.globalStorage = false ∧
          e.boundary ≠ boundary <;> simp [hcond]

/-- A global-storage binding crosses boundaries; a
    same-boundary local and a non-variable (a pulse
    name) are never XP2062. -/
theorem resolveUse_global_ok {chain : ScopeChain}
    {boundary : Nat} {declName : Option String}
    {name : String} {e : SymEntry}
    (h : chainLookup chain name = some e)
    (hg : e.globalStorage = true) :
    resolveUse chain boundary declName name = .ok e := by
  rw [resolveUse_ok_iff]
  exact ⟨h, by simp [hg]⟩

theorem resolveUse_sameBoundary_ok {chain : ScopeChain}
    {declName : Option String} {name : String}
    {e : SymEntry}
    (h : chainLookup chain name = some e) :
    resolveUse chain e.boundary declName name = .ok e := by
  rw [resolveUse_ok_iff]
  exact ⟨h, by simp⟩

/- ── Callee resolution: XP2002 / XP2003 ── -/

inductive CallOutcome where
  | ok (e : SymEntry)
  | notFound
  | notCallable (e : SymEntry)
  deriving DecidableEq, Repr

def resolveCall (chain : ScopeChain) (name : String) :
    CallOutcome :=
  match chainLookup chain name with
  | none => .notFound
  | some e =>
      if e.kind = .function then .ok e
      else .notCallable e

def callCode : CallOutcome → Option Nat
  | .ok _ => none
  | .notFound => some 2002
  | .notCallable _ => some 2003

theorem resolveCall_ok_iff {chain : ScopeChain}
    {name : String} {e : SymEntry} :
    resolveCall chain name = .ok e ↔
      chainLookup chain name = some e ∧
        e.kind = .function := by
  unfold resolveCall
  cases h : chainLookup chain name with
  | none => simp
  | some e' =>
      by_cases hk : e'.kind = .function <;> simp [hk]
      · intro he
        subst he
        exact hk
      · intro he
        subst he
        exact hk

theorem resolveCall_notFound_iff {chain : ScopeChain}
    {name : String} :
    resolveCall chain name = .notFound ↔
      chainLookup chain name = none := by
  unfold resolveCall
  cases h : chainLookup chain name with
  | none => simp
  | some e =>
      by_cases hk : e.kind = .function <;> simp [hk]

theorem resolveCall_notCallable_iff {chain : ScopeChain}
    {name : String} {e : SymEntry} :
    resolveCall chain name = .notCallable e ↔
      chainLookup chain name = some e ∧
        e.kind ≠ .function := by
  unfold resolveCall
  cases h : chainLookup chain name with
  | none => simp
  | some e' =>
      by_cases hk : e'.kind = .function <;> simp [hk]
      · intro he
        subst he
        exact hk
      · intro he
        subst he
        exact hk

/-- A variable shadowing a pulse name makes the call
    XP2003, not a call of the outer pulse: callee
    resolution is the same innermost-first lookup. -/
theorem resolveCall_shadowed {e : SymEntry}
    {chain : ScopeChain} (hk : e.kind ≠ .function) :
    resolveCall (declareSym e chain) e.name =
      .notCallable e := by
  rw [resolveCall_notCallable_iff]
  exact ⟨chainLookup_declareSym_self, hk⟩

/- ── The statement walk ──

   One block-structured walk over declarations,
   identifier uses, calls and nested blocks, in the
   analyser's order: a declaration's initializer
   name is resolved before the new binding is
   declared (so it sees the previous binding of the
   same name, or XP2066 when there is none), then
   the XP2020 same-frame warning, then the binding
   replaces any same-frame predecessor.  A block
   runs in a pushed frame and its declarations do
   not survive it.  Diagnostics are codes in
   emission order. -/

inductive ScopeStmt where
  | decl (e : SymEntry) (initName : Option String)
  | use (name : String)
  | call (name : String)
  | block (body : List ScopeStmt)
  deriving Repr

def runStmts (boundary : Nat) (chain : ScopeChain) :
    List ScopeStmt → ScopeChain × List Nat
  | [] => (chain, [])
  | .decl e initName :: rest =>
      let initCodes := match initName with
        | none => []
        | some n =>
            match useCode (resolveUse chain boundary
                (some e.name) n) with
            | none => []
            | some c => [c]
      let warnCodes :=
        if shadowWarn chain e.name then [2020] else []
      let (chain', codes) :=
        runStmts boundary (declareSym e chain) rest
      (chain', initCodes ++ warnCodes ++ codes)
  | .use name :: rest =>
      let codes := match useCode (resolveUse chain
          boundary none name) with
        | none => []
        | some c => [c]
      let (chain', restCodes) :=
        runStmts boundary chain rest
      (chain', codes ++ restCodes)
  | .call name :: rest =>
      let codes := match callCode
          (resolveCall chain name) with
        | none => []
        | some c => [c]
      let (chain', restCodes) :=
        runStmts boundary chain rest
      (chain', codes ++ restCodes)
  | .block body :: rest =>
      let (_, bodyCodes) :=
        runStmts boundary (pushScope chain) body
      let (chain', restCodes) :=
        runStmts boundary chain rest
      (chain', bodyCodes ++ restCodes)

theorem runStmts_nil {boundary : Nat} {chain : ScopeChain} :
    runStmts boundary chain [] = (chain, []) :=
  runStmts.eq_1 boundary chain

theorem runStmts_block_chain {boundary : Nat}
    {chain : ScopeChain} {body rest : List ScopeStmt} :
    (runStmts boundary chain (.block body :: rest)).1 =
      (runStmts boundary chain rest).1 := by
  rw [runStmts.eq_6]

theorem runStmts_decl_lookup {boundary : Nat}
    {chain : ScopeChain} {e : SymEntry}
    {initName : Option String} :
    chainLookup
        (runStmts boundary chain [.decl e initName]).1
        e.name = some e := by
  cases initName with
  | none =>
      rw [runStmts.eq_2, runStmts.eq_1]
      exact chainLookup_declareSym_self
  | some n =>
      rw [runStmts.eq_3, runStmts.eq_1]
      exact chainLookup_declareSym_self

/-- A name declared only inside a block is
    unresolved after it, when it was unresolved
    before: the walk emits XP2001 for the later use. -/
theorem runStmts_block_decl_then_use {boundary : Nat}
    {chain : ScopeChain} {e : SymEntry}
    (h : chainLookup chain e.name = none) :
    (runStmts boundary chain
      [.block [.decl e none], .use e.name]).2 =
      [2001] := by
  rw [runStmts.eq_6, runStmts.eq_2, runStmts.eq_1,
    runStmts.eq_4, runStmts.eq_1]
  have hwarn : shadowWarn (pushScope chain) e.name =
      false := by
    unfold shadowWarn
    simp [lookupLocal_push]
  have huse : resolveUse chain boundary none e.name =
      .notFound := by
    rw [resolveUse_notFound_iff]
    exact ⟨h, by simp⟩
  simp [hwarn, huse, useCode]

/- ── Edit distance for "did you mean" ──

   Levenshtein's insertion/deletion/substitution
   distance (1966), computed by the Wagner–Fischer
   recurrence (JACM 1974) exactly as
   `SymbolTable::edit_distance` fills its table:
   equal heads cost the tail distance, otherwise
   one plus the cheapest of delete, insert and
   substitute.  Fuel is the length sum, which every
   recursive call strictly decreases. -/

def levFuel : Nat → List Char → List Char → Nat
  | 0, xs, ys => xs.length + ys.length
  | _ + 1, [], ys => ys.length
  | _ + 1, _ :: xs, [] => xs.length + 1
  | fuel + 1, x :: xs, y :: ys =>
      min (min (levFuel fuel xs (y :: ys) + 1)
        (levFuel fuel (x :: xs) ys + 1))
        (levFuel fuel xs ys + if x = y then 0 else 1)

def editDistance (xs ys : List Char) : Nat :=
  levFuel (xs.length + ys.length + 1) xs ys

def editDistStr (a b : String) : Nat :=
  editDistance a.toList b.toList

theorem levFuel_stable : ∀ (fuel : Nat)
    (xs ys : List Char),
    xs.length + ys.length + 1 ≤ fuel →
    levFuel fuel xs ys = editDistance xs ys := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
      intro xs ys h
      cases fuel with
      | zero => omega
      | succ f =>
          cases xs with
          | nil =>
              cases ys with
              | nil => rfl
              | cons y ys => rfl
          | cons x xs =>
              cases ys with
              | nil => rfl
              | cons y ys =>
                  have hlen : xs.length + ys.length + 2 ≤ f := by
                    simp only [List.length_cons] at h
                    omega
                  unfold editDistance
                  have hfuel : (x :: xs).length +
                      (y :: ys).length + 1 =
                      xs.length + ys.length + 2 + 1 := by
                    simp only [List.length_cons]
                    omega
                  rw [hfuel, levFuel, levFuel]
                  have h1 : levFuel f xs (y :: ys) =
                      editDistance xs (y :: ys) :=
                    ih f (by omega) xs (y :: ys) (by
                      simp only [List.length_cons]
                      omega)
                  have h2 : levFuel f (x :: xs) ys =
                      editDistance (x :: xs) ys :=
                    ih f (by omega) (x :: xs) ys (by
                      simp only [List.length_cons]
                      omega)
                  have h3 : levFuel f xs ys =
                      editDistance xs ys :=
                    ih f (by omega) xs ys (by omega)
                  have g1 : levFuel
                      (xs.length + ys.length + 2)
                      xs (y :: ys) =
                      editDistance xs (y :: ys) :=
                    ih _ (by omega) xs (y :: ys) (by
                      simp only [List.length_cons]
                      omega)
                  have g2 : levFuel
                      (xs.length + ys.length + 2)
                      (x :: xs) ys =
                      editDistance (x :: xs) ys :=
                    ih _ (by omega) (x :: xs) ys (by
                      simp only [List.length_cons]
                      omega)
                  have g3 : levFuel
                      (xs.length + ys.length + 2)
                      xs ys = editDistance xs ys :=
                    ih _ (by omega) xs ys (by omega)
                  rw [h1, h2, h3, g1, g2, g3]

theorem editDistance_nil_left {ys : List Char} :
    editDistance [] ys = ys.length := rfl

theorem editDistance_nil_right {xs : List Char} :
    editDistance xs [] = xs.length := by
  cases xs with
  | nil => rfl
  | cons x xs => rfl

theorem editDistance_cons {x y : Char}
    {xs ys : List Char} :
    editDistance (x :: xs) (y :: ys) =
      min (min (editDistance xs (y :: ys) + 1)
        (editDistance (x :: xs) ys + 1))
        (editDistance xs ys +
          if x = y then 0 else 1) := by
  have hfuel : (x :: xs).length + (y :: ys).length + 1 =
      xs.length + ys.length + 2 + 1 := by
    simp only [List.length_cons]
    omega
  unfold editDistance
  rw [hfuel, levFuel]
  have h1 : levFuel (xs.length + ys.length + 2)
      xs (y :: ys) = editDistance xs (y :: ys) :=
    levFuel_stable _ _ _ (by
      simp only [List.length_cons]
      omega)
  have h2 : levFuel (xs.length + ys.length + 2)
      (x :: xs) ys = editDistance (x :: xs) ys :=
    levFuel_stable _ _ _ (by
      simp only [List.length_cons]
      omega)
  have h3 : levFuel (xs.length + ys.length + 2)
      xs ys = editDistance xs ys :=
    levFuel_stable _ _ _ (by omega)
  rw [h1, h2, h3]
  unfold editDistance
  exact rfl

theorem editDistance_self : ∀ (xs : List Char),
    editDistance xs xs = 0 := by
  intro xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      rw [editDistance_cons]
      simp [ih]

theorem editDistance_eq_zero_iff :
    ∀ (n : Nat) (xs ys : List Char),
      xs.length + ys.length ≤ n →
      (editDistance xs ys = 0 ↔ xs = ys) := by
  intro n
  induction n with
  | zero =>
      intro xs ys h
      cases xs with
      | nil =>
          cases ys with
          | nil => simp [editDistance_nil_left]
          | cons y ys =>
              simp only [List.length_cons] at h
              omega
      | cons x xs =>
          simp only [List.length_cons] at h
          omega
  | succ n ih =>
      intro xs ys h
      cases xs with
      | nil =>
          cases ys with
          | nil => simp [editDistance_nil_left]
          | cons y ys =>
              simp [editDistance_nil_left]
      | cons x xs =>
          cases ys with
          | nil => simp [editDistance_nil_right]
          | cons y ys =>
              rw [editDistance_cons]
              by_cases hxy : x = y
              · subst hxy
                simp only [ite_true, Nat.add_zero]
                have htail := ih xs ys (by
                  simp only [List.length_cons] at h
                  omega)
                constructor
                · intro hmin
                  have hle : editDistance xs ys ≤
                      min (min
                        (editDistance xs (x :: ys) + 1)
                        (editDistance (x :: xs) ys + 1))
                        (editDistance xs ys) := by
                    omega
                  rw [hmin] at hle
                  have : editDistance xs ys = 0 := by
                    omega
                  rw [htail] at this
                  rw [this]
                · intro heq
                  simp only [List.cons.injEq] at heq
                  obtain ⟨-, htailEq⟩ := heq
                  rw [← htail] at htailEq
                  omega
              · simp only [ite_eq_right hxy]
                constructor
                · intro hmin
                  omega
                · intro heq
                  injection heq with h1 _
                  exact absurd h1 hxy

theorem editDistance_le_max :
    ∀ (n : Nat) (xs ys : List Char),
      xs.length + ys.length ≤ n →
      editDistance xs ys ≤ max xs.length ys.length := by
  intro n
  induction n with
  | zero =>
      intro xs ys h
      cases xs with
      | nil =>
          cases ys with
          | nil => simp [editDistance_nil_left]
          | cons y ys =>
              simp only [List.length_cons] at h
              omega
      | cons x xs =>
          simp only [List.length_cons] at h
          omega
  | succ n ih =>
      intro xs ys h
      cases xs with
      | nil => simp [editDistance_nil_left]
      | cons x xs =>
          cases ys with
          | nil => simp [editDistance_nil_right]
          | cons y ys =>
              rw [editDistance_cons]
              have htail := ih xs ys (by
                simp only [List.length_cons] at h
                omega)
              by_cases hxy : x = y
              · simp [hxy]
                omega
              · simp only [ite_eq_right hxy]
                have : min (min
                    (editDistance xs (y :: ys) + 1)
                    (editDistance (x :: xs) ys + 1))
                    (editDistance xs ys + 1) ≤
                    editDistance xs ys + 1 := by omega
                simp only [List.length_cons]
                omega

theorem length_diff_le_editDistance :
    ∀ (n : Nat) (xs ys : List Char),
      xs.length + ys.length ≤ n →
      xs.length ≤ ys.length + editDistance xs ys ∧
        ys.length ≤ xs.length + editDistance xs ys := by
  intro n
  induction n with
  | zero =>
      intro xs ys h
      cases xs with
      | nil =>
          cases ys with
          | nil => simp [editDistance_nil_left]
          | cons y ys =>
              simp only [List.length_cons] at h
              omega
      | cons x xs =>
          simp only [List.length_cons] at h
          omega
  | succ n ih =>
      intro xs ys h
      cases xs with
      | nil => simp [editDistance_nil_left]
      | cons x xs =>
          cases ys with
          | nil => simp [editDistance_nil_right]
          | cons y ys =>
              rw [editDistance_cons]
              have h1 := ih xs (y :: ys) (by
                simp only [List.length_cons] at h ⊢
                omega)
              have h2 := ih (x :: xs) ys (by
                simp only [List.length_cons] at h ⊢
                omega)
              have h3 := ih xs ys (by
                simp only [List.length_cons] at h
                omega)
              simp only [List.length_cons] at h1 h2 ⊢
              by_cases hxy : x = y
              · simp only [ite_eq_left hxy, Nat.add_zero]
                omega
              · simp only [ite_eq_right hxy]
                omega

theorem editDistance_symm :
    ∀ (n : Nat) (xs ys : List Char),
      xs.length + ys.length ≤ n →
      editDistance xs ys = editDistance ys xs := by
  intro n
  induction n with
  | zero =>
      intro xs ys h
      cases xs with
      | nil =>
          cases ys with
          | nil => rfl
          | cons y ys =>
              simp only [List.length_cons] at h
              omega
      | cons x xs =>
          simp only [List.length_cons] at h
          omega
  | succ n ih =>
      intro xs ys h
      cases xs with
      | nil =>
          simp [editDistance_nil_left,
            editDistance_nil_right]
      | cons x xs =>
          cases ys with
          | nil =>
              simp [editDistance_nil_left,
                editDistance_nil_right]
          | cons y ys =>
              rw [editDistance_cons, editDistance_cons]
              have h1 := ih xs (y :: ys) (by
                simp only [List.length_cons] at h ⊢
                omega)
              have h2 := ih (x :: xs) ys (by
                simp only [List.length_cons] at h ⊢
                omega)
              have h3 := ih xs ys (by
                simp only [List.length_cons] at h
                omega)
              by_cases hxy : x = y
              · subst hxy
                simp only [ite_true, Nat.add_zero]
                omega
              · have hyx : ¬ y = x := fun hh => hxy hh.symm
                simp only [ite_eq_right hxy,
                  ite_eq_right hyx]
                omega

theorem editDistStr_self {a : String} :
    editDistStr a a = 0 :=
  editDistance_self _

example : editDistStr "countr" "counter" = 1 ∧
    editDistStr "count" "counter" = 2 ∧
    editDistStr "abc" "abcdef" = 3 ∧
    editDistStr "coutner" "counter" = 2 := by
  decide


/- ── "Did you mean": suggest_similar ──

   `SymbolTable::suggest_similar` walks the visible
   symbols innermost-first, keeps those of the
   requested kind whose name is not the target
   itself and whose edit distance is within
   `max 2 (target length / 3)`, and returns the
   closest, a strictly smaller distance replacing
   the incumbent.  Within one frame the C++ walk
   is unordered_map order, so ties there are the
   map's order, not a language guarantee; here the
   frame is a list and ties keep the earlier entry,
   which is the same rule the C++ strict `<`
   implements for whatever order it visits. -/

def suggestThreshold (target : String) : Nat :=
  max 2 (target.length / 3)

abbrev SuggestCandidate (target : String) (kind : SymKind)
    (e : SymEntry) : Prop :=
  e.kind = kind ∧ e.name ≠ target ∧
    editDistStr target e.name ≤ suggestThreshold target

def betterB (best : Option (String × Nat)) (d : Nat) :
    Bool :=
  match best with
  | none => true
  | some p => d < p.2

def suggestStep (target : String) (kind : SymKind)
    (best : Option (String × Nat)) (e : SymEntry) :
    Option (String × Nat) :=
  if SuggestCandidate target kind e ∧
      betterB best (editDistStr target e.name) = true then
    some (e.name, editDistStr target e.name)
  else best

def suggestSimilar (chain : ScopeChain)
    (target : String) (kind : SymKind) : Option String :=
  ((visibleEntries chain).foldl
    (suggestStep target kind) none).map Prod.fst

/-- Identifier-use suggestion order in
    `check_identifier`: a variable candidate first,
    a function candidate only when no variable is
    close. -/
def suggestForUse (chain : ScopeChain)
    (target : String) : Option String :=
  (suggestSimilar chain target .variable).or
    (suggestSimilar chain target .function)

theorem suggestStep_of_candidate_better
    {target : String} {kind : SymKind}
    {best : Option (String × Nat)} {e : SymEntry}
    (hc : SuggestCandidate target kind e)
    (hb : betterB best (editDistStr target e.name) =
      true) :
    suggestStep target kind best e =
      some (e.name, editDistStr target e.name) := by
  unfold suggestStep
  simp [hc, hb]

theorem suggestStep_of_not_candidate
    {target : String} {kind : SymKind}
    {best : Option (String × Nat)} {e : SymEntry}
    (hc : ¬ SuggestCandidate target kind e) :
    suggestStep target kind best e = best := by
  unfold suggestStep
  simp [hc]

theorem suggestStep_of_candidate_not_better
    {target : String} {kind : SymKind}
    {best : Option (String × Nat)} {e : SymEntry}
    (_hc : SuggestCandidate target kind e)
    (hb : betterB best (editDistStr target e.name) =
      false) :
    suggestStep target kind best e = best ∧
      ∃ q, best = some q ∧
        q.2 ≤ editDistStr target e.name := by
  constructor
  · unfold suggestStep
    simp [hb]
  · cases best with
    | none => simp [betterB] at hb
    | some q =>
        refine ⟨q, rfl, ?_⟩
        simp [betterB] at hb
        omega

theorem suggestFold_some_stays {target : String}
    {kind : SymKind} :
    ∀ (entries : List SymEntry)
      (best : Option (String × Nat)) (p : String × Nat),
      best = some p →
      ∃ q, entries.foldl (suggestStep target kind)
        best = some q := by
  intro entries
  induction entries with
  | nil =>
      intro best p h
      exact ⟨p, by simp [h]⟩
  | cons e rest ih =>
      intro best p h
      by_cases hc : SuggestCandidate target kind e
      · by_cases hb : betterB best
            (editDistStr target e.name) = true
        · rw [List.foldl_cons,
            suggestStep_of_candidate_better hc hb]
          exact ih _ _ rfl
        · have hb' : betterB best
              (editDistStr target e.name) = false := by
            cases hbb : betterB best
                (editDistStr target e.name) with
            | true => exact absurd hbb hb
            | false => rfl
          rw [List.foldl_cons,
            (suggestStep_of_candidate_not_better
              hc hb').1]
          exact ih _ _ h
      · rw [List.foldl_cons,
          suggestStep_of_not_candidate hc]
        exact ih _ _ h

theorem suggestFold_none {target : String}
    {kind : SymKind} {entries : List SymEntry}
    {best : Option (String × Nat)}
    (h : entries.foldl (suggestStep target kind) best =
      none) :
    best = none ∧
      ∀ e ∈ entries, ¬ SuggestCandidate target kind e := by
  cases best with
  | some p =>
      obtain ⟨q, hq⟩ := suggestFold_some_stays entries
        (some p) p rfl
      rw [h] at hq
      cases hq
  | none =>
      refine ⟨rfl, ?_⟩
      induction entries with
      | nil => simp
      | cons e rest ih =>
          intro x hx
          rw [List.foldl_cons] at h
          by_cases hc : SuggestCandidate target kind e
          · have hstep : suggestStep target kind none e =
                some (e.name, editDistStr target e.name) :=
              suggestStep_of_candidate_better hc rfl
            rw [hstep] at h
            obtain ⟨q, hq⟩ := suggestFold_some_stays rest
              _ _ rfl
            rw [h] at hq
            cases hq
          · rw [suggestStep_of_not_candidate hc] at h
            cases hx with
            | head => exact hc
            | tail _ hx => exact ih h x hx

theorem suggestFold_some {target : String}
    {kind : SymKind} :
    ∀ (entries : List SymEntry)
      (best : Option (String × Nat)) (p : String × Nat),
      entries.foldl (suggestStep target kind) best =
        some p →
      (best = some p ∨
        ∃ e ∈ entries, SuggestCandidate target kind e ∧
          p = (e.name, editDistStr target e.name)) ∧
      (∀ e ∈ entries, SuggestCandidate target kind e →
        p.2 ≤ editDistStr target e.name) ∧
      (∀ q, best = some q → p.2 ≤ q.2) := by
  intro entries
  induction entries with
  | nil =>
      intro best p h
      simp only [List.foldl_nil] at h
      refine ⟨Or.inl h, by simp, ?_⟩
      intro q hq
      rw [h] at hq
      injection hq with hq
      subst hq
      exact Nat.le_refl _
  | cons e rest ih =>
      intro best p h
      rw [List.foldl_cons] at h
      by_cases hc : SuggestCandidate target kind e
      · by_cases hb : betterB best
            (editDistStr target e.name) = true
        · rw [suggestStep_of_candidate_better hc hb] at h
          obtain ⟨horigin, hmin, hle⟩ := ih _ _ h
          refine ⟨?_, ?_, ?_⟩
          · cases horigin with
            | inl hsome =>
                injection hsome with hsome
                exact Or.inr ⟨e, List.mem_cons_self, hc,
                  hsome.symm⟩
            | inr hex =>
                obtain ⟨e', hmem, hc', hp⟩ := hex
                exact Or.inr ⟨e',
                  List.mem_cons_of_mem _ hmem, hc', hp⟩
          · intro x hx hcx
            cases hx with
            | head =>
                have := hle (e.name,
                  editDistStr target e.name) rfl
                exact this
            | tail _ hx => exact hmin x hx hcx
          · intro q hq
            have hstep := hle (e.name,
              editDistStr target e.name) rfl
            cases best with
            | none => cases hq
            | some q' =>
                injection hq with hq
                subst hq
                simp [betterB] at hb
                omega
        · have hb' : betterB best
              (editDistStr target e.name) = false := by
            cases hbb : betterB best
                (editDistStr target e.name) with
            | true => exact absurd hbb hb
            | false => rfl
          obtain ⟨hstep, q, hbest, hqle⟩ :=
            suggestStep_of_candidate_not_better hc hb'
          rw [hstep] at h
          obtain ⟨horigin, hmin, hle⟩ := ih _ _ h
          refine ⟨?_, ?_, ?_⟩
          · cases horigin with
            | inl hsome => exact Or.inl hsome
            | inr hex =>
                obtain ⟨e', hmem, hc', hp⟩ := hex
                exact Or.inr ⟨e',
                  List.mem_cons_of_mem _ hmem, hc', hp⟩
          · intro x hx hcx
            cases hx with
            | head =>
                have hpq := hle q hbest
                omega
            | tail _ hx => exact hmin x hx hcx
          · exact hle
      · rw [suggestStep_of_not_candidate hc] at h
        obtain ⟨horigin, hmin, hle⟩ := ih _ _ h
        refine ⟨?_, ?_, hle⟩
        · cases horigin with
          | inl hsome => exact Or.inl hsome
          | inr hex =>
              obtain ⟨e', hmem, hc', hp⟩ := hex
              exact Or.inr ⟨e',
                List.mem_cons_of_mem _ hmem, hc', hp⟩
        · intro x hx hcx
          cases hx with
          | head => exact absurd hcx hc
          | tail _ hx => exact hmin x hx hcx

theorem suggestSimilar_some {chain : ScopeChain}
    {target : String} {kind : SymKind} {name : String}
    (h : suggestSimilar chain target kind = some name) :
    ∃ e ∈ visibleEntries chain,
      SuggestCandidate target kind e ∧ e.name = name ∧
      ∀ e' ∈ visibleEntries chain,
        SuggestCandidate target kind e' →
        editDistStr target e.name ≤
          editDistStr target e'.name := by
  unfold suggestSimilar at h
  cases hfold : (visibleEntries chain).foldl
      (suggestStep target kind) none with
  | none => simp [hfold] at h
  | some p =>
      rw [hfold] at h
      simp only [Option.map_some] at h
      obtain ⟨horigin, hmin, -⟩ :=
        suggestFold_some _ _ _ hfold
      cases horigin with
      | inl hnone => cases hnone
      | inr hex =>
          obtain ⟨e, hmem, hc, hp⟩ := hex
          refine ⟨e, hmem, hc, ?_, ?_⟩
          · injection h with h
            rw [hp] at h
            exact h
          · intro e' hmem' hc'
            have := hmin e' hmem' hc'
            rw [hp] at this
            exact this

theorem suggestSimilar_none_iff {chain : ScopeChain}
    {target : String} {kind : SymKind} :
    suggestSimilar chain target kind = none ↔
      ∀ e ∈ visibleEntries chain,
        ¬ SuggestCandidate target kind e := by
  unfold suggestSimilar
  cases hfold : (visibleEntries chain).foldl
      (suggestStep target kind) none with
  | none =>
      simp only [Option.map_none, true_iff]
      exact (suggestFold_none hfold).2
  | some p =>
      simp only [Option.map_some]
      obtain ⟨horigin, -, -⟩ :=
        suggestFold_some _ _ _ hfold
      cases horigin with
      | inl hnone => cases hnone
      | inr hex =>
          obtain ⟨e, hmem, hc, -⟩ := hex
          constructor
          · intro hcontra
            cases hcontra
          · intro hall
            exact absurd hc (hall e hmem)

theorem suggestSimilar_of_candidate {chain : ScopeChain}
    {target : String} {kind : SymKind} {e : SymEntry}
    (hmem : e ∈ visibleEntries chain)
    (hc : SuggestCandidate target kind e) :
    ∃ name, suggestSimilar chain target kind =
      some name := by
  cases h : suggestSimilar chain target kind with
  | some name => exact ⟨name, rfl⟩
  | none =>
      rw [suggestSimilar_none_iff] at h
      exact absurd hc (h e hmem)

/-- The suggested name is never the target itself
    and always within threshold: an exact match is
    found by resolution, not suggested. -/
theorem suggestSimilar_ne_target {chain : ScopeChain}
    {target : String} {kind : SymKind} {name : String}
    (h : suggestSimilar chain target kind = some name) :
    name ≠ target ∧
      editDistStr target name ≤ suggestThreshold target := by
  obtain ⟨e, -, hc, hname, -⟩ := suggestSimilar_some h
  obtain ⟨-, hne, hle⟩ := hc
  rw [← hname]
  exact ⟨hne, hle⟩

theorem suggestForUse_variable {chain : ScopeChain}
    {target name : String}
    (h : suggestSimilar chain target .variable =
      some name) :
    suggestForUse chain target = some name := by
  unfold suggestForUse
  rw [h]
  rfl

theorem suggestForUse_function {chain : ScopeChain}
    {target name : String}
    (h : suggestForUse chain target = some name)
    (hv : suggestSimilar chain target .variable = none) :
    suggestSimilar chain target .function = some name := by
  unfold suggestForUse at h
  rw [hv] at h
  exact h

example : suggestThreshold "abc" = 2 ∧
    suggestThreshold "abcdefghi" = 3 ∧
    suggestThreshold "abcdefghijkl" = 4 := by
  decide


/- ── Concrete shapes ── -/

def mkVar (name : String) (tag : Nat) : SymEntry :=
  ⟨name, .variable, 1, false, tag⟩

def mkFn (name : String) (tag : Nat) : SymEntry :=
  ⟨name, .function, 0, true, tag⟩

/-- Same-frame redeclaration warns once per
    redeclaration; nested shadowing and sibling
    blocks do not; a block-local name is XP2001
    after the block; an initializer sees the
    previous binding, and itself with no previous
    binding is XP2066.  The chain is a pulse-body
    frame over the root frame. -/
example :
    (runStmts 1 [[], []]
      [.decl (mkVar "x" 1) none,
       .decl (mkVar "x" 2) none,
       .use "x"]).2 = [2020] ∧
    (runStmts 1 [[], []]
      [.decl (mkVar "x" 1) none,
       .block [.decl (mkVar "x" 2) none, .use "x"],
       .use "x"]).2 = [] ∧
    (runStmts 1 [[], []]
      [.block [.decl (mkVar "y" 1) none, .use "y"],
       .use "y"]).2 = [2001] ∧
    (runStmts 1 [[], []]
      [.decl (mkVar "x" 1) (some "x")]).2 = [2066] ∧
    (runStmts 1 [[], []]
      [.decl (mkVar "x" 1) none,
       .block [.decl (mkVar "x" 2) (some "x")]]).2 =
      [] ∧
    (runStmts 1 [[], []]
      [.use "x", .decl (mkVar "x" 1) none]).2 =
      [2001] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [runStmts.eq_1, runStmts.eq_2, runStmts.eq_3,
      runStmts.eq_4, runStmts.eq_6, shadowWarn, atRoot,
      lookupLocal, frameLookup, declareSym, declareFrame,
      pushScope, resolveUse, chainLookup, useCode, mkVar]

example :
    suggestSimilar [[mkVar "counter" 1]] "countr"
        .variable = some "counter" ∧
    suggestSimilar [[mkVar "counter" 1]] "zqxwv"
        .variable = none ∧
    suggestSimilar [[mkVar "counter" 1]] "counter"
        .variable = none ∧
    suggestSimilar [[mkFn "counter" 1]] "countr"
        .variable = none ∧
    suggestForUse [[mkFn "counter" 1]] "countr" =
      some "counter" ∧
    suggestSimilar
        [[mkVar "count" 2], [mkVar "counter" 1]]
        "countr" .variable = some "count" := by
  decide


/- ── Linkage table: scope shapes vs C++ ──

   One row per generated program shape, checked
   against the real C++ analyser by
   `tests/formal/check_scope_linkage.py` in
   `make check-formal`: same-frame and nested
   shadowing, sibling blocks, block/while/for
   scope exit, use before declaration, initializer
   self-reference with and without a previous
   binding, parameter and top-level shadowing,
   global storage crossing into a pulse versus a
   computed top-level binding (XP2062), the
   declaration-collection pass making top-level
   names visible before their textual declaration,
   a variable shadowing a pulse name at a call
   site, and did-you-mean (distance, threshold,
   kind fallback, inner-scope candidate, candidate
   gone after scope exit, tie kept innermost,
   transposition costing two).  Codes are the exact
   diagnostic codes emitted, in order; the third
   field is the suggested replacement, empty when
   none is offered. -/
def scopeLinkageTable :
    List (String × List Nat × String) := [
  ("scope:sameScopeShadow", [2020], ""),
  ("scope:tripleSameScope", [2020, 2020], ""),
  ("scope:nestedShadow", [], ""),
  ("scope:nestedThenSame", [2020], ""),
  ("scope:siblingBlocks", [], ""),
  ("scope:siblingUseOther", [2001], ""),
  ("scope:useAfterBlock", [2001], ""),
  ("scope:whileScope", [2001], "i"),
  ("scope:forScope", [2001], ""),
  ("scope:useBeforeDecl", [2001], ""),
  ("scope:initSelfNoOuter", [2066], ""),
  ("scope:initSelfOuter", [], ""),
  ("scope:initPrevSameScope", [2020], ""),
  ("scope:shadowUndefInit", [2001, 2020], ""),
  ("scope:paramShadow", [], ""),
  ("scope:paramUseAfter", [2001], "f"),
  ("scope:topLevelShadow", [], ""),
  ("scope:globalInPulse", [], ""),
  ("scope:computedGlobalInPulse", [2062], ""),
  ("scope:fnVisibleBeforeDecl", [], ""),
  ("scope:varUseBeforeTopDecl", [], ""),
  ("scope:shadowFnByVar", [], ""),
  ("scope:callFunction", [], ""),
  ("scope:callVariable", [2003], ""),
  ("scope:callUndef", [2002], ""),
  ("scope:callDidYouMean", [2002], "compute"),
  ("scope:undef", [2001], ""),
  ("scope:didYouMean", [2001], "counter"),
  ("scope:didYouMeanFar", [2001], ""),
  ("scope:fnDidYouMeanValue", [2001], "counter"),
  ("scope:suggestInner", [2001], "count"),
  ("scope:suggestAfterPop", [2001], ""),
  ("scope:dist3len9", [2001], "abcdefghijkl"),
  ("scope:dist5len12", [2001], ""),
  ("scope:tieInnerOuter", [2001], "count"),
  ("scope:transposition", [2001], "counter")
]

theorem scopeLinkageTable_length :
    scopeLinkageTable.length = 36 := by decide

theorem scopeLinkageTable_keys_nodup :
    (scopeLinkageTable.map Prod.fst).Nodup := by
  decide

/-- Every code the scope shapes emit is one of the
    six resolution codes, and all six occur: the
    table exercises shadowing, unresolved value and
    function, not-callable, cross-boundary and
    self-capture. -/
theorem scopeLinkageTable_codes :
    (∀ row ∈ scopeLinkageTable, ∀ code ∈ row.2.1,
      code = 2001 ∨ code = 2002 ∨ code = 2003 ∨
        code = 2020 ∨ code = 2062 ∨ code = 2066) ∧
    (∃ row ∈ scopeLinkageTable, 2001 ∈ row.2.1) ∧
    (∃ row ∈ scopeLinkageTable, 2002 ∈ row.2.1) ∧
    (∃ row ∈ scopeLinkageTable, 2003 ∈ row.2.1) ∧
    (∃ row ∈ scopeLinkageTable, 2020 ∈ row.2.1) ∧
    (∃ row ∈ scopeLinkageTable, 2062 ∈ row.2.1) ∧
    (∃ row ∈ scopeLinkageTable, 2066 ∈ row.2.1) ∧
    (∃ row ∈ scopeLinkageTable, row.2.1 = []) ∧
    (∃ row ∈ scopeLinkageTable, row.2.2 ≠ "") := by
  decide


end XPhageCore
