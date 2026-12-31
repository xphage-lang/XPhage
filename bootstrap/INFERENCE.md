# xpcompiler type inference and nexus selection — design

This is the design record for the inference phase
(`xpcompiler_infer` + `xpcompiler_trait_selection`, PARITY.md
phase 1). It states what was researched, what was built in
XPhage's own modular style, and where the honest limits are.
No other compiler's code is copied; the algorithms below are
the textbook ones, re-implemented against xpcompiler's arena
AST.

## Research (primary sources)

- Hindley–Milner inference: fresh inference variables for
  unknowns, equality constraints from how values are used,
  solved by unification (Robinson), with an occurs check so a
  variable never binds to a type containing itself. The
  Damas–Milner result is that the inferred type is principal.
  Damas & Milner, "Principal type-schemes for functional
  programs", POPL 1982.
- Rust Compiler Development Guide, "Type inference": rustc's
  inference is Hindley–Milner extended; an inference context
  houses general type variables plus integral/float literal
  variables that default when unconstrained, and equality
  constraints instantiate (bind) variables as checking
  proceeds. https://rustc-dev-guide.rust-lang.org/type-inference.html
- Rust Compiler Development Guide, "Trait solving": an
  obligation (a trait reference needing an impl) is resolved
  by selection — candidate assembly (impls whose header
  unifies with the obligation, or a parameter bound from the
  environment) then confirmation; with unbound variables the
  answer may be "not yet sure", and fulfillment is a worklist
  that can constrain inference variables.
  https://rustc-dev-guide.rust-lang.org/traits/resolution.html
- The stage-0 compiler's diagnostic catalogue
  (`compiler/xphage_sema/src/diagnostic.cpp`) is the parity
  target for codes: XP2003 not callable, XP2004 arity,
  XP2012 bound not satisfied, XP2013 generic argument
  mismatch, XP2015–XP2019 nexus/impl/method errors,
  XP2022 coherence, XP2023 orphan, XP2050 sized numeric
  mismatch, XP2057/XP2058 str methods, XP2059 indexing,
  XP2060 closure parameter, XP2065 mismatched types.

## Design

Types are structured arena values (`xpcompiler_middle::ty`),
not name codes: unknown (error recovery / `~link` signatures
not loaded), named parameter (`T`, `Self`), inference
variable, constructor (`Vec<T>`, `Option<T>`, a forge/enum,
sized numerics), tuple, pulse (closure) type, and the
`ref`/`mut_ref`/`own` qualifiers as wrappers that unification
strips (a `ref Vec<T>` parameter accepts a `Vec<T>` value;
borrowck owns the qualifier rules).

`xpcompiler_infer` is the inference context: the type arena,
the substitution (variable → type), literal-variable kinds
(integer/float literals stay flexible until context pins
them, then default to `int`/`float`), unification with
occurs check, instantiation of a generic signature (each
type parameter becomes a fresh variable per call site, or
the explicit `f<T>(...)` argument), snapshot/rollback so a
failed impl-header match leaves no bindings behind, and
rendering of resolved types for diagnostics.

`xpcompiler_trait_selection` owns the declaration registry
view of nexuses and impls: validating impls against their
nexus (XP2015 missing, XP2016 unknown nexus, XP2017
signature, XP2018 extra method), coherence (XP2022) and the
orphan rule (XP2023); answering obligations `T: Nexus` by
parameter bound first, then by unifying an impl header
(nested bounds on impl generics become nested obligations);
and selecting the method for a receiver (inherent impl,
nexus impl, or a bound on a type parameter), returning the
substitution the call site must apply.

`xpcompiler_hir_typeck` drives both: it walks pulses with a
scoped environment of inferred binding types, propagates an
expected type into initialisers, returns, arguments, spawn
fields and probe arms (so `Option.None` and unannotated
closure parameters get their types from context), unifies
call arguments against the instantiated signature (a second
argument disagreeing with the type an earlier argument fixed
is XP2013, exactly as stage 0), checks bounds after
instantiation (XP2012), and resolves field, index, method
and associated-function types through the registry and the
builtin `Vec`/`Map`/`Set`/`str` method tables.

## Honest limits

- Declarations are collected from the module being checked.
  A `~link`-ed stdlib pulse's signature is not loaded, so a
  call to it returns unknown and its arguments are checked
  only for internal consistency — the same limit borrowck
  records for `own` sinks. Likewise an obligation against a
  nexus declared in a linked module is deferred (no XP2012)
  unless an impl in this module satisfies it, because the
  linked module may provide the impl; a nexus declared in
  this module is checked in full.
- No subtyping or coercion beyond qualifier stripping and
  the numeric aliases (`int` = `i64`, `float` = `f64`,
  `byte` = `u8`); sized numerics must match exactly
  (XP2050), as in stage 0.
- Inference is per-module and syntax-directed; unresolved
  variables at the end of a pulse default only for literals.
  A generic parameter that no argument or expected type pins
  stays a variable and is not by itself an error here.
