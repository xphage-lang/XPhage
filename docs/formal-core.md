# The XPhage Formal Core

Phase 7 of the Lysogen Memory Model gives XPhage a small formal
core: a precisely defined subset of the language with a typing
discipline, an ownership discipline, and a small-step operational
semantics. The core is **executable** — `tests/formal/core_spec.py`
implements the checker and the abstract machine, generates random
well-typed core programs, checks the safety invariants after every
machine step, translates each program to `.xp`, and runs it on the
real backends. The machine's result and every backend's stdout must
agree (`make check-formal`).

This document is the specification that file implements. Where the
two disagree, the file is wrong and the disagreement is a bug.

## Honest scope

What this is:

- A Featherweight-style core calculus (in the sense of
  Featherweight Java): almost every surface feature is omitted so
  that the safety argument stays small enough to check.
- A statement of the intended semantics of the constructs it
  covers, in a form that can be executed and differentially
  tested against the compiler.
- A proof *sketch* of progress and preservation for the core,
  with the invariants machine-checked on generated programs.
- A **mechanized proof for a fragment** of the core
  (`tests/formal/lean/` (layer modules under `XPhageCore/`, root `XPhageCore.lean`), Lean 4, no Mathlib, no
  `sorry`): int/bool/unit, `Vec<int>`, `str` (concat/len), a
  two-field rec forge (construct/field reads) and a
  `Map<str, int>` collection core (literal, set, get-or, has,
  remove, len; set and remove preserve the map's region,
  lookup after set — same key and other key — and lookup
  after remove — same key gone, other key untouched,
  remove idempotent, removing an absent key the identity:
  the finite-map delete laws, Krebbers' stdpp `fin_maps`
  `lookup_delete`/`lookup_delete_ne`, in association-list
  form; the surface `remove` return value is not modelled,
  the core threads the updated map) is proved) and a Vec
  get-or/set core (total forms: out-of-bounds yields the
  default / is the identity, the surface panic is not
  modelled; set preserves the Vec's region and length,
  and read-over-write — same index and other index,
  McCarthy's array axioms — is proved) and a `Set<int>`
  collection core (literal normalised to a duplicate-free
  list, add, has, remove, len; add/remove preserve the
  set's region, and membership after add/remove plus add
  idempotence — the finite-set insert/erase membership
  laws, Nipkow & Paulson, TPHOLs 2005 — are proved;
  generic element types and the surface add/remove
  return values are not modelled; the stdlib
  collection algebra around them — set
  union/intersect/diff/subset membership laws,
  vec filter/fold/take/drop/zip/reverse/contains —
  is mechanized in the collections core at the end
  of the file) aggregates
  tagged with their allocating capsule depth,
  let/sequence/if, push/len, probe on int (first-match arms
  plus wildcard, join bound the max of the arms), while with
  fuel (progress-or-fuel-exhausted, no termination claim;
  unconditional progress for the while-free fragment),
  capsule blocks, first-order pulse calls (a
  one-argument pulse defined and called in place with an
  `own`/`ref`/`mut_ref` argument mode, lexical capture of
  the defining environment by snapshot, and recursive
  calls bounded by evaluation fuel; a borrowed call may
  not return a region deeper than the call site, and a
  call re-enters at its defining capsule depth), and
  first-class closures: `lam` builds a closure value
  capturing its environment and call stack by snapshot
  (its region is its defining capsule depth, so a
  closure created inside a capsule cannot be the
  capsule's result), and `app` applies a closure value —
  let-bound, returned, or passed as an argument,
  higher-order application included — spending one step
  of fuel and running the body at the defining depth
  under the signature's region bounds. Closure
  soundness is a logical relation (`ValWF`: a closure's
  body is typed over its captured context, whose
  environment and stack are well-formed) with its
  step-indexed form (`ValWFAt`, Appel–McAllester
  step-indexing) proved at every index, since snapshot
  capture of finite values means the index never runs
  out; evaluation fuel is the only bound. The fragment
  also covers the Echo nursery core: `echoScope` spawns
  two `unit -> int` child closures (snapshot capture
  only — no borrowed capture crosses into a child, the
  mechanized shadow of XP3016's ref-alias ban) and joins
  them in spawn order, producing the two results as a
  `Vec<int>` at the scope depth, so a scope inside a
  capsule cannot be the capsule's result and no child
  value escapes the scope. That is the deterministic
  join-order contract of `echo_scope_join` (futures as
  placeholders for delayed results, subject reduction
  for first-class futures: Ábrahám et al., J. Logic
  Algebraic Programming 78, 2009). The cancellation
  core, `echoCancelJoin`, mirrors
  `echo_scope_cancel_join`: both `int -> int` children
  observe the cancelled token (`1`, what
  `echo_cancelled(token)` polls for) before joining in
  spawn order, with token delivery and capsule
  no-escape proved — cancel scopes inherited by nursery
  children are the Trio design (Smith, Trio
  documentation, reference-core). Real threads, polling
  loops and panic propagation are not modelled. The
  generational-handle core models `World<int>` and
  `Handle<int>` (slot index + generation + world tag):
  add reuses the most recently freed slot (the surface
  free-list pop) or appends at generation 1, remove
  clears the slot and bumps its generation, and lookup
  checks tag, bounds, generation and occupancy in that
  order. Proved: add-then-get through the issued handle
  reads back the stored value, remove makes the handle
  stale at once, ABA safety (remove, re-add into the
  reused slot, and the old handle still reads nothing
  while the new handle — same slot, bumped generation —
  reads the new occupant; generational indices solving
  the ABA problem of reused slots), a foreign or null
  handle reads nothing, and the free-list invariant
  (distinct, in-bounds, empty free slots) is preserved
  by add/remove. The handle is a plain triple in region
  0 and may cross a capsule boundary; the world keeps
  its region through add/remove and a fresh capsule
  world cannot be the capsule's result. Generic
  element types and the surface `Option`/panic
  returns are not modelled; the core threads the
  updated world as a value and names the issued
  handle with `worldNextHandle`. The write side is
  mechanized too: `world_set`/`world_update` through
  a live handle write exactly that slot at the same
  generation (get-after-set/update read back, other
  slots untouched, free-list invariant preserved),
  and through a stale or foreign handle are the
  identity — in particular the ABA write, setting
  through an old handle after its slot was reused,
  leaves the new occupant untouched. The bounded
  channel core models `task_channel`/`task_send`/
  `task_recv_or`/`task_close` as a FIFO queue with a
  capacity bound and a closed flag: send appends at the
  tail only while open and below capacity, close keeps
  the queue so receivers drain it in order and then see
  the default — the bounded-buffer channel of Hoare's
  Communicating Sequential Processes (CACM 1978). Proved:
  the capacity bound is preserved by any send, send on a
  closed or full channel is the identity in the total
  form, sending behind a queued head never changes the
  next receive, pop commutes with send on a non-full
  queue (FIFO order, nothing reordered or lost),
  send-then-receive on an empty channel yields the sent
  value, and a fresh capsule channel cannot be the
  capsule's result. The surface blocking on full/empty,
  the send-after-close panic, the generation-checked
  handle and real threads are not modelled; the atomic
  surface receive is split into `chanHeadOr` + `chanPop`,
  like `worldNextHandle` splits `world_add`. The enum
  core is a tagged variant value with two payloads, an
  int and a bool — the finite-sum / variant form
  (Harper, Practical Foundations for Programming
  Languages, ch. 11; Pierce, Types and Programming
  Languages, ch. 11): construction allocates at the
  current capsule depth like a forge spawn, so a fresh
  enum inside a capsule cannot be the capsule's result;
  `enumTag` reads the tag as a scalar; and `enumProbe`
  is the one-arm-plus-wildcard case analysis binding
  both payloads on a tag match (the core of the surface
  `probe` over multi-field variants; a one-payload
  variant is the same shape with a dummy second
  payload), with the join bound the max of the arms.
  `enumProbe2` is the two-arm-plus-wildcard case
  analysis with first-match semantics: arms are tried
  in order, so a duplicated tag takes the first arm
  and the wildcard runs only when neither tag matches
  — the rule pattern-matching compilation must
  preserve (Maranget, "Compiling Pattern Matching to
  Good Decision Trees", ML 2008) — with the join bound
  the max of all three arms.
  The str-payload enum core is a tagged variant
  carrying one `str` payload (the `StrV(str)` shape):
  construction copies the string into the variant's
  own allocation at the current capsule depth, so the
  payload lives in the enum's region (Tofte & Talpin,
  "Region-based memory management", Information and
  Computation 1997), a fresh str-payload enum inside a
  capsule cannot be the capsule's result, and
  `enumStrProbe` binds the payload as a `str` at the
  scrutinee's region bound — never region 0 like the
  scalar payloads — so the payload cannot escape the
  enum's region either. Payloads beyond int/bool/str,
  generic payload types and exhaustiveness checking
  over named variants are not modelled. The typing judgment carries a region
  bound (the mechanized form of the inferred region
  signatures), and the file proves soundness — progress,
  preservation, and result region within bound — plus
  capsule no-escape (XP3009: a capsule never returns an
  aggregate allocated inside it; a fresh aggregate result is
  rejected by the typing rule), the loan-liveness core
  behind XP3020 (live-after specification, invalidation
  soundness and completeness on a path, branch join as
  union), and two boundary checker cores: trust zones
  (XP3010–XP3014 — each zone's capability list, Logic/UI
  holding no FFI/unsafe/ambient capability and no zone
  exporting a mutable alias, with checker soundness and
  completeness over a program's capability uses; the
  sphere of protection of Dennis & Van Horn, CACM 1966)
  and the FFI boundary (XP3017/XP3018 — a declared
  contract contradicted by a provable call-site fact is
  a violation, a conforming site is never flagged, a
  missing contract on a pointer/callback extern is its
  own warning class, and the `ffi_callback_*` guard:
  alive runs the work, revoked returns -1 without
  touching it, freed is the panic case, revoke is
  idempotent and no transition resurrects a guard; the
  declared-specification boundary of VeriFFI, Korkut,
  Stark & Appel, POPL 2025, with only the XPhage side
  mechanized), and the trusted-foreign core: foreign
  code modelled as a function on the cell store
  returning a descriptor (pointer, length, tag,
  capsule bound, liveness) over one lent buffer, in
  the contract terms of the Rustonomicon's FFI and
  unsafe chapters and RustBelt's verification
  condition (Jung, Jourdan, Krebbers & Dreyer, POPL
  2018). Honest foreign code — no write outside the
  lent buffer, nonnull in-buffer return, length
  within capacity, expected tag, bound within the
  caller's depth, live result — preserves safety,
  reads within its length stay in the lent region,
  and honest calls compose. Lying foreign code
  breaks each clause in a concrete counterexample
  (null, over-capacity and negative length, wrong
  tag, too-deep bound, private-cell alias,
  undeclared private mutation behind a valid
  return), so the unconditional claim and the
  contract-alone claim are proved false, not merely
  unproved. Boundary checks recover the descriptor
  half exactly: the `ffi_require_len` /
  `ffi_require_nonnull_word` pre-checks prevent the
  call and leave the store unchanged, post-return
  validation accepts precisely the descriptors
  satisfying the checked clauses for any foreign
  function and never falsely rejects an honest one,
  and the XPhage-side guarantees (XP3010 zone
  placement, XP3014 no mutable alias, XP3017
  flagging, the revoked callback guard) survive
  because they never depended on foreign behaviour.
  What checks cannot recover is proved too:
  undeclared mutation is not rolled back, a dangling
  result passes descriptor validation, wrong
  contents in the lent buffer are safety-honest but
  functionally wrong, and nonnull is not valid.
  Foreign code that never returns, crashes,
  overwrites code or stack, or races from its own
  threads is outside the model and stays trusted,
  declared and counted by XP3017/XP3018 and
  `--unsafe-report`), and the tri-modular assembly and flux
  cores: assembly accepts only when every body matches
  a declared signature (XP2021) and sibling layers merge
  with no name collision, with checker soundness and
  completeness; `flux` is a cell store (read-over-write
  same/other cell, last assignment wins, distinct-cell
  assignments commute — McCarthy's array axioms again)
  whose dependency observer re-renders exactly the
  bound Vision nodes depending on the written cell, a
  dependency-respecting node outside the write is proved
  unchanged so skipping it cannot show stale output; a
  batch of writes lands in full before the batch observer
  re-renders exactly the nodes depending on a written
  cell, so no node renders a half-updated store — the
  glitch of Cooper & Krishnamurthi, "Embedding Dynamic
  Dataflow in a Call-by-Value Language" (ESOP 2006) —
  with batch composition, last-write-wins, unwritten
  cells untouched and disjoint batches commuting proved;
  and an Echo/task child touching flux is the XP3015 checker
  core (snapshot/channel/atomic touches cross, flux
  never). The Send/Sync summary core mechanizes the
  two-bit structural summary behind XP3016/XP3019:
  fields, collection elements and generic arguments
  combine by conjunction, a raw pointer or `flux`
  anywhere inside poisons both bits (proved by
  induction over the type shape), a closure type is
  Send but never Sync, `ref T` is Send exactly when
  `T` is Sync, `mut_ref T` is Send exactly when `T`
  is and never Sync, and a value capture crosses into
  a child exactly when both bits hold while a
  `ref`/`mut_ref` alias capture never crosses — the
  auto-trait derivation of the Rustonomicon ("Send
  and Sync") in this fragment's own form. The
  thread-semantics core mechanizes the interleaving
  those rules are sound for: a sequentially
  consistent cell store, thread actions (read /
  write / atomic increment), execution under an
  explicit schedule, and the data-race predicate
  over two threads' access sets. Proved: threads
  writing disjoint cells commute as whole
  executions, so every interleaving that runs both
  to completion ends in the sequential store
  (schedule independence — the operational content
  of ownership transfer plus read-only sharing);
  read-only sharing never races (Sync), disjoint
  access never races (Send/ownership), a
  write/read or write/write pair on one cell does
  race (the predicate is not vacuous — the shape
  XP3015/XP3016/XP3019 reject), and atomic
  increments on one cell commute with both landing
  (the synchronized case). The happens-before core
  mechanizes the ordering discipline behind that
  store: program order, spawn, join and mutex
  release-to-acquire edges, closed transitively
  (Lamport 1978); every edge goes forward in the
  execution, so the relation is acyclic and an
  execution respecting it is a sequentially
  consistent witness; spawn/join and mutex critical
  sections order the accesses around them, so
  protected conflicting accesses do not race; and in
  a race-free execution every conflicting pair is
  happens-before ordered consistently with the
  execution — the DRF-SC shape (Adve & Hill 1990;
  local DRF for relaxed accesses, Cho et al., PLDI
  2021) at fragment level. The weak-memory core adds
  the one atomic ordering the surface actually has —
  runtime loads are acquire, add/swap/CAS and
  `task_atomic_set` are acquire-release, and there is
  no relaxed access in the language: a release store
  synchronizes-with an acquire load of the same cell
  that reads from it (no intervening store), that
  edge feeds happens-before, and the message-passing
  litmus (plain data write, release flag store,
  acquire flag load, plain data read) is ordered end
  to end so the guarded accesses do not race. Read
  coherence is proved in the same shape (no store to
  the cell hides between a synchronizing pair), and
  a relaxed store/load pair is proved never to
  synchronize — the reason the surface offering no
  relaxed ordering keeps every atomic flag a valid
  guard. The RC11 core mechanizes the axiomatic
  model that edge lives in (Lahav, Vafeiadis, Kang,
  Hur & Dreyer, PLDI 2017): execution graphs with
  `po`/`rf`/`mo`, derived `fr`/`eco`/`sw`/`hb`/`psc`,
  and consistency as coherence (`hb;eco?`
  irreflexive), atomicity, SC (`psc` acyclic) and
  no-thin-air (`po ∪ rf` acyclic). Machine-checked
  verdicts: message passing and WRC forbid the stale
  outcome under release/acquire, load buffering is
  forbidden even relaxed, store buffering is allowed
  relaxed (a consistent execution is exhibited) and
  forbidden all-SC (a `psc` cycle); the four
  coherence shapes (WW/WR/RW/RR) and SC-per-location
  for writes are derived. The surface offers only
  acquire/release, so the relaxed/SC verdicts
  describe the model, not surface behaviour.
  `sw` is RC11's full form — releasing write or
  release fence, through the release sequence, read
  by an acquiring read or acquire fence — and `psc`
  includes the fence clause, so message passing
  through fences, release-sequence message passing,
  store buffering with SC fences, the atomicity
  lost-update shape and all-SC IRIW (independent
  reads of independent writes, through `psc`'s
  `hb?; fr; hb?` clause) are also machine-checked.
  The SC order is now RC11's full definition —
  `scb` (`po`, different-location program order
  sandwiching `hb`, same-location `hb`, `mo`,
  `fr`), `pscbase` and `pscF` — and all-SC store
  buffering, all-SC IRIW and SC-fence store
  buffering are re-proved against it. Simplification
  stated in the core: the release sequence's RMW
  step omits RC11's program-order prefix. Real OS
  threads, consume,
  relaxed/SC atomics in the surface, lock
  fairness/deadlock are not modelled. The DRF-SC
  core mechanizes the race definition and the
  visibility half of data-race-free sequential
  consistency (Adve & Hill 1990; Boehm & Adve,
  PLDI 2008): race-free executions order every
  conflicting plain pair by happens-before and
  coherence makes modification order agree, while
  message passing's data pair is race-free under
  release/acquire and racy without it. The full
  DRF-SC theorem over arbitrary programs is not
  claimed. The compilation-mapping core mechanizes
  the x86-TSO side (Owens, Sarkar & Sewell, TPHOLs
  2009): preserved program order drops only the
  store-to-load different-location edge, so message
  passing stale is TSO-forbidden under the
  plain-`mov` release/acquire mapping and SC-fence
  store buffering is TSO-forbidden; the
  store-buffer machine and AArch64 mapping are not
  modelled. Echo join is mechanized as
  synchronization — child writes happen-before
  parent reads after the join, cancellation keeps
  the ordering — and the FFI boundary packages frame
  isolation, return-bound capsule-escape rejection
  and the no-mutable-alias capability rule; foreign
  code itself is the trusted-foreign core above —
  safety conditional on honesty, the lying case
  counterexemplified clause by clause. Panic propagation is
  mechanized as abrupt termination (exit 101, no
  unwinding): division/modulo by zero and the
  `INT64_MIN / -1` overflow panic, a panicking
  subexpression in any position makes the whole
  evaluation panic, and the panic-free fragment
  agrees with the source semantics. The bounds
  contract is mechanized beside it: in-range
  `Vec` read/write returns exactly the element,
  out-of-range read/write and `pop` on empty are
  the panic, never a silent 0. Cleanup on the
  panic path and cross-thread panic are not
  modelled. Structured branch selection is
  mechanized: `if a < b` runs exactly one branch,
  and the untaken branch's panic does not fire.
  Label resolution, loops and flags state are not
  modelled. The
  generic-parameter core mechanizes the trusted-leaf
  judgement: substitution over type shapes (identity
  and composition laws) and the summary substitution
  lemma — summarizing an instantiated type is
  summarizing the generic body with each parameter's
  summary replaced by its argument's summary — so
  judging the concrete argument at the instantiation
  site is exact, neither optimistic nor pessimistic,
  and a raw-pointer/`flux` instantiation poisons a
  body that contains the parameter while a safe
  instantiation crosses. The generic `map` free
  theorems (length, identity, composition over an
  abstract element type) and parametric identity
  under its stated relation-respect hypothesis are
  the Reynolds (1983) / Wadler ("Theorems for free!",
  1989) content in this fragment's own form. The
  generic bounds/monomorphization core adds bounded
  parameters on the same shapes: a bound is a required
  Send/Sync pair read off the summary, the
  instantiation check rejects any argument missing
  its bound (no raw pointer past a `Send` bound),
  substitution preserves a summary requirement — the
  Featherweight Generic Java typing-preservation
  shape — bound weakening is free, and
  monomorphizing over parameter-free arguments leaves
  no parameter behind, per instantiation.
  Type-argument inference and per-instantiation code
  generation are not modelled. The nexus resolution
  core mechanizes trait coherence and conformance:
  under coherence (one impl per (nexus, type) pair)
  resolution is unique and table-order independent,
  adding a fresh pair keeps coherence while a second
  impl for an existing pair breaks it, method lookup
  prefers the impl's override and falls back to the
  nexus default exactly in the gaps, conformance
  fails exactly at a required method neither provided
  nor defaulted (XP2015's condition), and the orphan
  shape (nexus or type local, Rust RFC 1023 / Chalk)
  is stated, with definability by owner: an impl
  whose nexus and type share one owner is definable
  in exactly that package, and a package owning
  neither may not define it. The compiler enforces
  both halves — the overlap half as XP2022 (a
  duplicate `impl N for T` is rejected by the
  analyzer instead of leaking a backend redefinition
  error) and the orphan half as XP2023 across the
  boundary the merged AST can see: a stdlib nexus
  implemented in user code for a primitive, builtin
  or stdlib type is rejected, while a local nexus or
  a local forge/enum receiver is definable.
  Dependency-package files carry no origin in the AST
  yet and count as local, so that boundary, generic
  nexuses, associated types and specialization are
  not modelled or claimed. The overlap half now
  covers generic receivers: patterns (`Box<T>`,
  `Map<str, int>`) overlap when some concrete type
  matches both, pattern coherence keeps resolution
  unique for generic impls, and the compiler rejects
  generic/concrete and alpha-renamed overlaps as
  XP2022 instead of leaking a backend redefinition
  error (bounds on type parameters are not consulted;
  overlap is rejected conservatively). The recursive-type core mechanizes
  the coinductive visiting-set case: `mu` binds a
  type variable, the summary unfolds it once with
  the bound variable at the optimistic hypothesis
  `(true, true)` (the compiler's visiting-set hit;
  structural recursion on the type, so it always
  terminates), the pure cycle summarizes
  optimistically, and a raw pointer or `flux`
  anywhere in the unfolding poisons both bits under
  every hypothesis environment — coinduction cannot
  launder a poisoned field, however deep. Recursive
  values are finite linked-list trees, with
  map/append/sum laws by structural induction: the
  summary equations are the only coinductive part
  (RustBelt, Jung et al., POPL 2018, is where
  recursive types force step-indexing in the
  semantic model; Appel & McAllester, TOPLAS 2001).
  The mutually recursive forge core mechanizes two
  forges naming each other as a Lean mutual inductive
  block under strict positivity: field reads go both
  directions, a well-formed pair (every node at one
  capsule depth) keeps that depth through every read
  and round trip, reads are total (progress) with the
  result at the same depth (preservation), and size
  decreases along field reads so chains terminate.
  Recursive generic arguments beyond one container
  layer, layout/size computation and drop glue are
  not modelled. The probe exhaustiveness core mechanizes
  the coverage check the loan solver's join kill reads:
  a wildcard arm or every variant named is exhaustive,
  a missing variant is the witness against
  exhaustiveness, and redundancy is Maranget's
  usefulness question (JFP 2007) — an arm after a
  wildcard or a duplicated tag is not useful against
  the arms above it, an uncovered tag is — in the flat
  constructor case. The nested-pattern core
  mechanizes the recursion into payloads: patterns
  and values are two-field trees (scalar literal,
  pair, tagged variant whose payload is itself a
  pattern), matching is structural, and
  specialization on a variant tag (Maranget's
  `S(c, P)`: variant arms with that tag contribute
  their payload pattern, a wildcard arm a wildcard
  payload, other arms drop) is proved exact — a
  variant value is covered by the arms exactly when
  its payload is covered by the specialized arms —
  so nested usefulness and exhaustiveness reduce to
  the payload question, a duplicated nested arm is
  redundant at any depth, and a missing nested case
  lifts to a witness for the whole probe.
  The or-pattern/guard core mechanizes the two arm
  forms on top of the flat core: an or-arm expands to
  one row per alternative with coverage and
  exhaustiveness proved equal to the expanded rows
  (Maranget's specialization step), and a guarded arm
  contributes no coverage at all — a guarded wildcard
  neither makes a probe exhaustive, nor rescues a
  missing witness, nor makes a later arm redundant,
  because the guard can always be false. Nested
  or-patterns, guard expressions, binding consistency
  across alternatives, range patterns and witness
  printing are not modelled. The ownership
  checker core mechanizes the live/moved discipline:
  use-after-move and double-move are rejected
  (XP3001), reinitialising a moved binding restores
  it without touching other bindings, a branch join
  keeps a binding live exactly when both arms do, a
  loop body moving an outer binding kills it at the
  join (the XP3004 shape), and the XP3002 call
  conflict is aliasing-XOR-mutability within one
  call — shared `ref` arguments never conflict, a
  `mut_ref` beside anything naming the same binding
  does. The partial-move core mechanizes the
  field-place discipline behind the same XP3001:
  moved places are field paths under a root (`[]`
  the whole root, `[0]` a field, `[0, 1]` a nested
  field), two places alias exactly when one path is
  a prefix of the other (the compiler's
  `moved_places` / `lys_paths_alias`), so after
  moving one field out a sibling field stays usable
  while the moved place, its sub-places, its
  ancestors and the whole root are rejected,
  reinitialising a place clears every aliasing
  moved entry and restores it (restoring the whole
  root exactly when it was the only moved place),
  and the branch join is union of the moved sets —
  the Rust Reference's place discipline ("Moved and
  copied types": fields of a movable place are
  movable places, moving out deinitialises that
  location until reinitialised, a partially moved
  value cannot be used as a whole; Weiss et al.,
  "Oxide: The Essence of Rust", arXiv:1903.00982, is
  the source-level borrow-checker formalization this
  checker-core style follows), in this fragment's
  own form. The invalidation core mechanizes XP3008
  beside it: a borrow remembers its origin place,
  moving an aliasing place invalidates it and using
  it after is rejected, mutating/moving a place
  aliasing an iterated container inside the loop is
  rejected (nested frames included), sibling fields
  stay usable in both disciplines, invalidation is
  monotone and joins by union. Runtime-index places,
  cleanup order, provenance through calls and
  reborrow chains are not modelled, and per-point
  loan liveness is the loan core's. A flux cell is a
  behaviour sampled at
  assignment points (Elliott & Hudak, ICFP 1997) and the
  observer is the one-step demanded-dependency walk
  (Hammer et al., Adapton, PLDI 2014). Real rendering,
  the Fusion engine, emit/absorb order and thread
  scheduling are not modelled. `make check-formal` runs
  it when a Lean toolchain
  is present and says so loudly when it is not; CI checks it
  in the `formal-lean` job.

What this is not:

- **Not a mechanized proof of the language.** Only the
  fragment above is checked by a proof assistant. RustBelt
  mechanizes the safety argument for a core calculus of Rust
  (λRust) in Coq/Iris; we have not done that, and this
  document must not be read as claiming Rust-level proven
  safety for XPhage.
- **Not the whole language.** Floats, traits beyond
  the nexus coherence/conformance core above,
  generics beyond the
  substitution-lemma and bounds/monomorphization cores above, Echo beyond the two-child nursery core above
  (typed `EchoAgg` results; cancellation only as the
  two-child token core above; channels only as the
  bounded int queue core above, thread semantics
  only as the interleaving/race, happens-before,
  release/acquire and RC11 weak-memory cores above),
  FFI beyond the contract/guard and trusted-foreign
  cores above (the foreign implementation is never
  verified: honesty is a hypothesis, descriptor
  validation recovers the checked clauses only, and
  undeclared mutation, liveness and functional
  correctness stay trusted),
  handles beyond the `World<int>` core above,
  trust zones beyond the capability-list checker core
  above, tri-modular assembly beyond the signature/merge
  checker core above, flux beyond the cell/observer/batch/
  XP3015 checker core above, Send/Sync beyond the
  summary-algebra and recursive-type cores above, exhaustiveness beyond
  the flat, nested-pattern and or-pattern/guard cores above, ownership beyond
  the live/moved and partial-move checker cores
  above, and the rest of
  XPhage are outside the core. Their safety rests on the
  compiler's checks and the golden/native test suites, not on
  this document.
- **Not a verified compiler.** CompCert proves that compilation
  preserves semantics; XPhage's backends are not verified. The
  backend preservation subset core mechanizes that simulation
  for one backend shape (the XIL stack lowering) over literals,
  variables, arithmetic and `let`: executing the compiled code
  pushes exactly the source value and restores the environment,
  for every expression, environment and stack, so fragments
  compose. The register-backend core mechanizes the second
  shape over the same subset — a three-address register
  machine with watermark allocation, the LLVM/Lysogen
  lowering shape: the destination register ends holding the
  source value, every other register below the watermark is
  untouched (the frame condition), the environment is
  restored, and the two backend shapes are proved to agree
  on every program in the subset. The Lysogen emitter core
  goes one step further: a subset of the real x86_64
  emitter's integer instruction selection (`load_operand`'s
  `mov_imm64`/`load_slot`, `emit_arith`'s staging-slot
  general path and immediate path, `neg_r`, and
  `emit_compare`'s signed integer compare
  (`cmp`/`setcc`/`movzx`, signed and unsigned
  condition codes, modelled fused with its
  byte encoding), and signed/unsigned div/mod
  selection
  (panic guards plus `cqo`/`idiv`, truncating
  semantics, preservation for the non-panicking
  inputs)) is modelled
  with its accumulator discipline, preservation is proved
  (`rax` holds the source value, frame slots below the
  watermark untouched), it is proved to agree with the
  register shape, and the byte encoding of the modelled
  instructions follows the emitter's REX/opcode/ModRM
  arithmetic. Values are mathematical integers (no 2^64
  wrap); sized extension (`extend_rax` 8/16/32
  signed/unsigned) is modelled with range and
  boundary theorems. The linear-scan regalloc core
  mechanizes the write-through cache invariant (a
  cached callee-saved register always equals its
  frame slot, so cached and spilled loads agree)
  and interval-expiry register reuse; candidate
  exclusions are not modelled. The call/aggregate core mechanizes
  call frame isolation at the watermark (nested
  calls included) and heap-aggregate field
  read-over-write, distinct-field/identity
  independence and clone independence; argument
  registers, descriptor layout and retain/release
  counting are not modelled. The float/SSE core
  mechanizes opcode selection and exact-rational
  arithmetic (IEEE rounding/NaN outside it), and
  the AArch64 integer selection is proved to
  translate to the x86_64 subset on every program
  in the shared subset. The backend control-flow/call
  core mechanizes compiled `if`/`while`/one-argument
  call preservation on a program-counter machine:
  relative forward/backward jumps, compare-and-jump,
  explicit call frames and `ret`, proved for every
  source program, function table, environment, stack,
  frame stack and code placement whenever the source
  evaluates within its fuel (`compileC_preserves`;
  whole programs halt with exactly the source value,
  `compileC_program_halts`). The aggregate layer of
  that core mechanizes flat-pair construction and
  projection: a pair is two adjacent value-stack
  slots, construction concatenates the component
  segments, and `fst`/`snd`/`swap` are short shuffles
  over the existing `drop`/`bind`/`popEnv`/`load`/
  `unbind` instructions, proved for every aggregate
  expression, function table, environment, stack,
  frame stack and code placement whenever the source
  evaluates within its fuel (`compileA_preserves`;
  whole programs halt holding exactly the value's
  slots, `compileA_program_halts`; projection/swap
  beta laws at source level). The nested-aggregate
  layer on top of it mechanizes pairs of pairs at any
  depth by flattening: a nested value occupies the
  concatenation of its components' slots, its static
  shape fixes every shuffle width at compile time
  (`fst` drops the right component's slots, `snd`
  parks and restores them through the environment,
  `swap` parks every slot and reloads the components
  in the other order with contiguous `load` ranges),
  and shape soundness (`nEval_shapeOf`) ties the
  compile-time widths to the run-time slot counts
  (`nSlots_length`), proved for every nested
  aggregate expression, function table, environment,
  stack, frame stack and code placement whenever the
  source evaluates within its fuel
  (`compileN_preserves`; whole programs halt holding
  exactly the value's flattened slots,
  `compileN_program_halts`; projection/swap beta laws
  for components of any shape). The record layer on
  top of it mechanizes named-field records over
  nested pairs by the same flattening: a record
  occupies the concatenation of its fields' slots,
  duplicate names resolve to the first field at
  source level and in the static shape alike, and
  projection is a static shuffle (drop above, park
  the field in the environment, drop below, restore)
  whose widths the shape fixes, with shape soundness
  (`rEval_shapeOf`) tying them to the run-time slot
  counts, proved for every record expression,
  function table, environment, stack, frame stack
  and code placement whenever the source evaluates
  within its fuel (`compileR_preserves`; whole
  programs halt holding exactly the value's flattened
  slots, `compileR_program_halts`;
  projection-after-construction beta law). The deep
  record layer on top of it makes that record layer
  recursive: a field may itself be a record at any
  depth, flattening and the projection shuffle are
  unchanged, and shape soundness (`dEval_shapeOf`)
  plus the slot count law (`dSlots_length`) tie the
  compile-time widths to the run-time layout,
  proved for every deep record expression, function
  table, environment, stack, frame stack and code
  placement whenever the source evaluates within
  its fuel (`compileD_preserves`; whole programs
  halt holding exactly the value's flattened slots,
  `compileD_program_halts`;
  projection-after-construction beta law). Nested
  pairs and records over them at any depth, of
  mathematical integers only, with static shapes and
  field names. The sum layer on top of it mechanizes
  variants over deep records by the same flattening:
  a sum value is a tag slot, zero padding, then the
  payload's slots, both sides occupying the same
  static width (`1 + max` of the payload widths),
  construction knows the other side's shape, and
  case dispatch is the existing compare-and-jump,
  each branch dropping its padding, binding the
  payload into the environment, running and
  unbinding, with shape soundness under a static
  shape (`vEval_shapeOf`, branches agreeing) plus
  the slot count law (`vSlots_length`) tying the
  compile-time widths to the run-time layout, proved
  for every well-shaped sum expression, function
  table, environment, stack, frame stack and code
  placement whenever the source evaluates within its
  fuel (`compileV_preserves`; whole programs halt
  holding exactly the value's flattened slots,
  `compileV_program_halts`; case-after-construction
  beta laws). The heap layer on top of it
  mechanizes vectors over those flat values: a
  vector is one address slot, its cell a length
  header plus the elements' flattened slots (last
  element on top), and literal, push,
  dynamic-index get/set and length compile to five
  heap instructions over the control-flow machine
  embedded instruction-for-instruction
  (backward-jump and no-return safety proved for
  every earlier layer). Dynamic index arithmetic
  into the flattened cell is exact
  (`vecSlice_cellOf`, `vecSplice_cellOf`), shape
  soundness (`hEval_shapeOf`) and heap
  well-formedness are preserved, evaluation only
  appends, and preservation holds for every
  well-shaped heap expression, function table,
  environment, stack, frame stack, code placement
  and related heap whenever the source evaluates
  within its fuel (`compileH_preserves`; whole
  programs halt holding exactly the value's slots,
  `compileH_program_halts`). The modelled heap is
  persistent — push/set allocate a fresh cell
  where surface `Vec` mutates in place, so value
  semantics agree and space behaviour does not —
  that layer's elements are flat sum/record values
  only, and out-of-range is `none` where the
  surface panics. The nested-heap layer on top of
  it (`BackendNestedHeap`) removes the flat-element
  restriction: the element shape is recursive
  (`NHShape`), so a vector's elements may
  themselves be vectors to any depth
  (`Vec<Vec<T>>` and deeper), an inner vector
  occupying one address slot of its outer cell.
  The same five heap instructions run the compiled
  code unchanged — nesting needs no new
  instruction, only the recursive width arithmetic
  (vector = 1 slot). Shape soundness
  (`nhEval_shapeOf`), heap well-formedness,
  append-only evaluation and preservation for every
  well-shaped expression, function table,
  environment, stack, frame stack, code placement
  and related heap are proved as for the flat
  layer (`compileNH_preserves`,
  `compileNH_program_halts`). Honest scope: the
  heap stays persistent (value semantics agree,
  space behaviour does not), an inner address may
  be shared by several outer cells with no
  observable write through an alias and no
  acyclicity or reachability claim, out-of-range
  is `none` where the surface panics, and strings,
  closures and FFI are still not elements; the
  C++ emitter's `Vec` lowering is linked by the
  emitter layer below, not by this one.
  Sources: Reynolds, LICS 2002; Leroy, CACM
  52(7), 2009; Pierce, 2002, ch. 20. The emitter
  linkage layer (`BackendEmitterLink`) links the
  abstract machines to what the C++ transpiler
  actually emits for aggregates, variants and
  vectors, in translation-validation form (Pnueli,
  Siegel & Singerman, TACAS 1998): a model of the
  emitted shapes — `forge` as a struct with fields
  in declaration order and fieldwise equality,
  `spawn` as default-construct plus assignments in
  written order, `enum` as `XpTag` plus
  `std::variant` (monostate / single / tuple
  alternatives in declaration order), construction
  as `make_<Variant>` writing tag and
  `in_place_index` together, `probe` as a
  first-match if/else chain whose guarded
  `std::get<idx>` reads back exactly the
  constructed payload, and `Vec<T>` as `_xp_vec`
  value semantics with bounds-checked
  get/set/pop (out-of-range exactly the panic,
  negative indices included) — proved for every
  modelled shape (`getField_assignFields`,
  `variantPayloadAt_makeVariant_self`,
  `probeVariant_no_match`, `vecGet_eq_none_iff`,
  `vecGet_set_self`/`vecGet_set_other`,
  `vecPop_push`, `vecVec_wf_iff`, type-lowering
  name/order/arity preservation), plus a 24-row
  linkage table of exact emitted-C++ fragments
  that `tests/formal/check_emitter_linkage.py`
  (run by `make check-formal`) checks against the
  real emitter's `--emit=cpp` output for a corpus
  program it also builds and runs, with a
  flipped-fragment self-test. Honest scope: a
  finite corpus and fragment table, not a proof
  that the emitter refines the model on every
  program (CompCert's standard, Leroy, CACM
  52(7), 2009, is not met); scalar int/bool/str
  payloads in the type model, float/char/closure
  fields, generics, impl methods, hash emission,
  Map/Set, capacity/growth, padding/layout and
  the other backends' emitters are outside, and
  panic is `none` with its message pinned only
  as a fragment. Sources: Pnueli, Siegel &
  Singerman, TACAS 1998; Leroy, CACM 52(7),
  2009; Appel, *Modern Compiler
  Implementation*, 1998, and Appel & Jim, POPL
  1989 (tagged-union/closure representation);
  cppreference, "std::variant" (C++17
  index/get semantics). The model and proofs are
  this project's own. The closure layer over the sum layer
  mechanizes defunctionalized closures: a closure
  value is a code tag slot on top of its captured
  environment flattened into slots (flat integer
  captures, snapshot by value at creation, last
  capture nearest the tag), creation builds the
  captures then pushes the tag, and application is
  one new indirect-call instruction (`callInd w`,
  `w` the static capture width) that pops the
  argument, the tag and the capture slots, looks
  the tag up in the compiled lambda table at run
  time, and enters that body with environment
  `arg :: captures` -- `var 0` the argument,
  `var (i+1)` capture `i` -- over the explicit
  frame stack, returning by `ret`. Compiled
  sum-layer segments embed into the closure machine
  instruction-for-instruction with the simulation
  transfer proved as for the heap machine, shape
  soundness (`kEval_shapeOf`, under a well-shaped
  lambda table whose bodies are integer-shaped)
  plus the slot count law (`kSlots_length`) tie the
  compile-time capture widths to the run-time
  layout, and preservation holds for every
  well-shaped closure expression, function table,
  lambda table, environment, stack, frame stack and
  code placement whenever the source evaluates
  within its fuel (`compileK_preserves`; whole
  programs halt holding exactly the value's slots,
  `compileK_program_halts`; apply-after-create,
  capture-projection and let-bound reconstruction
  beta laws, `kEval_app_lam`,
  `clos_capture_projection`,
  `kEval_letK_closVar_app`). A closure chosen by a
  branch, let-bound and read back from its parked
  slots (`closVar`), or created inside a body and
  applied there dispatches by its run-time tag, and
  a body recreating its own tag with updated
  captures is recursion by re-creation, bounded by
  fuel. Honest scope: lambda bodies return an
  integer (no general closure-returning body;
  two-argument currying is the separate layer
  below), captures are flat scalars only (no captured
  aggregate, closure or heap value, no
  self-referential closure cell), the heap-vector
  layer is not combined with this one (no vector of
  closures, no captured vector), and FFI, strings
  and the C++ emitter's closure lowering are
  outside. Sources: Reynolds, "Definitional
  Interpreters for Higher-Order Programming
  Languages", Proc. ACM Annual Conference 1972,
  pp. 717-740 (defunctionalization); Appel,
  *Modern Compiler Implementation*, 1998, and
  Appel & Jim, "Continuation-Passing,
  Closure-Passing Style", POPL 1989 (closure as
  code pointer plus flat environment); Leroy,
  *CACM* 52(7), 2009 (simulation discipline). The
  model and proofs are this project's own.
  The currying layer (`BackendCurry`) mechanizes
  two-argument currying by partial application over
  the closure machine: a `clos2` value is a code tag
  plus flat captured scalars snapshot by value, the
  first application (`papp`) does not dispatch but
  builds a first-class `part` value storing the
  first argument beside the captures, and the second
  application (`app2`) dispatches on the stored tag
  into the same lambda table, entering the body with
  environment `arg2 :: arg1 :: captures` (`var 0`
  the second argument, `var 1` the stored first
  argument, `var (i+2)` capture `i`). Compilation
  needs no new machine instruction: `app2` is the
  existing indirect dispatch `callInd (w+1)`, the
  stored argument riding as the nearest capture
  slot, and `papp` is a slot shuffle (park the
  closure-plus-argument slots in the environment,
  reload them in partial-value layout, unbind;
  `curryShuffle_preserves`). A branch may choose the
  `clos2` that is partially applied, a let-bound
  partial value is read back from its parked slots
  (`partVar`) and may be applied to several second
  arguments, the stored argument and captures being
  the snapshot from partial-application time.
  Preservation holds for every well-shaped curry
  expression, function table, lambda table whose
  bodies are integer-shaped, environment, stack,
  frame stack and code placement whenever the source
  evaluates within its fuel
  (`compileCurry_preserves`; whole programs halt
  holding exactly the value's slots,
  `compileCurry_program_halts`), with shape
  soundness (`curryEval_shapeOf`), the slot count
  law (`currySlots_length`) and the beta /
  uncurrying and let-bound reconstruction laws
  (`curryEval_app2_papp_lam2`, `curry_projection`,
  `curryEval_letC_partVar_app2`) at source level.
  Honest scope: exactly two arguments (a `part`
  value cannot be partially applied again, lambda
  bodies still return an integer, so no general
  closure-returning body and no three-or-more
  argument curry chain), arguments and captures are
  flat scalars only (no captured or stored
  aggregate, closure or heap value, no
  self-referential cell), the sum/heap layers are
  not combined with this one, and strings and the
  C++ emitter's currying lowering are outside.
  Sources: Schönfinkel, *Math. Ann.* 92, 1924, and
  Curry & Feys, *Combinatory Logic* vol. I, 1958
  (currying / partial application); Reynolds, Proc.
  ACM Annual Conference 1972 (defunctionalization);
  Appel & Jim, POPL 1989 (closure conversion);
  Leroy, *CACM* 52(7), 2009 (simulation discipline).
  The model and proofs are this project's own.
  The FFI layer mechanizes extern calls over a
  foreign table: a declared signature
  (`ForeignSig`) gives each foreign id its arity,
  the foreign side (`ForeignTable`) maps the
  marshalled argument slots to an optional result
  slot (`none` is foreign failure or an unknown
  id), and a well-formed table (`ForeignWF`) only
  ever answers at its declared arity, so an
  undeclared id always fails. Arguments compile
  left to right, one flat integer slot each, last
  argument on top, and one new instruction
  (`callExt id arity`) pops exactly the declared
  arity of slots, restores source order for the
  foreign table, and pushes the single result slot,
  leaving the caller stack below the argument
  frame untouched. The marshalling width comes
  from the declared signature, as a prototype
  drives a real FFI call, so preservation holds
  for every signature, foreign table, well-formed
  expression (`EExprWF`: every extern site
  supplies exactly its declared arity), code
  continuation and caller stack whenever the
  source evaluates within its fuel
  (`compileE_preserves`; whole programs halt
  holding exactly the result slot,
  `compileE_program_halts`). Foreign failure and
  a call to an undeclared id fail on both sides
  (`compileE_extern_failure`,
  `compileE_extern_undeclared`), literal arguments
  reach the foreign side in source order
  (`eEval_extern_lits`), and an ill-formed-arity
  site is outside the theorem -- the machine would
  consume caller slots, shown by example. Honest
  scope: scalar integer arguments and one scalar
  result only (no strings, pointers, aggregates,
  floats, variadic calls or struct returns); the
  foreign side is an opaque pure function, so no
  callbacks or re-entry into XPhage, no foreign
  side effects or state, and no ownership transfer
  across the boundary; the real C ABI (registers,
  alignment, calling convention, symbol
  resolution) and the C++ emitter's extern
  lowering are outside, as is combining this layer
  with the heap/closure layers. Sources: Matthews
  & Findler, "Operational Semantics for
  Multi-Language Programs", ACM *TOPLAS* 31(3),
  2009 (the boundary where control and values
  cross between languages); Patterson & Ahmed,
  "The Next 700 Compiler Correctness Theorems",
  *Proc. ACM Program. Lang.* 3 (ICFP), 2019
  (correctness in the presence of linking with
  foreign components); Leroy, *CACM* 52(7), 2009
  (simulation discipline). The model and proofs
  are this project's own.
  Control flow beyond that
  fragment (assembler encoding beyond relative
  offsets), the panic paths themselves and the C++
  emitter are outside it. The LLVM core mechanizes the
  corresponding IR-emission subset (`ConstantInt`,
  `CreateLoad`/`CreateStore` over `alloca` slots,
  `CreateAdd`/`CreateSub`/`CreateMul`/`CreateNeg`
  over SSA registers, destination-directed with a
  fresh-register watermark): preservation with
  register and alloca frame conditions, and
  agreement with the Lysogen subset on every
  program in the shared subset. In that LLVM core,
  control flow, calls, aggregates, floats, GEP,
  poison/undef and the optimization pipeline are not
  modelled.
  The DRF-SC deepening names the candidate SC
  order (`hb ∪ mo ∪ fr`, closed) and proves
  race-free conflicting plain accesses are
  comparable in it, plain writes are
  modification-ordered as it orders them, and
  no plain read sees a value a
  happens-before-earlier plain write overwrote.
  The total-order construction then builds the
  one sequential order for a finite execution
  (rank by candidate predecessors, ties by event
  id): total, transitive, extending program
  order, reads-from, modification order and
  from-read, with every read seeing the last
  preceding write to its location in that order.
  Candidate acyclicity is now settled as far as
  the graph axioms allow: it does not follow from
  consistency plus race-freedom alone — the
  exhibited relaxed store-buffering execution is
  consistent, race-free (only plain-plain pairs
  race), and candidate-cyclic, matching the
  sources' restriction that DRF-SC covers races
  only on SC accesses (Boehm & Adve, PLDI 2008;
  Lahav et al., PLDI 2017).  Each edge class alone
  is acyclic (`hb`/`mo` antisymmetric, `fr`
  antisymmetric up to the RMW self-loop), one
  `hb` segment against one `eco` segment never
  cycles (coherence), and both candidate orders
  are proved acyclic in the plain-only regime
  (race-free, program order total within a thread
  and no RMW as explicit hypotheses) and in the
  all-SC regime (every candidate edge is a `psc`
  edge, `rf` through synchronizes-with), which
  discharges the construction's irreflexivity
  hypothesis there.  Acyclicity for the mixed
  surface discipline is now settled negatively
  at the graph level: release/acquire store
  buffering (plain initial writes, release
  writes, acquire reads stale) is consistent,
  race-free, surface-modes-only, and
  candidate-cyclic, so neither candidate order
  is acyclic there — matching the sources,
  whose DRF-SC guarantee covers races only on
  SC accesses, which the surface does not
  have.  What holds is the guarded plain
  package: a coherence step between plain
  events is happens-before in any mixed
  execution, and under a plain-location
  discipline (a plainly accessed location is
  accessed only plainly) coherence order
  between plain events is happens-before and
  the plain candidate order is acyclic.  The
  surface-to-graph translation core now
  mechanizes the first step from programs to
  graphs (Batty et al., POPL 2011): threads
  as lists of plain/acquire/release/acq-rel
  accesses translate to an execution graph
  whose program order is irreflexive,
  transitive, thread-respecting and total
  within a thread, preserving thread,
  location, value, kind and mode, never
  relaxed, SC or a fence; the guarded
  message-passing program has no consistent
  execution where the flag is seen but the
  data read is stale, and surface races
  correspond exactly to graph races.
  Reads-from and modification order are
  candidate choices judged by the consistency
  axioms, not generated by an operational
  semantics; control flow, value-dependent
  branching, spawn/join and fences are not
  modelled, initial writes are an ordinary
  thread (race-freedom statements must
  exclude initial-write pairs), and deriving
  the plain-location discipline from surface
  program semantics remains stated, not
  claimed.
  The store-buffer core mechanizes the FIFO
  buffer operationally (forwarding, drain-all
  preserving loads, fence readiness, FIFO
  flag-after-data visibility) and the AArch64
  `ldar`/`stlr` mapping axiomatically (MP stale
  and release/acquire SB forbidden, plain
  store-to-load dropped); coherence protocol
  and `dmb` domains are not modelled.
  The IEEE 754 core mechanizes the specials
  (NaN propagation, invalid operations, signed
  infinity on division by zero, NaN unordered)
  and ties-to-even nearest rounding on the
  scaled grid with the half-ulp error bound.
  The binary64 encoding core adds the exponent
  fields themselves: classification by reserved
  field, unbiased exponent range −1022..1023 for
  normals, scaled significand/exponent decoding,
  gradual-underflow adjacency (largest subnormal
  and smallest normal consecutive at exponent
  −1074, smallest subnormal 2^-1074), the finite
  ordering key across that boundary, and
  underflow rounding on the subnormal grid.
  The binary32 core adds the 1/8/23 format
  itself: classification splitting NaNs by the
  quiet bit (top trailing bit) into quiet and
  signalling with a 22-bit payload, unbiased
  exponent range −126..127, scaled decoding
  with gradual-underflow adjacency at 2^-149,
  and encode/decode as exact inverses between
  valid fields and 32-bit words (distinct
  payloads are distinct encodings).  Quieting
  sets the quiet bit and preserves sign and
  payload — a signalling NaN becomes the quiet
  NaN carrying its payload, quieting an
  already-quiet NaN is the identity — in both
  binary32 and binary64 (51-bit payload), and
  the arithmetic NaN result is quieting
  propagation from the first NaN operand, else
  the canonical quiet NaN (0x7fc00000), always
  quiet and abstracting to the specials core's
  NaN; the result sign/payload an implementation
  returns are unspecified by IEEE 754, so the
  sign-preserving choice is a stated refinement,
  not a claimed requirement.  Correct rounding
  is proved in optimality form on the scaled
  grid: no other grid point is nearer the exact
  value, off a tie the nearest point is unique,
  and ties go to even.  Aligned addition rounds
  the exact sum once on its slice, and
  normalised binary32 significand multiplication
  (normal significands, renormalisation slice
  choice and the round-up carry to 2^24
  included) returns a normalised significand
  with exponent bump 0 or 1, nearest to the
  exact product on its slice, ties to even, and
  exact when the product lands on the grid.
  Addition renormalisation/cancellation,
  subnormal results, exponent overflow to
  infinity, division/square-root/fused
  multiply-add, directed rounding modes,
  signed-zero arithmetic, exception flags and
  emitter selection of these operations are not
  modelled.
  The liveness core mechanizes the backward
  equation (uses live before, definitions kill,
  flow across non-defining instructions), the
  spill-the-latest-ending heuristic with its
  maximality property, spill unobservability,
  and greedy admission soundness. The CFG core
  adds the control-flow form: the backward
  operator over successors is monotone, its
  least fixpoint (intersection of pre-fixpoints)
  satisfies the liveness equations exactly, and
  liveness is characterized both ways by a CFG
  path to a use with no intervening definition —
  loop back edges included. Finite iteration
  from empty is sound and reaches every path
  witness within its length. The interval
  construction core mechanizes the emitter's
  exact construction: parameters touch at 0,
  every definition and use touches at its
  linearised position, and live-in/live-out
  blocks widen the interval to their span
  boundaries. The point set is characterized
  exactly, both endpoints are attained by
  points of it, every definition and use lies
  inside, a parameter starts at exactly 0, and
  the interval is the least covering interval —
  endpoints exact, not padded. Widening only
  widens, a variable live through a block
  covers the block's whole span, stream
  liveness is a use with no intervening
  definition, two variables used at one
  position have overlapping intervals so greedy
  admission never gives them one register, and
  disjoint point sets give non-overlapping
  intervals. Def/use extraction from IR
  instructions, block layout arithmetic,
  joining the live-in/live-out flags to the CFG
  fixpoint, candidate exclusions, the
  use-density spill heuristic and SSA-form
  intervals are not modelled.
  The call ABI core mechanizes SysV argument
  placement (integer/float banks independent,
  stack overflow in order) and descriptor
  layout (forge offsets as prefix sums, fields
  disjoint, enum tag plus widest payload). The
  MEMORY-class core adds eightbyte classification
  itself: field-class merging, post-merger
  cleanup (any MEMORY eightbyte, malformed
  X87UP, over-two-eightbytes without the vector
  SSE/SSEUP shape, unaligned fields and
  over-eight-eightbytes all go to memory; a
  stray SSEUP converts to SSE), whole-argument
  stack placement in eightbyte-rounded slots,
  no splitting when registers run out, and the
  hidden sret pointer for MEMORY returns. Mixed
  eightbytes within two (`{double, long}`) stay
  in registers. The variadic/Windows/AAPCS64 core
  adds the three remaining placement conventions
  (System V AMD64 psABI §3.2.3, Microsoft's x64
  calling convention, Arm AAPCS64): SysV `al` is
  exactly the number of vector registers the
  placement uses, capped at 8 — the value the
  Lysogen emitter loads on extern calls; Windows
  x64 places the first four arguments by position
  in RCX/RDX/R8/R9 or XMM0–XMM3 with the rest on
  the stack above the always-reserved 32-byte
  shadow space (no Lysogen emitter exists for
  Windows — placement there is LLVM's/the C++
  compiler's, so this models the convention
  itself); AAPCS64 counts x0–x7 and v0–v7
  independently with stack overflow, and an HFA of
  1–4 same-type float members rides consecutive v
  registers wholly or not at all, mirroring the
  LLVM backend's extern-FFI classification (the
  Lysogen AArch64 emitter passes aggregates as
  one-word pointers). Every placement is proved
  injective with stack offsets strictly increasing
  in argument order. C++ invisible references, the
  variadic register save area, Windows variadic
  float duplication and Apple arm64 variadic stack
  passing are not modelled.
  The orphan core now covers the
  dependency-package boundary: origin is the
  manifest identity of the nearest `xpm.toml`
  ancestor — repository (or publisher) plus name
  and version, falling back to the ancestor
  directory when the manifest carries no full
  identity (stdlib its own origin, manifest-less
  unknown and unenforced). Two copies of the
  same package version are one owner wherever
  they sit; the same name at two versions, or
  under two publishers, is two owners; and a
  `use` re-export never transfers ownership from
  the declaring package. Definability is exactly
  ownership of the nexus or type package, and
  the compiler enforces XP2023 across that
  boundary with golden fixtures for the
  same-version copy, the versioned duplicate and
  the re-export shapes. Fundamental-type
  locality is now mechanized over receiver type
  expressions (Rust Reference orphan rules; RFC
  1023/2451): locality flows through the
  fundamental wrappers `ref`/`mut_ref`/`Box` and
  stops at every non-fundamental head, whose own
  owner decides — so `Vec<Local>` and
  `Option<Local>` are not local to `Local`'s
  package (neither head is fundamental), a tuple
  or bare parameter is local to nobody, and a
  local head applied to a foreign argument is
  local. Type locality has a unique owner, so
  two packages definably implementing one nexus
  for one receiver are each the nexus owner or
  that unique owner; with neither owning the
  nexus they must be the same package. The
  compiler's head-only XP2023 check already
  rejects `Vec<Local>`/`Option<Local>` (golden
  fixtures pin both); `ref`/`mut_ref`/tuple
  receivers do not parse in impl position today
  and there is no builtin `Box`, so those forms
  state the rule for the type expressions
  themselves. Covered type parameters, nexus
  type arguments and registry verification of
  the manifest fields are not modelled.
  The compiler-semantics composition core
  mechanizes CompCert-style preservation
  (Leroy, CACM 2009) for the arithmetic
  fragment: observable behaviours
  (terminate/wrong/diverge), behaviour
  refinement with no new wrong behaviour,
  and monadic composition of partial,
  possibly failing, semantics-preserving
  passes, instantiated with the stack,
  register, Lysogen x86_64, LLVM-subset and
  AArch64 fragment backends, a proved
  constant-folding pass and a checked
  fold/bound/lower pipeline — all five
  backends agree with the source value on
  the fragment, optimized or not.  Parsing,
  semantic analysis, full-surface lowering,
  the real optimization pipeline, assembling
  and linking are not modelled; this is
  composition infrastructure for the
  fragment, not a verified whole compiler.
  The dead-assignment-elimination core mechanizes
  backward liveness over the single-thread
  statement fragment (Kildall, POPL 1973, in its
  backward form: assignment and reads kill their
  target, expressions generate their uses, branches
  union; Leroy, CACM 2009, on dead-code
  elimination proved against observable behaviour
  rather than every register): an assignment whose
  target is not live-out becomes `skip`, writes,
  reads, acquire reads and release writes are
  never removed, and preservation holds in both
  directions under the weakened observation — same
  trace, same final memory, same value in every
  live-out register — including composed after
  copy propagation, which removes the copy
  assignment itself exactly when its target is
  dead.  Liveness is structural recursion with
  bounded repeats unrolled, not a control-flow
  fixpoint; inlining, LICM, scheduling and full
  SCCP remain unmodelled, and this is not a
  whole-language claim.
  The inlining core adds a call form to the
  fragment — a zero-argument pulse whose body
  shares the caller's register file — and a
  size-threshold inliner (Muchnick, 1997, on
  size-gated procedure inlining; Appel, 1998, on
  inlining enabling interprocedural optimization):
  splicing a body at or under the bound preserves
  runs exactly in both directions at every bound,
  never increases call sites, and removes every
  call when the bound covers the largest body.
  No arguments, return plumbing, alpha-renaming
  or recursive calls are modelled; LICM,
  scheduling and full SCCP remain unmodelled, and
  this is not a whole-language claim.
  The loop-invariant-code-motion core hoists an
  invariant assignment heading a bounded repeat's
  body before the loop (Muchnick, 1997, on loop
  optimization and the zero-trip side condition;
  Allen, SIGPLAN 1970, on the dataflow framing):
  a writes analysis frames runs to the registers
  they may define, and under the invariance
  condition — target and operands unwritten by
  the rest of the body — preservation holds
  exactly in both directions for a loop running
  at least once.  Only the heading-assignment
  pattern over bounded repeats is modelled;
  full SCCP remains unmodelled, and this is
  not a whole-language claim.
  The instruction-scheduling core reorders a
  straight-line assignment block only by
  adjacent swaps of Bernstein-independent
  neighbours (Bernstein, IEEE Transactions on
  Electronic Computers, 1966: write/write,
  write/read and read/write sets disjoint;
  Muchnick, 1997, and Allen & Kennedy, 2002,
  on dependence-preserving reordering):
  independent assignments commute exactly,
  every such reordering preserves runs in
  both directions and is a permutation of the
  block, and a list scheduler pushing each
  instruction as late as its dependences
  allow is proved to stay inside that
  licence.  Assignments only — reads and
  writes keep their order, no scheduling
  across branches, loops or calls, no latency
  or resource model; C++ front-end refinement
  remains unmodelled, and this is not a
  whole-language claim.
  The memory-dependence scheduling core extends
  that licence to plain loads and stores beside
  assignments (Allen & Kennedy, 2002, ch. 2:
  two accesses to one location with at least one
  store are dependent — true, anti and output;
  Muchnick, 1997, on alias analysis as the
  licence for moving loads past stores):
  independence adds the memory condition — same
  location only when both accesses are loads —
  to the register Bernstein conditions, is
  exactly the absence of the named register and
  memory dependences, and an independent adjacent
  pair swaps in both directions with same final
  registers and memory and traces equal as
  multisets, the trace order itself permuting.
  Literal locations only (real alias analysis
  unmodelled), plain accesses only
  (acquire/release never reordered), and this is
  not a whole-language claim.
  The SCCP core rebuilds constant propagation
  on the Wegman–Zadeck lattice — undefined,
  constant, overdefined (Wegman & Zadeck,
  TOPLAS 1991; Cousot & Cousot, POPL 1977, on
  the soundness relation): the meet is the
  least upper bound in the information order
  with height two strict steps per register,
  abstract evaluation is sound, a constant
  branch condition makes only one edge
  executable so a dead arm cannot poison a
  live constant, preservation holds exactly
  in both directions, and modelled worklist
  rounds over block transfer functions only
  gain information and preserve agreement,
  with a stable round a fixpoint.  Structured
  control flow with bounded repeats unrolled;
  no SSA form, phi nodes or sparse def-use
  worklist; this is not a whole-language
  claim.
  The SSA core adds the data layer sparse SCCP
  runs on (Cytron, Ferrante, Rosen, Wegman &
  Zadeck, TOPLAS 1991: single assignment and
  phi-functions at merges; Wegman & Zadeck,
  TOPLAS 1991, executable edges and the sparse
  worklist): versioned names with a lattice
  value per version, phi values as least upper
  bounds of incoming versions, constant phis
  sourced from and agreeing with constant
  incoming versions, executable-predecessor
  phis that ignore dead arms entirely,
  duplicate-free definition lists that never
  disturb an earlier version, and def-use edges
  routing a changed name exactly to its recorded
  uses.  Data layer only — no dominance
  computation, renaming pass or proved sparse
  solver — and this is not a whole-language
  claim.
  The modelled front-end tables are refined
  against the real C++ implementation
  mechanically: `tests/formal/check_refinement.py`,
  run by `make check-formal`, extracts the
  C++ keyword table, emitted operator
  spellings, type-suffix table, `Prec` enum
  composed with `token_prec`, the
  right-associative operator set and the
  diagnostic registry, and fails on any
  disagreement with the modelled tables
  (83 keywords exact in source order, 48
  operator spellings, suffixes exact in
  longest-match order, precedence for every
  spelling, eleven assignment operators, and
  the full 77-code diagnostic registry pinned
  in the model and checked exactly, in
  registry order).  The modelled
  tables are pinned in full in Lean.  This is
  table refinement only, not behavioural
  refinement: it does not show the C++ lexer,
  parser or analyser behave as the model does
  beyond these tables, and it is not a
  whole-language claim.
  The diagnostic registry is pinned in full:
  all 77 codes, in registry order, checked
  exactly against `diagnostic.cpp` on every
  `make check-formal`, closing the 55-code
  inventory gap the table check previously only
  reported.  Registry refinement only — no code
  is shown to be emitted where it should be,
  and messages, spans and severities are not
  refined — and this is not a whole-language
  claim.
  Behavioural refinement goes one step past the
  tables for the lexer: the modelled lexer's
  token streams are pinned on a seven-input
  corpus in Lean, and `make check-formal` runs
  `tests/formal/check_lex_behaviour.py`, which
  compiles a driver around the real C++ lexer
  and checks it produces exactly those streams
  on exactly those inputs — maximal munch where
  it bites (keyword against longer identifier,
  three-character operators, tuple indices),
  comments, suffixed and radix literals,
  strings, f-strings and char literals.  A
  corpus differential, not a proof over all
  inputs; positions, error recovery and
  parser/analyser behaviour remain unrefined,
  and this is not a whole-language claim.
  The alias-worklist core gives the Andersen
  constraint layer its solver: a concrete
  fact-list worklist whose rounds add every
  fact one constraint application forces,
  proved to stay inside every solution (so
  the result is the least, most precise
  sound answer), to reach every derivable
  fact in finitely many rounds, to be a
  solution exactly when a round adds
  nothing, and to terminate within the size
  of a finite fact universe closed under
  the step.  Field sensitivity and context
  sensitivity are name encodings into the
  same constraint language — a field
  location `2 * (base * 256 + field) + 1`,
  a variable in a calling context
  `2 * (context * 65536 + var)` — proved
  injective on their bounded ranges and
  disjoint by parity, with examples showing
  a seeded field deriving nothing about its
  sibling and a copy in one context deriving
  nothing in another (Andersen, DIKU 94/19,
  1994; Pearce, Kelly & Hankin, PASTE 2004;
  Shivers, PLDI 1988; Smaragdakis &
  Balatsouras, 2015).  Abstract constraint
  list only: no proof the real backend runs
  this solver, fields bounded below 256,
  one flat context number rather than call
  strings, no heap cloning or flow
  sensitivity, and this is not a
  whole-language claim.
  The dominator-algorithm core mechanizes
  the computation the SSA-construction core
  only defined, in the iterative dataflow
  form Cooper, Harvey & Kennedy start from:
  candidate dominator sets shrink from every
  block by `Dom(entry) = {entry}` and
  `Dom(n) = {n} ∪ ⋂ Dom(preds)`, a finite
  candidate potential bounds the rounds to a
  fixpoint, and the fixpoint is exact —
  computed membership if and only if
  dominance over paths, soundness by a path
  invariant and completeness by the
  greatest-fixpoint argument — with the
  immediate dominator extracted as the
  strict computed dominator contained in
  every other strict computed dominator's
  set (Cooper, Harvey & Kennedy, Rice
  TR-06-33870, 2001; Lengauer & Tarjan,
  TOPLAS 1979; Kildall, POPL 1973).
  Set-based dataflow only: not the intersect
  walk over idom pointers and not
  Lengauer–Tarjan, no complexity bound
  beyond termination, hypotheses explicit
  (finite block list containing every edge
  endpoint), and this is not a
  whole-language claim.
  The iterated-frontier core proves phi
  placement minimal: the iterated dominance
  frontier of the definition sites, defined
  inductively (frontier of a definition,
  then frontier of a placed phi), is a valid
  placement — closed under the frontier of
  definitions and placed phis — and every
  valid placement contains it, so it is the
  least such placement.  Cytron's worklist
  over frontier lists read off the computed
  dominator sets terminates within the block
  count and places exactly the iterated
  frontier (Cytron, Ferrante, Rosen, Wegman
  & Zadeck, TOPLAS 1991; Cooper, Harvey &
  Kennedy, 2001).  Minimality is against the
  stated valid-placement predicate, not the
  convergent-paths formulation of minimal
  SSA; pruned SSA is not modelled, and this
  is not a whole-language claim.
  The concrete-solver core mechanizes the
  worklist implementation behind the abstract
  termination argument: an environment plus a
  queue of SSA names, pop and re-evaluate the
  transfer function, enqueue uses on change.
  The measure — remaining potential scaled
  past any single queue growth, plus queue
  length — strictly decreases at every step,
  so the queue empties within measure-plus-one
  steps; the stability invariant (an unqueued
  name is already at its transfer value,
  preserved because a change enqueues exactly
  the names that can observe it) makes the
  empty queue a fixpoint, reached by
  information gain only (Wegman & Zadeck,
  TOPLAS 1991; Kildall, POPL 1973; Cousot &
  Cousot, POPL 1977).  Transfer and use lists
  are parameters under explicit gain,
  bounded-uses and locality hypotheses; no
  proof the real backend's SCCP transfer
  satisfies them, and this is not a
  whole-language claim.
  Ownership behavioural refinement pins the
  XP3xxx borrow block the XP2xxx corpora left
  unrefined: ten programs covering XP3001
  use of moved value, XP3002 double mutable
  borrow, XP3003 mutation through a read-only
  ref, XP3004 move inside a loop, XP3005
  returning a ref to a local, XP3006 moving a
  borrowed value into `own`, XP3007 stored
  borrow and XP3008 invalidated container
  iteration — code, span, severity, underline,
  help and message — plus two clean
  borrow/move programs that must analyse ok,
  checked against the real C++ analyser by
  `tests/formal/check_ownership_behaviour.py`
  in `make check-formal` (Leroy, CACM 2009;
  Maranget, JFP 2007; Weiss et al., Oxide,
  arXiv:1903.00982).  Corpus differential
  only, and this is not a whole-language
  claim.
  Ownership-rest behavioural refinement
  pins the sema-emitted remainder:
  sixteen programs covering XP3009 capsule
  escape, XP3015 mutable global in a
  task/Echo child, XP3016 non-Send capture,
  XP3017 malformed FFI contract, XP3018
  uncontracted pointer extern (warning),
  XP3019 non-Sync shared closure, XP3020
  loan invalidated while live, XP3021
  local loan into a storing callee, partial
  moves and a reborrow chain — full
  emission row each — plus five clean
  programs, checked against the real C++
  analyser by `tests/formal/
  check_ownership_rest_behaviour.py` in
  `make check-formal` (Tofte & Talpin,
  Inf. Comput. 1997; Jung et al., RustBelt,
  POPL 2018; Findler & Felleisen, ICFP
  2002; Polonius loan analysis; Jung et
  al., Stacked Borrows, POPL 2020).  The
  Echo shapes declare spawn/wait signatures
  locally because the driver does not merge
  the stdlib; the name-keyed spawn
  judgement is pinned, not stdlib bodies.
  Corpus differential only, and this is
  not a whole-language claim.
  Trust-zone behavioural refinement pins
  the interface-emitted block the sema
  driver cannot reach: ten inputs covering
  XP3010 extern declaration in Logic,
  XP3011 unsafe block and raw pointer in
  Logic, XP3012 ambient authority in
  Logic, XP3013 top-level execution in
  Logic and UI, XP3014 `mut_ref` return
  from Logic and `mut_ref` parameter into
  UI — code, path, line, zone and message,
  exactly what ZoneIssue carries (no
  column, severity or help; severity is
  the caller's mode) — plus three clean
  inputs, checked against the real C++
  zone analysis by `tests/formal/
  check_zone_behaviour.py` through
  `tests/formal/zone_driver.cpp` in
  `make check-formal` (Miller, Yee &
  Shapiro, Capability Myths Demolished,
  2003; Jung et al., RustBelt, POPL 2018).
  Corpus differential only, one file at a
  time; multi-file crossing, stdlib-trusted
  paths, generated .xui lowering and the
  unsafe report remain unrefined, and this
  is not a whole-language claim.
  LLVM behavioural refinement exercises the
  backend the earlier corpus left out: seven
  programs (the backend five plus a Vec
  aggregate and a string concatenation) with
  stdout and exit code pinned in the model,
  checked on the LLVM backend by
  `tests/formal/check_llvm_behaviour.py` in
  `make check-formal` and cross-checked on
  the transpiler, XIL and Lysogen backends
  where present; with no LLVM build the check
  skips loudly, never silently (Leroy, CACM
  2009; Lattner & Adve, CGO 2004).  Corpus
  differential only; concurrency, FFI,
  capsule and Echo shapes remain on the
  golden and random differentials, and this
  is not a whole-language claim.
  Secondary-span and rendering refinement
  pins what diagnostic refinement left out:
  five programs (duplicate pulse, forge and
  enum carrying a labelled "previous
  definition here" secondary span, a
  did-you-mean help shape, a shadowing
  warning) with the full emission row and the
  exact formatted rendering — header,
  location, snippet, caret underline,
  secondary location, help line — checked
  against the real analyser and renderer by
  `tests/formal/check_secondary_behaviour.py`
  in `make check-formal` (Maranget, JFP 2007;
  Leroy, CACM 2009).  No corpus diagnostic
  carries a suggested replacement and the
  field has no emission site today; the pin
  records that absence.  Corpus differential
  only, and this is not a whole-language
  claim.
  Colour-rendering refinement pins the
  layer secondary refinement left plain:
  five programs (error with help, warning,
  secondary span, XP3020 loan across lines,
  XP3018 warning with help) with the exact
  ANSI-colour rendering byte for byte, plus
  the property that stripping ANSI
  sequences gives exactly the plain
  rendering, checked against the real
  renderer by `tests/formal/
  check_colour_behaviour.py` through a
  driver render-color mode in
  `make check-formal` (Maranget, JFP 2007;
  Leroy, CACM 2009; Clang User's Manual,
  -fcolor-diagnostics).  Corpus
  differential only, and this is not a
  whole-language claim.  (The secondary and
  colour pins later gained a secondary
  snippet block when multi-line span support
  landed; their emission rows did not
  change.)
  Multi-line span refinement closes the gap
  colour refinement recorded: Span now
  carries an optional end position
  (end_line/end_col, 0 = unset = the start,
  so point spans are unchanged), the
  duplicate-definition family
  (XP2010/XP2011) records the declaration's
  extent from its subtree, and the renderer
  shows a multi-line span's first and last
  line (carets to end of first line, a `...`
  continuation marker when whole lines are
  skipped, carets to the end column on the
  last line) plus a secondary snippet with
  `-` markers wherever the source is
  available.  Five programs (multi-line
  duplicate pulse, forge and enum, a
  single-line duplicate, an XP3020 loan with
  point spans) pin the emission end fields
  and the plain and colour renderings byte
  for byte, with the strip-ANSI-equals-plain
  property, checked by `tests/formal/
  check_multiline_behaviour.py` in
  `make check-formal` (rustc dev guide,
  diagnostics chapter; Clang CFE Internals
  Manual, diagnostics subsystem, and
  TextDiagnostic's per-line range segments;
  Maranget, JFP 2007; Leroy, CACM 2009).
  Corpus differential only: only the
  duplicate-definition family records an
  extent today, a declaration's end is its
  last inner token rather than its closing
  brace, and some node kinds record no
  column (end_col 0).  This is not a
  whole-language claim.
  The diagnostic renderer then takes one property
  from corpus to theorem: the renderer is modelled
  in Lean as `diagFormat` over a diagnostic record
  and a source-line bundle, mirroring
  `format_diagnostic` piece by piece (severity word
  and colour, optional code, bold message, location
  with `<unknown>` for an empty file, point and
  multi-line primary and secondary snippets with
  `^`/`-` markers, the `...` elision, the
  end-column-unset tail trim, the green help line),
  with colour entering only as ECMA-48 SGR sequences
  at exactly the places the C++ inserts them.
  `diagStripAnsi_format_colour` proves, for every
  record and source bundle whose plain text fields
  carry no ESC byte, that stripping ANSI SGR
  sequences from the colour rendering gives exactly
  the plain rendering -- all four severities
  (Note and Help included, which no emission site
  produces as a diagnostic severity today), any
  code, message, file, line, column, underline
  length, span shape, secondary shape, label, help
  text and source text, universally quantified, not
  a corpus.  The ESC-free hypothesis is real: a raw
  ESC sequence inside a message or source line
  would be eaten by any ANSI stripper, so the
  property is false without it.  The model is tied
  to the compiler by
  `tests/formal/check_renderer_behaviour.py` in
  `make check-formal`: 10,240 constructed
  diagnostics over the severity/code/message/span/
  source/file/secondary/help grid, rendered through
  the real C++ `format_diagnostic`
  (`tests/formal/diag_driver.cpp`) and compared
  byte for byte, plain and colour, against a mirror
  transcribing `diagFormat`, with the regex strip
  property on every grid point; two grid shapes are
  also pinned as Lean examples.  The grid is finite,
  so model-equals-C++ is a differential and the
  universal quantification is over the model;
  suggested replacements are not rendered and not
  modelled (ECMA-48 / ISO/IEC 6429, SGR; Clang
  User's Manual, -fcolor-diagnostics; Maranget,
  JFP 2007; Leroy, CACM 2009).  This is not a
  whole-language claim.
  Differential testing against the core machine remains the
  substitute we actually run for the real backends.

## Syntax

Types:

```
τ ::= int | bool | str | Vec<int> | rec | unit
```

`rec` is one forge shape, `{a: int, b: bool}` — enough to
state field read/write and copy semantics without a general
record calculus. `str` is an owned, copy-semantics string
(concatenation and length only).

Parameter modes (the ownership boundary):

```
mode ::= plain | own | ref | mut_ref
```

Expressions (statements are expressions of type `unit`; sequencing
is explicit):

```
e ::= n | true | false | "…" | x
    | e + e            (str, str → str)
    | x.len()          (str → int)
    | rec { a: e, b: e } | x.a | x.b | x.a = e | x.b = e
    | e ⊕ e            ⊕ ∈ + - * / %  (int → int)
    | e ⋈ e            ⋈ ∈ == != < <= > >=  (int,int → bool)
    | e && e | e || e  (short-circuit)
    | if e { e } else { e }
    | probe e { diverge p -> { e } … }   p ∈ ℤ | _
    | let x = e in e
    | e ; e
    | x = e
    | while e { e }
    | capsule { e }
    | vec [e, …] | x.push(e) | x.get(e) | x.len()
    | f(a, …)          a ::= mode x | e   (vec args are variables)
```

A program is a set of pulses `pulse f(x: mode τ, …) -> τ { e }`
plus a `main` whose body ends in an `int` result. Helper pulses
return `int`. A pulse may instead declare a borrow return,
`-> ref τ` / `-> mut_ref τ`, governed by the XP3005 origin rule
below. There is no recursion in the generated test
programs (the semantics does not forbid it, but termination of
the differential test needs the bound).

Surface mapping: `let x = e in e'` is `shadow x = e` followed by
the body; `vec […]` is `spawn Vec<int>` plus pushes; `capsule`,
`probe`/`diverge`, `own`/`ref`/`mut_ref`, `push`/`get`/`len` are
the surface forms unchanged. The translator in `core_spec.py`
(`to_xp`) is the exact mapping used by the differential test.

## Typing and ownership

Judgements are flow-sensitive. A context Γ maps each variable to
`(τ, mode, state, region)` where `state ∈ {live, moved}` and
`region` is the capsule nesting depth at which the binding was
created. Checking an expression threads Γ: `Γ ⊢ e : τ ⊣ Γ'`.

The rules that carry the safety argument:

- **Use.** `x` may be read only if `state(x) = live`.
  Reading a moved variable is **XP3001** (use after move).
- **Move.** Passing a `Vec<int>` variable to an `own` parameter
  moves it: the argument must be live, and afterwards
  `state(x) = moved`. Passing to a `plain` parameter copies
  (value semantics); `ref`/`mut_ref` borrow.
- **Borrow conflict.** Within one call, a variable may appear at
  most once among `mut_ref`/`own` arguments, and a `mut_ref`
  argument excludes any other argument naming the same variable
  (**XP3002**). This is the core's aliasing rule: during a call,
  a mutably borrowed cell has exactly one access path.
- **Write through borrow.** Assignment to, or `push` on, a `ref`
  parameter is **XP3003**. `mut_ref` and owned locals may be
  written.
- **Loop move.** A variable declared outside a `while` may not be
  moved inside the loop body (**XP3004**): the second iteration
  would read a moved value. The checker snapshots Γ at loop
  entry, checks the body, and requires every outer variable live
  at entry to still be live at body exit; the loop's outgoing Γ
  is the entry Γ.
- **Branch join.** `if`/`probe` arms are checked from the same
  incoming Γ; a variable is live after the join only if it is
  live at the end of *every* arm.
- **Return origin.** A `ref`/`mut_ref` return may only alias
  storage the caller lent the pulse: a `ref`/`mut_ref`
  parameter, possibly forwarded through a call that itself
  returns a borrow of one. Returning a borrow of a local, a
  `plain`/`own` parameter (a copy this frame owns), a capsule
  value, or a fresh aggregate is **XP3005** — the borrow would
  dangle when the frame or region dies. This is the core form
  of the compiler's container round-trip provenance rule.
- **Capsule escape.** An aggregate (`Vec<int>`, `str`, `rec`)
  created inside a `capsule`
  (region deeper than the current depth at the assignment point)
  may not be assigned to a binding created outside it, nor
  returned (**XP3009**). Scalars may leave a capsule by copy;
  the cell they land in keeps its own (outer) region.
- **Probe.** Arms are tried in order; the first matching arm
  wins; `_` matches anything, so arms after `_` are unreachable.
  All arms have the same type.

Arithmetic is 64-bit two's-complement wrapping, matching the
backends. Division and remainder truncate toward zero.

## Operational semantics

The machine is a small-step abstract machine (CEK-style):
a configuration is `(control, env, store, kont, regions)` where
`env` maps variables to store locations, `store` maps locations
to `(value, τ, region)`, `kont` is a stack of continuation
frames, and `regions` is the capsule stack. Values are integers,
booleans, strings, lists of integers (Vec contents), records
`{a, b}`, and unit. Aggregate values copy on bind/assign/pass
(value semantics); borrows alias the caller's cell. A moved
variable's location is removed from `env` — reading it afterwards
is not a machine state a checked program can reach.

Two outcomes are defined panics, and they are the only ones:

- division or remainder by zero;
- `get` with an out-of-bounds index.

Everything else a well-typed core program does is defined:
`&&`/`||` short-circuit, `probe` picks the first matching arm,
`while` re-evaluates its condition, `capsule` pushes a region
and frees every cell allocated in it on exit, a call binds
parameters (copy for `plain`, alias for `ref`/`mut_ref`, move —
removing the caller's binding — for `own`) and returns the
callee's value.

## Safety statement

**Invariant (preservation).** In every reachable configuration of
a well-typed program: every store cell's value has its declared
type, and every location reachable from the current environment
or any continuation frame points at a live (not region-freed)
cell.

**Progress.** A well-typed program that has not finished and has
not panicked can always take a step. The only stuck states are
the two defined panics.

Together: a well-typed core program never reads a moved value,
never touches a freed capsule cell, never writes through a shared
borrow, and never gets stuck for a type reason. That is the
core-language content of "memory safety" for the constructs
covered — no more, and the boundary above stands.

### Proof sketch

By induction on the typing derivation, with the machine invariant
as the induction hypothesis (Wright–Felleisen syntactic
soundness: progress + preservation).

- *Variables and moves.* The checker removes a moved variable
  from the live set (XP3001) and the machine removes its location
  from `env` at the same point; branch joins and the loop rule
  (XP3004) ensure no path re-enters a context where the variable
  is live in Γ but absent in `env`.
- *Borrows.* XP3002/XP3003 give each mutably borrowed cell a
  single writer during the call, so the store typing of that
  cell is preserved by the callee; `ref` cells are never written
  through the borrow.
- *Capsules.* Cells allocated in a region are freed exactly when
  the region pops. XP3009 ensures no outer binding can hold a
  value whose cell is region-allocated; scalar assignment copies
  into the outer cell, which keeps its outer region. Hence no
  reachable location is freed — the invariant's second clause.
- *Probe/if/while.* First-match arm selection and the join rule
  keep Γ and `env` in agreement on every path; the loop rule
  restores the entry context, so the invariant at the loop head
  is the invariant of every iteration.
- *Arithmetic/get.* Total except for the two defined panics,
  which are progress's explicit exception.

The executable check is the part we can run: `core_spec.py`
asserts the invariant after **every** step of every generated
program, and the differential leg checks that the real backends
compute the same result as the machine. Two fuzz legs guard the
checker itself: 186 negative-fuzz programs (ill-typed by
construction — type mismatches, move/borrow/capsule/XP3005
violations, randomized names and values) must all be rejected,
and 200 mutation-fuzz programs (generated programs with random
subexpressions replaced by wrong-typed forms) must either be
rejected or run without getting stuck. A disagreement is a bug
in the checker, the machine, the translator, or a backend — the
Phase 7 campaign already found one this way (a wildcard probe arm
that was not last generated invalid C++ on the transpiler while
the IR backends ran it; first-match semantics is now what every
backend implements).

## Ownership linkage: decision table vs the C++ analyser

The mechanized fragment and the C++ analyser are connected
mechanically, decision by decision, in the
translation-validation spirit (Pnueli, Siegel & Singerman,
TACAS 1998): the Lean model carries `ownLinkageTable`, one
row for every combination of the modelled ownership
decision axes for XP3001-XP3021 — qualifier flow
(want x source), same-place call borrows, stored-borrow
position x qualifier, borrow-return origin x return
qualifier, move/copy/borrow then use, loop-move
declaration site x reassignment, iteration target x
action, write qualifier x action, capsule value x
destination, loan liveness x mutation target x reborrow
chain, trust-zone capability x zone, task/Echo capture
kind x spawn kind, FFI contract shape, placeholder origin
x sink, and partial-move use — 139 rows, each with the
exact diagnostic codes that decision emits, in order.
`tests/formal/check_ownership_linkage.py` (run by
`make check-formal`) generates one program per row, runs
the real C++ analyser (the interface zone analysis for
XP3010-XP3014), and fails on any disagreement, on a row
present on only one side, or if its flipped-expectation
self-test is not caught.  The flow, pair, stored-borrow
and write rows are also proved in Lean to agree with the
model's own decision functions (`flowDiag`, `storedOk`),
and every code XP3001-XP3021 is proved to appear.

Honest scope: exhaustive over the stated finite axes,
realised by one generated program shape per combination —
not over all programs.  Other shapes reaching the same
decision (deeper place paths, generics, closures capturing
borrows, summaries, multi-file zone crossings) remain
covered only by the corpora and golden tests.  This is
mechanical table refinement, not a proof that the C++
analyser refines the model on every input (Leroy, CACM
2009, is the standard not met), and not a whole-language
or Rust-level claim; the limitations section stays.

## Ownership state machine: diagnostic ∀-theorem

`ownDiagStep` is the ownership state machine with its
diagnostic: the same transitions as `semaStep`, but a
rejection names its code — XP3001 use/move of a moved
binding, XP3002 borrow conflict, XP3003 write or upgrade
through a `ref`, XP3005 borrow return of non-parameter
storage, XP3006 borrowed storage into `own`, XP3007 stored
borrow, XP3008 move while borrowed, XP3020 write or
reinitialise while a loan is live. Code 0 marks the
rejections that are not ownership diagnostics in the real
analyser either (duplicate declaration, unknown binding,
ending a borrow that is not live); they are recorded as 0
rather than dressed as an XP3xxx code.

Proved for all inputs: `ownDiagStep_ok_iff` — the
diagnostic machine accepts exactly the steps `semaStep`
accepts, with the same resulting state;
`ownDiagStep_error_code` — every rejection code is in
{0, 3001, 3002, 3003, 3005, 3006, 3007, 3008, 3020};
`ownRun_no_rejected_step` — no step of an accepted
sequence is a diagnostic rejection, so there is no
use-after-move, double mutable borrow, or write through
`ref` at any position; and `ownRun_sound` — from an
invariant state, an accepted sequence preserves
aliasing-XOR-mutability (`NoMutAlias`), a mutable borrow
is unique among live borrows of its origin, a live
binding is readable, and a moved binding's read or second
move is rejected as XP3001.

Honest scope: one binding table with live/moved state and
live borrows. Place paths, branch joins, loop depth, loan
origins and region inference are the earlier cores, not
this one, and the C++ analyser is connected to this
machine only through the decision table above and the
corpora — not by a refinement proof over all programs.
Not a whole-language or Rust-level claim; the limitations
section stays.

## Analyser join ∀-theorem: branch/loop/probe moved-state merge

The straight-line ownership machine above did not model
the merge the C++ analyser runs where control flow
rejoins: `snapshot_moved` / `restore_moved` /
`join_moved` in `semantic_analyzer.cpp`, driven from
`typecheck.cpp` for `if`/`elif`/`else`, `while`, `for`
and `probe`.  Every alternative starts from the same
entry snapshot; afterwards the entry state is restored
and each reachable end state folds in — moved and
borrow-invalidated by disjunction, moved places by
union.  An alternative that always returns never
reaches the join point and is excluded; a missing
`else` (or a `probe` with no wildcard arm) contributes
the not-taken entry path; a loop joins the entry state
(zero iterations) with the body-end state.  The new
`AnalyserJoin` layer module mechanizes exactly that
merge over snapshots of the fields `MovedState`
carries (moved flag, moved places, invalidated flag;
spans and the first-move-site choice for the XP3001
message are not modelled).

Proved for all entry snapshots, end-state lists and
binding ids: the joined moved/invalidated flags and
moved places are set exactly when the entry or some
reachable end sets them (`ifJoin_moved_iff`,
`ifJoin_invalidated_iff`, `ifJoin_places_mem`,
`loopJoin_moved_iff`); the join is the least upper
bound of the entry and reachable ends in the
moved/invalidated/places order (`entry_le_joinMoved`,
`end_le_joinMoved`, `joinMoved_least`), so it
over-approximates every path and loses nothing the
order can express — the lattice merge of Kildall
(POPL 1973) and Cousot & Cousot (POPL 1977), over the
moved discipline of Oxide (arXiv:1903.00982);
alternative order and nested joins do not change the
merged state (`joinMoved_append_equiv`,
`joinMoved_nested_equiv`); a place is usable after
the join exactly when usable at entry and at every
reachable end (`placeUsable_joinMoved_iff`); and if
every alternative always returns, the join is the
entry state, so moves on non-fall-through paths do
not poison later code (`ifJoin_all_return_equiv`,
`loopJoin_returning_equiv`).  Integrated with the
diagnostic machine, `branch_join_read_iff` states
that reading a binding after a branch join is
accepted exactly when it was live at entry and no
fall-through alternative moved it, and
`branch_join_read_moved` names the rejection XP3001.

One precision limit is a theorem, not folklore: a
binding moved at entry stays moved after the join
even if every alternative reinitialises it
(`entry_moved_ifJoin_moved`,
`branch_join_read_entry_moved`), because restoring
the entry state before folding the ends in makes the
merge monotone in the entry facts.  Resurrection
needs a straight-line reinitialisation after the
join.  `tests/formal/check_join_linkage.py` (run by
`make check-formal`) pins twenty generated shapes —
move in one/both/no arm, reinitialised arms,
moved-before-branch, returning arms, `elif`, nested
arms, `while`/`for` body ends, partial-move places,
`probe` arms, a borrow invalidated in one arm —
against the real C++ analyser, exact codes in order,
with a flipped-expectation self-test.

Honest scope: `alwaysReturns` is a boolean input;
the C++ `stmt_always_returns` recursion over blocks,
`if`, `probe` and `panic` calls is not mechanized.
Borrow liveness and loan origins are the next
section; scopes and shadowing stay in their earlier
cores, and the linkage is a corpus differential over
the twenty shapes, not a refinement proof over all
programs.  Not a whole-language or Rust-level claim;
the limitations section stays, no `sorry`.

## Analyser loan ∀-theorem: borrow liveness and origin

The earlier loan core (`liveAfter`/`invalidated`) is
one straight-line event path.  The C++ XP3020 solver
in `loan_liveness.cpp` is backward liveness over the
statement tree — branches join by union, loops by
fixpoint, reassignment kills — over origin *sets*
closed under subset edges (reborrows and conditional
origins through calls), with a must-reassign kill at
a join where every path overwrites the loan.  The new
`AnalyserLoan` layer module mechanizes that shape for
one loan identity: a statement tree whose leaves use
the loan, mutate its origin, kill it (reassign the
binding), return, or are irrelevant; liveness as a
backward transfer `loanLiveBefore s after`; the check
`loanCheck` (a mutation reached while the loan is
live afterwards, masked where an earlier kill on
every path means later uses belong to the fresh
loan); origin sets as subset-edge closure
(`OriginSet`); and the origin join with and without
the must-kill (`joinOriginSeeds`).  Grounding, ideas
in XPhage's own form: Rust RFC 2094 (non-lexical
lifetimes — a loan is live only where it may still be
used), the Polonius loan/relation rules (an origin is
a set of loans, subset edges close transitively, a
live loan invalidated is an error), RustBelt (POPL
2018) and Oxide (arXiv:1903.00982).

Proved for every statement tree: liveness and the
check are monotone in the live-after fact
(`loanLiveBefore_mono`, `loanCheck_mono`); a branch joins
by union exactly (`loanLiveBefore_branch_iff`,
`loanCheck_branch_iff`), so a mutation in one arm
with the use only in the other arm does not
invalidate; the loop transfer is the least fixpoint
of `x = after ∨ loanLiveBefore body x`
(`loanLiveBefore_loop_fixpoint`,
`loanLiveBefore_loop_least`) — the back edge keeps a
loan used at the body top live at a mutation at the
body bottom (`loanCheck_loop_back_edge`); if the
loan is dead before a statement the check cannot
fire inside it (`loanCheck_of_loanLiveBefore_false`), so
mutation after the last use is legal for every tree
shape, and conversely a firing check means the loan
really is live before the statement
(`loanCheck_true_loanLiveBefore_true`); a statement that
kills on every path makes liveness independent of
what follows (`loanLiveBefore_indep_of_killsAll`), which
is the must-reassign join retiring the old loan,
while a one-arm kill does not.  On program points,
the loan is live exactly on the interval from issue
to last use (`loanLiveAt_iff_interval`), dead before
issue and after the last use.  Origin membership is
exactly subset closure, monotone in seeds and edges,
unioned at conditional joins
(`originSet_append_iff`, `originSet_flatMap_iff`),
kept at a join without a must-kill
(`originSet_join_old`) and retired by one
(`originSet_join_mustKill_iff`); a mutation conflicts
exactly when an origin place aliases it
(`originConflict`, sibling fields excluded), and
conflict is monotone in the origin set.  Loan
liveness composes with the join layer: a moved
origin still reads XP3001 after the branch join
(`loan_origin_moved_join_read`).
`tests/formal/check_loan_linkage.py` (run by
`make check-formal`) pins twenty-nine generated
shapes — mutation before/after the last use, branch
and `probe` arms, returning arms, loop back edge,
reborrow chain, conditional origin through a call,
`mut_ref` reassignment at branch joins with and
without the must-kill, guaranteed-run vs maybe-empty
`for`, sibling vs same field, snapshot write —
against the real C++ analyser, exact codes in order,
with a flipped-expectation self-test.

Honest scope: one loan identity over an abstract
statement tree.  Which statements use/mutate/kill a
given loan — place-suffix overlap beyond
`placeAlias`, callee summaries, lambda capture
regions, const-bound loop guarantees — is the C++
solver's front half and is not mechanized;
placeholder origins and XP3021 are the next
section, and name resolution, scopes and shadowing
the one after;
subset edges are body-wide, as in the solver, not
per-point as in MIR Polonius.  The linkage is a
corpus differential over the twenty-nine shapes, not
a refinement proof over all programs.  Not a
whole-language or Rust-level claim; the limitations
section stays, no `sorry`.

## Analyser placeholder ∀-theorem: XP3021 illegal subset

The loan layer left placeholder origins in the C++
solver's front half.  Reading `loan_liveness.cpp`,
the XP3021 decision itself is not entangled with
name resolution or summaries: once the front half
has built the subset-edge graph and recorded flow
sites, the check is a pure graph predicate plus two
emission rules, and that shape is what the new
`AnalyserPlaceholder` layer module mechanizes, over
the loan layer's `OriginReaches` closure.  (Lambda
capture regions are entangled with scope walking
and capture snapshots in the same file, so they
stay for a later chunk.)  A placeholder origin
stands for the unknown loans behind a
`ref`/`mut_ref` parameter, `self`, or a borrow
return; a local loan flowing into one — returned,
assigned or stored into a parameter place, pushed
through a placeholder receiver, assigned into
`self`, or handed to a callee whose summary stores
that parameter — is an illegal subset, because the
placeholder may outlive the local storage.
Grounding, ideas in XPhage's own form: the Polonius
loan/relation rules (placeholder origins, illegal
subsets), Rust RFC 2094, RustBelt (POPL 2018) and
Oxide (arXiv:1903.00982).

Origin classification is the solver's own
(`classifyOrigin`): local + borrowed + named place
is the illegal class (`classifyOrigin_localBorrowed_iff`);
a direct local place entered with `borrowed = false`
is not (`classifyOrigin_direct_local`) — returning
it is XP3005's report — while the same place
reached through a loan or a call is
(`classifyOrigin_through_loan`).  The predicate
`illegalFlow` is a local-borrowed origin reaching
the flowing value's origin through subset edges.
Proved for every graph: a local loan is illegal
directly (`illegalFlow_self`), through a reborrow
chain (`illegalFlow_step`), and illegality is
monotone in edges and classification
(`illegalFlow_mono_edges`, `illegalFlow_mono_class`);
no local-borrowed origin in the closure means no
XP3021 (`not_illegalFlow_of_no_localBorrowed`), so
placeholder-to-placeholder flow and plain copies
are legal (`not_illegalFlow_of_all_placeholder`,
`not_illegalFlow_of_all_other`).  A conditional
origin wired into a fresh origin is illegal exactly
when a branch source already was, or the fresh
origin already was (`illegalFlow_fresh_iff`, over
`originReaches_fresh_sources`); branch union is
exact (`illegalFromSeeds_append_iff`,
`illegalFromSeeds_flatMap_iff`), so one local branch
poisons the conditional and two parameter branches
stay legal.  Recording mirrors `record_flow`: a
value adding no subset edge — a plain copy, an
unknown call — records no site and is never judged
(`recordFlow_no_flow`).

Emission `emit3021` walks the recorded sites in
order and reports a site when its flow is illegal,
its line is not already reported by XP3005, and its
`(line, placeholder)` key was not already reported.
Proved for every site list: every emitted site was
recorded, is illegal and unsuppressed
(`mem_emit3021`, and `mem_emit3021_illegalFlow`
ties the boolean oracle back to the graph
predicate); the first illegal unsuppressed site of
each key is always reported
(`mem_emit3021Go_of_first`,
`mem_emit3021_of_illegalFlow`); emitted keys are
duplicate-free (`emit3021_keys_nodup`) — two
storing calls on one line still report twice in the
solver, because each mints a fresh placeholder;
a fully XP3005-suppressed or fully legal site list
emits nothing (`emit3021Go_eq_nil_of_all_suppressed`,
`emit3021Go_eq_nil_of_all_legal`); and emission
never invents sites (`emit3021Go_length_le`).
`tests/formal/check_placeholder_linkage.py` (run by
`make check-formal`) pins twenty-nine generated
shapes — a local loan, a parameter borrow and a
plain copy into each sink (assignment, parameter
field, storing callee, placeholder-receiver push,
`self`, borrow return), a reading callee, reborrow
chains, conditional origins with one local and with
two parameter branches, an escaping call between
loan and sink, XP3005 suppression on return shapes,
and dedup by line/placeholder/call — against the
real C++ analyser, exact codes in order, with a
flipped-expectation self-test.

Honest scope: the subset graph, each origin's
classification, which expressions record a flow
site, the XP3005 line set, and the boolean oracle
fed to emission are inputs from the C++ solver's
front half — callee summaries, place-suffix
construction and lambda capture regions are not
mechanized (name resolution, scopes and shadowing
are the next section); subset
edges are body-wide, as in the solver, not
per-point as in MIR Polonius.  The linkage is a
corpus differential over the twenty-nine shapes,
not a refinement proof over all programs.  Not a
whole-language or Rust-level claim; the limitations
section stays, no `sorry`.

## Analyser scope ∀-theorem: name resolution and shadowing

The loan and placeholder layers left the C++
solver's front half unmechanized.  Of its remaining
pieces — name resolution and scopes/shadowing,
callee summaries, place-suffix construction,
lambda capture regions — resolution is the
foundation the others stand on (a shadowed loan is
a distinct loan only because resolution says so),
and reading `symbol_table.hpp` it is a pure data
structure: a chain of name-to-symbol frames,
declare replacing in the innermost frame, lookup
walking outward, push/pop following blocks, and
`suggest_similar` scanning the visible symbols by
edit distance.  That is what the new
`AnalyserScope` layer module mechanizes, with the
diagnostic rules that read it.  Grounding, ideas
in XPhage's own form: Néron, Tolmach, Visser &
Wachsmuth, "A Theory of Name Resolution", ESOP
2015 (declarations in nested scopes, inner
declarations hiding outer ones — here specialised
to a frame stack with no import edges);
Levenshtein, *Doklady* 163(4), 1965, English
translation *Soviet Physics–Doklady* 10(8), 1966
(insertion/deletion/substitution distance); Wagner
& Fischer, "The String-to-String Correction
Problem", *JACM* 21(1), 1974 (the recurrence the
C++ table fills).

Proved for every chain, frame and name: resolution
is innermost-first — the first frame declaring a
name wins and every frame inside it does not
declare it (`chainLookup_split`, converse
`chainLookup_of_split`) — and a name is unresolved
exactly when no frame declares it
(`chainLookup_eq_none_iff`).  Declaring replaces
in the innermost frame (`chainLookup_declareSym_self`,
`chainLookup_redeclare`) and leaves every other
name's resolution untouched
(`chainLookup_declareSym_ne`); frame names stay
duplicate-free (`declareFrame_names_nodup`).
Pushing a frame changes no resolution
(`chainLookup_push`), popping a block restores
resolution exactly whatever was declared inside
(`chainLookup_after_block`), so sibling blocks
cannot see each other, and the root frame is never
popped (`popScope_singleton`, `popScope_ne_nil`).
The XP2020 warning is same-frame only and the root
frame never warns (`shadowWarn_iff`,
`shadowWarn_nested`, `shadowWarn_root`).
Identifier use is classified exactly: XP2001
unresolved, XP2062 a non-global variable from
another boundary, XP2066 an initializer naming its
own binding with no previous binding to see
(`resolveUse_notFound_iff`,
`resolveUse_crossBoundary_iff`,
`resolveUse_selfCapture_iff`); global storage and
same-boundary uses are never XP2062
(`resolveUse_global_ok`,
`resolveUse_sameBoundary_ok`).  Callee resolution
is the same lookup: XP2002 unresolved, XP2003 a
non-function entry — including a variable shadowing
a pulse name (`resolveCall_shadowed`).  The
statement walk runs in the analyser's order —
initializer resolved before the binding exists,
then the warning, then replacement; block
declarations do not survive the block
(`runStmts_block_decl_then_use`).

The edit distance is zero exactly on equal names
(`editDistance_eq_zero_iff`), symmetric
(`editDistance_symm`), bounded by the longer
length (`editDistance_le_max`) and below by the
length difference (`length_diff_le_editDistance`).
A suggestion is always a visible, same-kind,
non-target name within `max 2 (length / 3)` edits
at minimal distance among candidates
(`suggestSimilar_some`, `suggestSimilar_ne_target`),
no suggestion exactly when no candidate is within
threshold (`suggestSimilar_none_iff`), and
identifier-use suggestions try variable candidates
before function candidates (`suggestForUse_variable`,
`suggestForUse_function`).
`tests/formal/check_scope_linkage.py` (run by
`make check-formal`) pins thirty-six generated
shapes — same-frame, nested and parameter
shadowing, sibling blocks, block/while/for scope
exit, use before declaration, initializer
self-reference with and without a previous
binding, top-level shadowing, global versus
computed top-level bindings, declaration-collection
visibility, a variable shadowing a pulse at a call
site, and did-you-mean distance/threshold/kind/
visibility/tie/transposition — against the real
C++ analyser, exact codes in order and the
suggested replacement, with a flipped-expectation
self-test.

Honest scope: the root frame's contents are an
input — the declaration-collection pass registering
top-level names before bodies are checked is not
mechanized, and neither are duplicate top-level
definitions (XP2010/XP2011), module and realm
paths, method, field and type-name resolution, or
the boundary/global-storage classification itself.
A closure-typed variable is callable through its
type in the C++ analyser; entries here carry no
type, so callee resolution models function entries
only.  Within one frame the C++ suggestion walk is
`unordered_map` order, so equal-distance ties there
are not a language guarantee; here ties keep the
earlier list entry, the same strict-`<` rule.
Edit distance is over characters, the C++ table
over bytes; they agree on ASCII identifiers.
Place-suffix construction and lambda capture
regions remain unmechanized (callee summaries are
the next section).  The
linkage is a corpus differential over the
thirty-six shapes, not a refinement proof over all
programs.  Not a whole-language or Rust-level
claim; the limitations section stays, no `sorry`.

## Analyser summary ∀-theorem: callee summaries and their fixpoint

The scope layer left callee summaries, place-suffix
construction and lambda capture regions
unmechanized.  Of those, summaries are the next
foundation: the loan and placeholder layers consume
`return_param_sources` and the storing-callee facts
as inputs, and lambda capture regions are
themselves summaries (`lambda_region_summary`, the
closure-return and stores-via-closure fields) built
on the pulse summary vocabulary, so mechanizing
lambda capture first would mechanize a client
before its interface.  Reading `summaries.cpp`, the
monotone fragment of `PulseSummary` — the
parameter-indexed sets and the boolean flags — is a
pure equation system: each body contributes direct
facts, each call site propagates callee facts to
caller facts through the argument mapping, an
unknown callee contributes conservative facts
directly, and `compute_summaries` iterates from
bottom summaries to a fixpoint, widening to unknown
if its iteration cap is hit while summaries are
still changing.  That is what the new
`AnalyserSummary` layer module mechanizes.
Grounding, ideas in XPhage's own form: Sharir &
Pnueli, "Two Approaches to Interprocedural Data
Flow Analysis", in Muchnick & Jones (eds.),
*Program Flow Analysis: Theory and Applications*,
Prentice-Hall, 1981 (the functional approach: a
procedure summarised once as entry-to-exit facts,
applied at every call site); Cousot & Cousot,
"Abstract Interpretation: A Unified Lattice Model
for Static Analysis of Programs by Construction or
Approximation of Fixpoints", *POPL* 1977 (grow-only
iteration from bottom reaches the least fixpoint);
Reps, Horwitz & Sagiv, "Precise Interprocedural
Dataflow Analysis via Graph Reachability", *POPL*
1995 (finite distributive subset problems as
reachability; here each derived fact is witnessed
by a finite derivation through call sites); Tofte
& Talpin, "Region Inference in Polymorphic
Languages", *TOPLAS* 1998, for the region reading
of the store/return facts, as already cited in
`summaries.cpp`.

Proved for every program of direct facts and call
sites: the derived facts are the least closed set
containing the direct and unknown-call facts and
closed under propagation (`sumDerives_least`), with
the fixpoint equation as an exact characterization
(`sumDerives_iff`), so nothing is derived without a
finite derivation.  Iteration from the seed facts
ascends (`mem_sumIter_mono`), is sound at every
step (`derives_of_mem_sumIter`), finds every
derived fact at some finite iteration
(`mem_sumIter_of_derives`), and a stable iteration
is exactly the fixpoint
(`sumDerives_iff_mem_of_stable`) — the C++ loop's
convergence test in equation form.  Derivation is
monotone in the program (`sumDerives_mono`) and
independent of declaration order
(`sumDerives_perm`), which is why a caller may
precede its callee.  With no direct or unknown-call
facts nothing is derived however cyclic the call
graph (`not_derives_of_no_seed`): pure recursion
summarises to the bottom summary, not to unknown,
the bottom-start discipline `summaries.cpp`
comments on.  The propagation rules are read back
exactly: return sources through the argument
mapping, applied not copied, so a swapped call
swaps the source (`propagate_retParam_param`,
`derives_retParam_chain`), a supplied local is a
local return source (`propagate_retParam_local`,
the XP3005 fact), `self` sources through the
receiver (`propagate_retSelf_receiver`), global and
unknown sources crossing unchanged, store
propagation with its escaped companion
(`propagate_storesParam_param`,
`escapes_of_stores_propagate`), mutation only
through a `mut_ref` argument
(`propagate_mutatesParam_borrow`), allocation
propagating to the caller, and a known callee's
`calls_unknown` not propagating because the store
facts already crossed (`propagate_callsUnknown`).
An unknown call stores its parameter arguments and
may forward any borrow argument as its result
(`derives_stores_of_unknown`,
`derives_retLocal_of_unknown`), and widening only
adds the unknown markers (`mem_widenFacts_of_mem`).
`tests/formal/check_summary_linkage.py` (run by
`make check-formal`) pins forty generated shapes —
return sources through one, two and swapped hops,
conditional either-parameter sources, recursion
and mutual recursion with and without a base fact,
a global source, a signature-only callee, a caller
before its callee, method `self` sources, store
propagation through chains, a diamond, one branch,
recursion and mutual recursion, a read-only callee,
the stored parameter's index, stores into a
parameter container inside and outside a capsule,
an unknown closure callee in a capsule, a store
chain deeper than the iteration cap, mutation
through a call while a loan is live, placeholder
flow through a storing callee and a chain of them,
a moved parameter through a chain, and a double
borrow through a forwarding pulse — against the
real C++ analyser, exact codes in order, with a
flipped-expectation self-test.  The beyond-cap
shape found a real gap: the fixed iteration cap
truncated propagation along a caller-first chain
deeper than the cap, widening covered only the
summaries changed in the final iteration, and the
widened markers were not the store facts the
capsule check reads for a known callee, so a capsule
escape through the chain head was silently
accepted.  The cap now exceeds the declaration
count (the longest possible call chain), widening
covers every declaration and marks every parameter
stored and mutated, and the shape is pinned at
XP3009.

Honest scope: the direct facts of each body and
the call-site list are inputs — the body walk that
classifies expressions, type and qualifier
inference, method/realm/alias resolution of
callees, and which calls are unknown are the C++
front half's.  The non-monotone summary fields are
not modelled: the closure-return, parameter-field,
self-field and returned-receiver summaries and
`stores_params_into` / `stores_params_via_closure`
can replace rather than grow a value during
iteration and belong with the lambda capture layer;
`thread_share` and the aggregate region-source
fields (`return_region_*`) are likewise left out.
The C++ loop is Gauss-Seidel with an iteration cap
above the declaration count; the iteration here is
Jacobi-style and
uncapped, and the two agree on the least fixpoint
whenever the C++ loop converges, the cap modelled
only as widening.  Place-suffix construction
remains unmechanized (lambda capture regions are
the next section).  The
linkage is a corpus differential over the forty
shapes, not a refinement proof over all programs.
Not a whole-language or Rust-level claim; the
limitations section stays, no `sorry`.

## Analyser lambda ∀-theorem: capture regions

The summary layer left the non-monotone summary
fields — the closure-return, parameter-field,
self-field and returned-receiver summaries and
`stores_params_via_closure` — to this layer,
because they are built on the pulse summary
vocabulary.  Reading `lambda_summaries.cpp`, the
lambda half of the analyser is three pure
computations over a visible body, and that is what
the new `AnalyserLambda` layer module mechanizes.
Capture analysis is free-variable collection with
lexical scope: parameters, sequential declarations
and `for`/`probe`/`vortex` bindings bind, a member
access reads only its root, a nested closure
contributes its own captures as references here,
and a pulse/`absorb` boundary contributes nothing;
the collected names are then classified against
the symbol table — only a variable of known type
from the same boundary (or global storage) is
captured by value, a forge field default may
capture only globals, and the failures are
XP2062/XP2060, in that check order, with the source
qualifier stripped so the environment owns copies.
The region summary is an alias scan: each name may
hold a set of parameter indices, a declaration or
rebinding replaces the alias with the value flow
of its initializer (scalar reads flow nothing,
member reads flow their root, a summarised call
flows exactly its returned-parameter arguments),
and storing, calling, capturing or returning
records exactly the indices that flow into that
position — anything unprovable (an unknown callee,
an unresolvable supplied closure, a non-builtin
method) marks the parameter stored, never guessed
safe.  The capsule decision then reads the
summary.  Grounding, ideas in XPhage's own form:
Tofte & Talpin, "Implementation of the Typed
Call-by-Value λ-calculus using a Stack of Regions",
*POPL* 1994 (all runtime values, including
closures, live in regions; a closure is a
first-class region value, so what its body stores
and what region its result lives in are part of
its summary); Talpin & Jouvelot, "Polymorphic
Type, Region and Effect Inference", *JFP* 1992 (a
function's effect is polymorphic in the closures
supplied to it — the conditional
`stores_params_via_closure`); Minamide, Morrisett
& Harper, "Typed Closure Conversion", *POPL* 1996
(closure conversion separates code from data: the
environment holds exactly the free variables).

Proved for every fragment body: a name is
collected exactly when it is free in the inductive
reading (`mem_freeVars_iff`), a bound name is
never free (`not_freeIn_of_mem`), enlarging the
bound set only shrinks the free set
(`freeVars_subset_of_subset`), and a nested
closure's captures are references in the enclosing
body exactly when they are free in the inner body
and unbound outside (`mem_freeVars_lam`) — capture
is transitive and shadowing is exact.  Captures
are duplicate-free in snapshot order
(`nodup_lambdaCaptures`), a name is captured
exactly when it is free and resolves to a variable
of known type that is global or same-boundary
outside a field default
(`classifyCapture_eq_capture_iff`, with the
field-default and boundary checks running before
the type check), and no parameter is ever captured
(`not_mem_lambdaCaptures_param`).  In the region
scan, alias through declaration stores exactly
what the source held (`scanLam_decl_alias_store`),
rebinding to a fresh value kills the alias
(`scanLam_rebind_kills_alias`), a field store into
a tracked root stores nothing beyond the call
while one into captured or global storage stores
the flowing indices, a summarised callee stores
exactly its stored-parameter arguments and a
reading callee nothing, an unknown callee stores
every argument (`panic` nothing), a nested capture
stores what the captured name holds, a builtin
reading method stores nothing, a mutating builtin
stores its arguments and a non-builtin method
stores receiver and arguments, and the conditional
via-closure forward stores exactly when some
supplied closure is unresolvable or storing at the
forwarded position (`viaClosureBad_eq_false_iff`,
`scanLam_viaClosure_stores`).  Visibility is exact
(`visibleId_eq_some_iff`): literal, let-bound,
spawn-field and returned closures resolve, a
parameter-forwarded closure and a forge field
default do not; the closure-return summary is
known exactly when every return path yields the
same visible lambda (`returnLambdaId_eq_some_iff`),
and element-field summaries merge by intersection
(`mem_mergeElem_iff`).  The capsule decision is
exact per callee shape (`capsuleEscape_*_iff`):
escape exactly for an aggregate allocated at or
inside the capsule handed to a storing, unknown or
conditionally-storing closure; scalars, outer
values, reading closures and calls outside a
capsule never escape, and a capsule-created
closure stored outward escapes whatever it
captures (`closureEscape_iff`).
`tests/formal/check_lambda_linkage.py` (run by
`make check-formal`) pins fifty-two generated
shapes — capture of a local, an enclosing
parameter, a global in a field default and
transitively through a nested closure, shadowed,
`for` and probe names that are not captures, a
captured `shadow` mutated inside, a move inside a
closure not poisoning the outer local, a `ref`
parameter snapshot, self-capture and an untyped
parameter; a storing and a reading lambda let
bound, directly called, in a spawn-initialised
closure field, returned from a maker (mixed return
paths and the same let-bound lambda on every
path), forwarded through a closure parameter to a
storing, reading, let-bound and unresolvable
supplied closure, and through an element field
(including a mixed-element merge) and a returned
receiver, all against a capsule aggregate; a forge
field default closure; a nested capture, alias,
rebinding and the stored index; a scalar, an
outer-region value and a call outside the capsule;
storing, reading and signature-only pulses and a
mutating builtin inside the lambda; field stores
into the parameter and into global storage; a
capsule-created closure stored outward and used
locally; and a borrow returned through a lambda —
against the real C++ analyser, exact codes in
order, with a flipped-expectation self-test.  One
shape pins a conservative gap as it stands: a forge
field default closure is not tracked as a visible
lambda, so calling one on a capsule aggregate
reports XP3009 even when it only reads, where the
same literal initialised in a spawn summarises and
is accepted.

Honest scope: the fragment bodies, the symbol
resolution behind capture classification, which
callees are known, builtin or scalar-reading, and
which closure a binding, field or call visibly
holds are inputs from the C++ front half, as direct
facts and call sites were the summary layer's
inputs.  Closure parameter and return type
inference beyond the capture verdicts,
`stores_params_into` region targets and
place-suffix construction remain unmechanized
(the `thread_share` class and Send/Sync capture
checks are the next section).  The linkage is a corpus differential
over the fifty-two shapes, not a refinement proof
over all programs.  Not a whole-language or
Rust-level claim; the limitations section stays,
no `sorry`.

## Analyser Send/Sync ∀-theorem: capture judgement

The lambda layer left the Send/Sync capture checks
(XP3016/XP3019) and the `thread_share` class to
this layer, because they read the capture
vocabulary that layer built.  Reading
`check_echo_ffi_safety` in `capsule.cpp`, the
judgement is a pure decision over resolved inputs,
and that is what the new `AnalyserSendSync` layer
module mechanizes.  A two-bit summary is derived
per type: qualifiers, closure, raw-pointer and
`flux` leaves are decided directly, and every
aggregate shape — forge fields with generic
arguments substituted, tuple elements, collection
and unknown-generic arguments — combines its parts
by conjunction; an unknown, `auto`, opaque or
generic-parameter type is a trusted leaf, and a
recursive type revisiting itself is trusted
coinductively.  Each identifier a child body uses
is classified by resolution: a local is the child's
own, an enclosing binding is a capture, a mutable
global is XP3015, a typed global that is not Sync
is XP3019, and anything else is not judged.  The
capture judgement decides in a fixed order — a
literal closure by its own captures in shared mode,
a `ref`/`mut_ref` alias, a raw pointer or a
non-Send type XP3016, a Send-but-not-Sync type
XP3019, and a capture mutated by a concurrently
invoked work closure XP3019 — and the Echo result
type and a generic spawn parameter's concrete
argument are judged by the same summary.  Beside
it, `thread_share` is a three-point class joined
by maximum over escape, capture and mutation
actions.  Grounding, ideas in XPhage's own form:
the Rust Reference, "Concurrency" (Send and Sync
are auto traits; a type composed entirely of
Send/Sync types is Send/Sync, and `T: Sync` exactly
when `&T: Send`); the Rustonomicon, "Send and
Sync" (raw pointers are neither; unsynchronized
shared mutable state is what the traits exclude);
Clebsch, Drossopoulou, Blessing & McNeil, "Deny
Capabilities for Safe, Fast Actors", *AGERE* 2015
(only sendable references cross an actor boundary,
because the capability denies the aliases that
would race — here a snapshot capture is the
sendable path and an alias into parent storage is
denied outright); Smith, "Notes on structured
concurrency", 2018 (the spawned child's lifetime
is the scope question behind the shared flag).

Proved for every fragment input: an aggregate is
Send (Sync) exactly when every part is
(`summarizeParts_fst_iff`, `summarizeParts_snd_iff`),
agreeing with the Ownership layer's pair summary,
a raw-pointer or `flux` part poisons both bits,
and a closure part costs exactly Sync.  A capture
is XP3016 exactly when it is a top-level alias,
contains a raw pointer, or is not Send
(`judgeCaptureSS_notSend_iff` — a `ref` to a Sync
referent is still XP3016, decided before XP3019),
XP3019 exactly when it is Send, not an alias, and
either not Sync or mutated under sharing
(`judgeCaptureSS_notSync_iff`), and accepted
exactly otherwise (`judgeCaptureSS_ok_iff`); a
snapshot one child mutates crosses, the same
capture mutated by a shared closure does not
(`judgeCaptureSS_snapshot_vs_shared`), and sharing
only ever hurts.  The crossing judgement for
results and generic arguments differs exactly by
the alias ban (`judgeCrossingSS_ref_scalar`,
`judgeCrossingSS_notSync_capture`).  A name is
mutated exactly when a mutating action precedes
any declaration shadowing it
(`mutatesNameSS_declare_shadows`,
`mutatesNameSS_append`, `mutatesNameSS_declared_mono`).
The shared-closure walk emits each name at most
once and is silent exactly when every capture is
accepted and no mutable global is touched
(`judgeSharedSS_nodup`,
`judgeSharedSS_eq_nil_of_all_ok`), while the child
walk preserves duplicate uses
(`walkCodesSS_dup_raw`) and diagnostic
de-duplication reconciles the two
(`dedupDiagsFromSS_spec` family: membership exact,
duplicate once, another column a second fault,
idempotent).  The spawn table's shared sites are
exactly `task_map_int` and
`http_server_serve_concurrent`
(`spawnSiteSS_shared_iff`).  `thread_share` is the
maximum of its actions: class 2 exactly when some
action touches global storage
(`foldShare_global_iff`), class 0 exactly when
none shares (`foldShare_none_iff`), class 1
exactly snapshot-shared with nothing global, a
callee's class propagating exactly when a tracked
source escapes into it
(`actionShare_escape_iff`), and the auto-capsule
gate `thread_share < 2` holding exactly when no
action is global (`foldShare_gate_iff`).
`tests/formal/check_sendsync_linkage.py` (run by
`make check-formal`) pins fifty-two generated
shapes — scalar, `Vec` read and mutated, and `own`
captures accepted; `ref` and `mut_ref` parameter
captures (the latter twice, duplicates preserved),
raw pointers direct, nested and through forge
fields, closure-typed fields, container elements,
tuple elements, generic substitution both ways,
`Option` and `Map` arguments, recursive forges
with and without a raw field; a mutable global
touched twice, a const global, a closure-typed
global; a shared closure mutating by method,
assignment, `mut_ref` argument and scalar, read
only, shadowed inside, and judged at two spawn
sites once; `task_map_int` and concurrent-HTTP
shared captures, `echo_scope_spawn`; Echo result
types closure, raw and `Vec`; generic spawn
arguments raw, closure, `Vec` and through
`Vec<T>`; nested spawn, local shadowing, a
let-bound and a reassigned work closure, flux
reached through a method and a pulse, and a
raw-field `self` — against the real C++ analyser,
exact codes in order, with a flipped-expectation
self-test.  Two shapes pin gaps as they stand: an
enum variant payload does not reach the summary
(a raw-pointer or closure payload is accepted into
a child, where the same forge field is judged),
and a closure forwarded through a parameter is a
trusted boundary.

Honest scope: type-string parsing, generic
substitution into fields, the coinductive visiting
set and memo, binding and global resolution, type
inference for bindings, which closure a binding
visibly holds, and which pulses and methods a
child follows into are inputs from the C++ front
half, as symbol resolution was the lambda layer's
input.  `thread_share` raises no diagnostic and
is not printed, so it is pinned by its theorems,
not by the differential.  Closure type inference,
`stores_params_into` region targets, place-suffix
construction, declaration collection, module/realm
paths and method/field/type resolution remain
unmechanized.  The linkage is a corpus differential
over the fifty-two shapes, not a refinement proof
over all programs.  Not a whole-language or
Rust-level claim; the limitations section stays,
no `sorry`.

## Finally ∀-theorem: vortex/catch/finally completions and XP2079

The `finally` keyword landed after the parser
statement-form layer, which models the try/catch
parse shape only.  The new `Finally` layer module
mechanizes what the compiler does with the clause.
A block completes in one of eight ways in the model:
fallthrough, `return`, `break`, `continue`, `?`
propagation, `yield`, the thrown completion a
`catch` block handles, and `panic`.  The finally
block runs on every completion except `panic`,
which exits the process and does not unwind; a
catch block (transpiler-only today) runs only on
the thrown completion and before the finally block,
and its own completion then goes through the
finally block.  When the finally block completes
normally the pending exit is preserved exactly,
including the return and propagated-error values
computed before it ran, so mutating the returned
variable inside it cannot change the result
(`vortexFinally_preserves`, `vortexFinally_ret_value`).
An abrupt finally block replaces the pending exit in
the raw semantics — the Java Language Specification
§14.20.2 / ECMA-262 §14.15 rule — and XP2079 is the
scan that makes that case unreachable for every
transfer except panic inside the finally block
itself, removing the masking hazard SEI CERT
ERR04-J warns about by construction instead of by
style rule.

Names in the finally block resolve in the enclosing
scope: the model projects the store onto the
enclosing names at vortex entry, so a try-local
shadow is invisible, an enclosing mutation made in
the try block is visible, a finally mutation of an
enclosing binding persists after the statement, and
try/finally-local bindings never leak
(`lookupFin_projectFin_of_not_mem`,
`vortexFinally_mutation_persists`,
`vortexFinally_store_names`).  Nested finally blocks
run innermost first (`vortexFinally_nested_order`).
The exit-crossing stack is mechanized beside the
semantics: `return`/`?`/`yield` cross every entered
finally block, `break`/`continue` only those entered
inside the target loop, each crossed block exactly
once, a deeper loop target crossing no more than a
shallower one, and panic crossing none
(`mem_crossedFin`, `crossedFin_brk_subset_ret`,
`crossedFinPanicSafe_panic`).  The capsule
interleaving of the XIL/Lysogen lowering is the
event walk: capsules entered inside a vortex exit
before its finally copy, capsules outside after,
the finally events are exactly the crossed blocks
in order, and the capsule exits number exactly the
depths crossed under the entered-stack nesting
invariant (`exitEventsFin_finally_ids`,
`exitEventsFin_capsule_count`).

The XP2079 scan is a first-match tree walk mirroring
`finally_escaping_transfer`: `return`, `?` and
`yield` always escape a finally block, `break` and
`continue` escape only outside a loop nested in the
finally block itself, a nested pulse/lambda/absorb
is a boundary, and a nested finally block is left
to its own check so one bad transfer is reported
once — while a transfer in a nested vortex try or
catch block inside the finally block still escapes
it (`escapingFin_loop_brk`,
`escapingFin_vortex_finally_shielded`,
`escapingFin_vortex_try_ret`, `finallyCodesFin`).
Silence is exact: the scan reports nothing on a
block exactly when no unshielded transfer occurs in
it, and deeper loop nesting never creates an escape
(`finallyCodeFin_silent_iff`,
`escapingFin_none_mono_depth`).

Honest scope: a block is an abstract store-and-trace
computation, not the surface statement semantics;
the thrown completion is the abstract catch-entry
shape (catch is lowered to a C++ `std::exception`
handler on the transpiler, XIL/Lysogen do not lower
it and LLVM rejects it), `yield` is a completion
kind only (generators are roadmap), and panic is
process exit with no unwinding.  The token-level
parse of the `finally` clause is not modelled, and
neither are the backends' guard/copy lowerings
beyond the crossing order and interleaving above.
The layer is tied to the compiler by
`tests/formal/check_finally_linkage.py` (run by
`make check-formal`): 28 generated shapes against
the real C++ analyser's diagnostic codes and 11
generated programs built and run with the real
compiler against their exact stdout, with flipped-
expectation self-tests — a corpus differential in
the translation-validation spirit (Pnueli, Siegel
& Singerman, TACAS 1998), not a refinement proof
over all programs.  Sources: Java Language
Specification, §14.20.2, "Execution of
`try-finally` and `try-catch-finally`"; ECMA-262,
§14.15, "The `try` Statement", and §6.2.4, the
Completion Record; SEI CERT ERR04-J, "Do not
complete abruptly from a finally block".  The model
and proofs are this project's own, no code copied.
Not a whole-language or Rust-level claim; the
limitations section stays, no `sorry`.

## Analyser FFI contract ∀-theorem: XP3017/XP3018

The `AnalyserFfi` layer mechanizes the FFI contract
decision surface beside the Send/Sync checks in
`check_echo_ffi_safety`.  An extern with no contract
warns XP3018 exactly when a raw pointer or C
callback crosses — in a parameter or the return —
and the declaration is not in the trusted stdlib
layer (`declCodesFfi_eq_3018_iff`); a `str`
parameter alone is not risky (`riskyFfi_iff`,
`riskyFfi_scalar`).  With a contract, each clause is
judged on its own and every malformed clause is one
XP3017 in clause order (`declCodesFfi_some_length`,
`declCodesFfi_some_append`), duplicates judged twice
(`declCodesFfi_some_dup`), while the contract's
presence — even an empty contract — silences XP3018
(`declCodesFfi_some_no_3018`,
`declCodesFfi_some_empty`).  Clause well-formedness
is characterized exactly per family:
`nonnull`/`nullable` name one pointer-or-`str`
parameter and are judged identically
(`clauseOkFfi_nonnull_nullable`), `length` names a
pointer-or-`str` buffer and an integer count
(`clauseOkFfi_length_iff`), `owner`/`free`/`thread`/
`encoding` take one value from their fixed sets, a
scoped or stored `callback` additionally needs a
callback parameter to exist while `callback(none)`
needs none (`clauseOkFfi_callback_iff`), and an
unknown clause name or wrong argument count is
malformed (`clauseOkFfi_unknown`,
`clauseOkFfi_arity_one`, `clauseOkFfi_length_arity`).
Parameter resolution is first-match
(`paramKindFfi_append_of_some`), and an unknown
parameter resolves to nothing
(`paramKindFfi_none_iff`).  At a call site only
literal arguments are proved against: `nonnull(p)`
rejects a literal `null` or `0` in `p`'s position
and `length(b, n)` a negative integer literal in
`n`'s (`callClauseBadFfi_nonnull_iff`,
`callClauseBadFfi_length_iff`), `nullable` admits
the null (`callClauseBadFfi_nullable`), no other
clause family is call-site checked
(`callClauseBadFfi_other`), and computed or variable
arguments prove nothing
(`callClauseBadFfi_all_other`).  From a child task,
each `thread(main)` or `thread(unsafe)` clause is
one XP3017 (`childCodesFfi_two_thread`), a
well-formed thread clause that does not bar the
child is exactly `thread(safe)`
(`childClauseBadFfi_of_ok`), and a risky
contract-less extern warns XP3018 for its
undeclared thread-safety in exactly the
circumstances it warned at its declaration
(`decl_child_3018_coincide`).  The XP3018s are
waived for stdlib declarations; contract
malformedness is not
(`declCodesFfi_some_stdlib_same`).

Honest scope: a parameter's kind — whether a type
string contains `*mut`/`*const`, strips to `str`,
is an integer spelling, contains a function type,
or is the C callback shape — and the split of the
serialized contract text into clauses are inputs
from the C++ front half, as type-string parsing was
an input to the Send/Sync layer.  Which
declarations are externs, which file is stdlib,
which call sites name which extern and which calls
run in a child are inputs; foreign code behind a
contract is a trusted boundary.  The layer is tied
to the compiler by
`tests/formal/check_ffi_linkage.py` (run by
`make check-formal`): forty generated shapes
against the real C++ analyser's diagnostic codes,
with a flipped-expectation self-test — a corpus
differential, not a refinement proof over all
programs.  Closure type inference, place-suffix
construction, declaration collection, module/realm
paths and method/field/type resolution remain
unmechanized.  Sources: Patterson & Ahmed, Proc.
ACM Program. Lang. 3 (ICFP), 2019; Matthews &
Findler, ACM Trans. Program. Lang. Syst. 31(3),
2009.  Not a whole-language or Rust-level claim;
the limitations section stays, no `sorry`.

## Parser progress ∀-theorem

`parser_progress` states the no-stuck-parser property for
the whole modelled front-end fragment in one place: on
every token list, every successful expression
(`parseExprF`), statement (`parseStmtF`), block
(`parseBlockF`), and declaration (`parseDeclF`) parse
strictly advances — the remainder is strictly shorter than
the input — and leaves a suffix of its input; every
successful statement-list (`parseStmtsF`) and
declaration-list (`parseDeclsF`) parse never goes
backwards and leaves a suffix remainder. The continuation
half of the Pratt parser (`parseContinueF`) likewise never
goes backwards. Failure is exactly `none`, a definite
error: there is no successful-but-stuck parse, so no list
loop in the fragment can spin without consuming input.
The proofs are fuel inductions on both Pratt halves and
on the statement/block and parameter/declaration
recursions, with the suffix relation (`TokSuffix`) tracked
through every branch, including optional semicolons and
the `else` branch.

Honest scope: the modelled fragment only. Postfix
call/index/member/`?` are modelled separately below;
generics and the rest of the real
declaration grammar are not in it, and progress says
nothing about the C++ parser beyond the corpus differential
and table refinement already pinned, nor about diagnostic
span/extent quality, which remains corpus-pinned. Not a
whole-language claim; the limitations section stays.

## Parser postfix chains ∀-theorem

The `ParserPostfix` model mechanizes the postfix layer
the Pratt fragment excludes -- call, index, member
(named field and tuple position `point.0`), and `?`
propagate, at precedence 15 -- as a chain parser over
an already-parsed fragment primary, mirroring
`parse_call`/`parse_index`/`parse_member` in
`parser.cpp` including optional comma separation of
call arguments (juxtaposed arguments and a trailing
comma parse, as on the surface). Proved for every
token list and fuel: a successful argument list
strictly advances and leaves a suffix
(`parseArgsF_progress`); a successful chain parse
returns a postfix extension of its input
(`PostfixChain`), leaves a suffix remainder, never
goes backwards, and leaves the input untouched only
when it returns the input expression
(`parsePostfixF_spec`); with fuel exceeding the token
count the remainder cannot start with an
always-succeeding postfix token (`?`, `.name`, `.0`),
so the chain is maximal for those
(`parsePostfixF_maximal_simple`); and a fragment
primary followed by its chain strictly advances
(`parsePrimaryPostfixF_progress`). Honest scope:
arguments and index expressions are fragment
expressions, so a postfix chain nested inside an
argument is not modelled, and generics stay outside;
progress/shape say nothing about the C++ parser
beyond the corpus differential. Sources: Pratt,
*POPL* 1973. Not a whole-language claim, limitations
stays, no `sorry`.

## Parser postfix/binary interaction ∀-theorem

The `ParserPostfixBinary` model mechanizes the
unified precedence-climbing loop the surface actually
runs -- `parse_expr`/`parse_infix`/`token_prec` in
parser.cpp, where call/index/member/`?` are dispatched
at precedence 15, binary operators recurse for their
right side at their table precedence (assignment, the
only right-associative family, at one below), and
prefix unary `-`/`!`/`~` recurses at precedence 14 --
closing the binary-operator-after-chain gap the chain
model above left open. Proved for every token list,
fuel and minimum precedence: a successful expression
parse strictly advances and the loop never goes
backwards, both leaving suffix remainders
(`parseBExprF_progress`, `parseBContinueF_progress`);
every produced tree is well-formed, binary nodes
carrying a real infix operator and never a postfix
one (`parseBExprF_wf`, `parseBContinueF_wf`); and
with fuel exceeding the token count the remainder
head is not consumable at the current minimum
precedence, except for a dot with no field name or
tuple position (`parseBExprF_maximal`,
`parseBContinueF_maximal`), so at minimum precedence
at most 14 a successful parse never stops in front of
`?`, `.name` or `.0`
(`parseBExprF_not_startsSimplePostfix`). Shape
theorems pin the interaction for all names: `a.b + c`,
`a + b.c`, `-a.b`, `a.b * c + d`, `a = b.c`, and
stopping before a postfix layer at minimum precedence
15. Honest scope: call arguments and index
expressions are still fragment expressions, so a
postfix chain nested inside an argument is not
modelled; address-of/dereference prefix operators
(modelled in the next section), lambdas and generics
(modelled after that) and the declaration grammar
stay outside; a dot with no
field stops this model, where the surface
`parse_member` consumes the dot with an empty value.
Sources: Pratt, *POPL* 1973. Not a whole-language
claim; the limitations section stays.

## Parser prefix address-of/dereference ∀-theorem

The `ParserPrefixRef` model mechanizes the same
precedence-climbing loop with the full surface prefix
set: `parse_prefix` in parser.cpp also takes `&`
(address-of, for FFI out-parameters) and `*`
(dereference of a raw pointer), each recursing at
`Prec::Unary` (14) like `-`/`!`/`~`, so a postfix
layer at 15 is gathered inside the operand (`&a.b` is
`&(a.b)`, `*p.field?` is `*((p.field)?)`) while a
binary operator after the operand combines outside it
(`&a + b` is `(&a) + b`, `*p = q` assigns through
the dereference); the same glyphs stay binary after a
completed left side (`a & *b` is `a & (*b)`). Proved
for every token list, fuel and minimum precedence: a
successful expression parse strictly advances and the
loop never goes backwards, both leaving suffix
remainders (`parseRExprF_progress`,
`parseRContinueF_progress`); every produced tree is
well-formed, binary nodes carrying a real infix
operator and never a postfix one, unary nodes
carrying one of `-`/`!`/`~`/`&`/`*`
(`parseRExprF_wf`, `parseRContinueF_wf`); and with
fuel exceeding the token count the remainder head is
not consumable at the current minimum precedence,
except for a dot with no field name or tuple position
(`parseRExprF_maximal`, `parseRContinueF_maximal`),
so at minimum precedence at most 14 a successful
parse never stops in front of `?`, `.name` or `.0`
(`parseRExprF_not_startsSimplePostfix`). Shape
theorems pin the interaction for all names: `&a.b`,
`*p.field?`, `&a + b`, `a + &b.c`, `-&a.b`, `&*p`,
`a & *b`, and `*p = q`. Honest scope: call arguments
and index expressions are still fragment expressions,
so a postfix chain (or a prefix `&`/`*`) nested
inside an argument is not modelled; lambdas and
generics (modelled in the next section) and the
declaration grammar stay outside; a
dot with no field stops this model, where the surface
`parse_member` consumes the dot with an empty value.
Sources: Pratt, *POPL* 1973; ISO/IEC 9899:2011 (C11)
§6.5.2–6.5.3 (postfix binds tighter than unary
`&`/`*`). Not a whole-language claim; the limitations
section stays.

## Parser lambda/generics ∀-theorem

The `ParserLambdaGenerics` model mechanizes the two
remaining expression forms of the surface Pratt loop.
A lambda is a prefix form: `parse_prefix` sends a head
`|` or `||` to `parse_lambda`, which reads a
pipe-delimited parameter list (`|x: int, y|`, `||` or
`| |` for none, parameter types optional), an optional
`-> Type` return annotation, and a body parsed at
`Prec::Assign` (precedence 1), so the body is greedy —
in `f = |x| x + 1` the `+ 1` is inside the body — while
the same glyphs stay binary after a completed left
side (`a | b` bit-or, `a || b` or). Explicit type
arguments are a primary form: after an identifier or
`Realm::path`, `parse_primary` runs a pure token
lookahead over the `< ... >` span (only type-name
tokens, angle depth tracked with `>>` counting two,
the matching `>` followed directly by `(`) and only
then reads `name<Type, ...>` as a generic name the
postfix loop calls (`zero<int>()`,
`Realm::make<str, int>(x)`); without lookahead success
the `<` stays the comparison operator, so `a < b` and
`a < b > c` are comparisons while `a < b > (c)` is the
one documented ambiguity read as a call. Nested
closers split the lexed `>>` (`f<Vec<Vec<int>>>()`),
the inner close leaving a `>` for the outer, so a
remainder of this layer is a suffix or a split-`>>`
suffix (`TokRemainder`). Type names mirror
`parse_type_name`: named/`::`-qualified types with
generic arguments, builtin keywords, `pulse(T) -> U`
function types, tuple types and `own`/`ref`/`mut_ref`
modes (the mode keywords are outside the lookahead's
token set, so `f<own T>()` is not a generic call on
the surface either, while `|x: own Vec<int>|` is).
Call arguments and index expressions are full
expressions of this layer, so a lambda, generic call
or postfix chain nested inside an argument is
modelled (`apply(|x| x + 1, 3)`, `f(g(x).y)`),
closing the fragment-argument gap of the earlier
parser layers. Proved for every token list, fuel and
minimum precedence: a successful parse strictly
advances and the loop never goes backwards
(`parseLExprF_progress`, `parseLContinueF_progress`);
every produced tree is well-formed — binary nodes
carry a real infix operator, never a postfix one,
unary nodes one of the five prefix operators, a
generic name a non-empty path and at least one type
argument, a path at least two segments, lambda bodies
and call arguments well-formed recursively
(`parseLExprF_wf`, `parseLContinueF_wf`); maximality
as in the earlier layers (`parseLExprF_maximal`,
`parseLExprF_not_startsSimplePostfix`); and the
lookahead itself is specified for every depth and
token list — success consumes only type-name tokens
and stops at the call's `(` (`genScan_spec`). Shape
theorems pin typed/untyped/empty parameter lists, a
return annotation, greedy bodies, generic calls
(plain, multi-argument, nested `>>`, qualified,
function- and tuple-type arguments), the comparison
fallback and the `a < b > (c)` ambiguity, a lambda as
a call argument, and `|`/`||` as binary operators.
Honest scope: lambda block bodies, parameter default
values and a `self` parameter are outside (a block
body is a definite `none` here); `spawn Box<int> { }`,
generic declarations and the rest of the declaration
grammar stay outside; raw-pointer type names are not
modelled; a malformed type-argument list that passes
the lookahead is a definite error here, where the
surface error-recovers; a dot with no field stops
this model, where the surface `parse_member` consumes
the dot with an empty value. Sources: Pratt, *POPL*
1973; The Rust Reference, "Closure expressions" (the
pipe-delimited parameter syntax); Vandevoorde, "Right
Angle Brackets", WG21 N1699, 2004 (the `>>` split).
Not a whole-language claim; the limitations section
stays.

## Parser declaration/block ∀-theorem

The `ParserDeclBlock` model mechanizes the declaration
grammar and lambda block bodies that the lambda/generics
layer left outside. The generic type-parameter list
shared by `pulse`/`forge`/`enum`/`impl` is modelled as
the surface parses it: in declaration position `<` can
only open the list, so no lookahead is needed, bounds
are `+`-joined identifiers (`T: Ord + Clone`), and the
close splits a lexed `>>`, leaving one `>` in the
remainder (`expect_generic_close`). Field declarations
carry the bare `self` receiver, an optional type
annotation and an optional default expression.
Declarations modelled: `pulse` (async, anonymous,
generic, optional parameter list, `-> Type` return
annotation, optional block body), `forge`, `enum` with
payload and unit variants, block `realm` with a
qualified path, `nexus`, `impl` in both the inherent
(`impl<T> Box<T>`) and nexus (`impl Ord for int`) forms
with plain and `pulse`-form methods, and the
single-signature `extern "C" pulse ...;` form.
Statements modelled: `atom`/`shadow`/`const`/`global`/
`flux`, `if`/`elif`/`else`, `while`, `for .. in`,
`return` with the surface's optional value (a statement
keyword ends a bare return, so `return beam "never"` is
a bare return followed by the beam statement),
`break`/`continue`, `beam`, `use`, expression
statements, and declarations as statements; blocks are
statement sequences with optional semicolons. The full
lambda form takes a block body or a greedy expression
body at `Prec::Assign`, closing the lambda block-body
gap. Expressions and type names are the
lambda/generics layer's, so generic calls, lambdas and
postfix chains nest inside defaults, initializers and
conditions. The parsers are written with a small
combinator layer (`bindP`/`mapP`/`altP`/`optHeadP`/
`ifHeadP`, head-token dispatch with no backtracking
once a branch commits) and each carries a specification
(`Spec`/`SpecW`): proved for every token list and fuel,
a successful declaration, statement, block or
full-lambda parse strictly advances, leaves a suffix or
split-`>>` remainder, and produces a well-formed tree —
every embedded expression well-formed, recursively
through blocks, methods and declarations
(`parseDeclF_spec`, `parseStmtF_spec`,
`parseBlockF_spec`, `parseLambdaFullF_spec`). Shape
theorems pin a generic pulse, `+`-joined bounds, a
generic forge with nested `Vec<Vec<T>>` field type, a
generic enum, generic inherent and nexus impls, a
nexus abstract method, a qualified realm, async with a
default parameter, the extern form, block- and
expression-body lambdas, `if`/`elif`/`else` with
`while`/`for`, the bare-return rule, the split generic
close, and a `use` path. Honest scope: the remaining
statement forms (`probe`, `vortex`, `quantum`, `scan`,
`link`, `chronos`, `ether`, `synapse`, `matrix`,
`emit`, `absorb`, `yield`, `unsafe`, `capsule`,
`fusion`, `strand`, `bypass`), tuple destructuring, the
file-scope `realm` form, the `extern` block form,
lambda parameter defaults and a `self` lambda
parameter, a `self` receiver expression, and a block
lambda nested inside an expression stay outside; where
the surface error-recovers (a missing name, a stray
token in a list, a malformed body) this model is a
definite `none`, and trailing commas in parameter,
payload and variant lists are accepted here where the
surface recovers with a diagnostic. Sources: Aho, Lam,
Sethi & Ullman, *Compilers: Principles, Techniques, and
Tools*, 2nd ed., 2007, §4.4 (recursive descent); The
Rust Reference, "Generic parameters" and "Trait and
lifetime bounds" (angle-bracketed type parameters,
`+`-joined bounds); Pratt, *POPL* 1973 (the expression
layer reused). Not a whole-language claim; the
limitations section stays, no `sorry`.

## Parser statement-form ∀-theorem: `probe`/`diverge` and `vortex`

The `ParserStmtForms` model (its own layer module,
`XPhageCore/ParserStmt.lean`, importing the
declaration/block layer unchanged) mechanizes two of
the statement forms that layer left outside:
`probe`/`diverge` pattern matching and `vortex`, the
surface try/catch statement (`vortex { body }` with an
optional `catch`, `catch { body }` or `catch (e) {
body }` clause; it is not a loop). `probe subject {
diverge Pattern -> body … }` mirrors
`parse_probe_stmt`: the subject is a full expression of
the lambda/generics layer, each arm must start with
`diverge`, the arrow is `->`, and an arm body is a
block, one modelled keyword statement (`beam`,
`return`, `break`, `continue`), or an expression.
Patterns mirror the surface pattern grammar: the
wildcard `_`, a bare binding name, a qualified
enum-variant pattern (`Shape.Circle(r)`,
`Geo::Shape::Circle(r)`, `Geo::Shape.Circle(r)` —
`::`-joined segments with an optional final
`.Variant`, payload bindings in parentheses when
present), and literal patterns (string, integer and
float with an optional leading `-`, char, `true`,
`false`); semicolons between arms are skipped, as on
the surface. `vortex` mirrors `parse_vortex_stmt`: a
block, then an optional catch clause whose head is the
plain identifier `catch` (not a keyword on the
surface), with an optional parenthesised
error-variable name and a catch block. Blocks in this
layer are sequences of this layer's statements, so
`probe` and `vortex` nest inside each other and inside
arm blocks; every other statement is the
declaration/block layer's own statement parser
unchanged. Each parser carries that layer's
specification (`Spec`/`SpecW`): proved for every token
list and fuel, a successful statement, block or pattern
parse strictly advances, leaves a suffix or split-`>>`
remainder, and produces a well-formed tree — every
embedded expression well-formed, every nested
statement, arm and catch block well-formed recursively,
and every qualified pattern carrying at least two path
segments (`parseXStmtF_spec`, `parseXBlockF_spec`,
`parsePatternF_spec`). Shape theorems pin an enum
probe with payload-binding, unit-variant and wildcard
arms, literal/realm-qualified/binding patterns with
block and expression arm bodies, a `vortex` with a
named catch variable and a nested `probe`, a `vortex`
with no catch clause, and a bare `catch`. Honest
scope: this is the grammar of the two statement forms
only — pattern exhaustiveness and usefulness, binding
scope and types, the runtime matching and exception
semantics, the other statement-keyword arm bodies
(`bypass`, `scan`, `chronos`, `emit`, `quantum`,
`yield`), a `probe` nested inside an
`if`/`while`/`for` or declaration body, and the
remaining statement forms (`quantum`, `scan`, `link`,
`chronos`, `ether`, `synapse`, `matrix`, `emit`,
`absorb`, `yield`, `unsafe`, `capsule`, `fusion`,
`strand`, `bypass`) stay outside; where the surface
error-recovers (an arm without `diverge`, a `=>` arm
arrow) this model is a definite `none`. Sources: Aho,
Lam, Sethi & Ullman, *Compilers: Principles,
Techniques, and Tools*, 2nd ed., 2007, §4.4 (recursive
descent); Maranget, "Compiling Pattern Matching to
Good Decision Trees", *Proc. ACM SIGPLAN Workshop on
ML*, 2008 (the scrutinee/ordered-clause pattern shape;
the decision-tree compilation is not modelled); The
Rust Reference, "Patterns" and "`match` expressions"
(literal patterns with an optional leading `-`, the
wildcard `_`, enum-variant patterns binding payload
fields); ECMA-262, §14.15 "The `try` Statement" (a try
block with an optional catch clause carrying an
optional binding identifier; the `finally` cleanup
block after it is mechanized semantically in the
Finally layer, while this layer's fragment is the
try/catch parse shape). Not a whole-language claim; the limitations
section stays, no `sorry`.

## Algo stdlib: KMP failure function and search

The `AlgoKMP` model in the Lean file mechanizes
`algo_kmp_table` / `algo_kmp_search` from
`library/algo/algo.xh` over byte lists. The failure table is
defined by the longest-proper-border specification and
proved to meet it at every position
(`piTable_entry_spec`: proper border, and longest), with
`pi[0] = 0`; the surface fallback recurrence is recovered as
a theorem (`piTable_succ_trans`: pi[i] is the automaton
transition from pi[i-1] on pattern[i]), and the after-match
fallback pi[m-1] is the longest proper border of the whole
pattern (`piTable_last`). Search is sound and complete for
every text and pattern (`kmpSearch_mem_iff`: an offset is
reported iff the pattern occurs there, overlapping matches
included, offsets strictly ascending; empty pattern reports
nowhere, as on the surface). The search step abstracts the
fallback while-loop into a longest-prefix-suffix
computation, proved equal to the loop's result from the
stored state (`lps_step`); Vec/str layout and byte indexing
are not modelled, and the surface is tied to the
specification by `tests/formal/check_algo_linkage.py` and
the golden KMP lines — mechanical refinement on a finite
case table, not a proof about the surface on every input.
Not a whole-language claim; the limitations section stays.

## Algo stdlib: BFS completeness

The `AlgoGraph` model (frontier layers over an adjacency
function) now proves both directions for `graph_bfs`:
soundness for every graph and fuel (every returned node is
reachable from the start) and completeness
(`bfs_complete`: every reachable node is returned at some
fuel), together `bfs_mem_iff_reachable`, plus fuel
monotonicity (`bfs_mono`) and the golden graph's isolated
node absent at every fuel. The proof tracks a closedness
invariant — a visited set whose nodes' neighbours all lie
in visited-plus-frontier needs no further exploration, and
one layer preserves it. The Vec/queue/seen layout and visit
order beyond the golden graph are not modelled; the surface
is tied to the specification by
`tests/formal/check_algo_linkage.py` and the golden BFS
lines. Not a whole-language claim; the limitations section
stays.

## Algo stdlib: topological sort

The `AlgoTopo` model mechanizes `graph_topo_sort` /
`graph_has_cycle` from `library/algo/algo.xh` as Kahn
emission over a remaining set: repeatedly emit a node with
no incoming edge from a remaining node, the condition the
surface indegree table implements (duplicate edges count
with multiplicity in the table, which does not change
readiness), smallest ready id first where the surface uses
a FIFO queue -- the emission order differs in general
(golden graph: model `[0, 1, 2, 3, 4, 5]`, surface
`[0, 5, 1, 2, 3, 4]`), both topological orders. Proved for
every graph, under the validity hypothesis excluding the
out-of-range-neighbour panic: a returned order is a
permutation of the nodes with every edge pointing forward
in it (`topoSort_some_spec`, position read by `pos`); a
returned order implies no directed cycle among the nodes
(`topoSort_some_acyclic`); an acyclic graph always returns
an order (`topoSort_some_of_acyclic`), via `source_exists`
-- a nonempty remaining set with no cycle through its
nodes has a ready node, proved by iterating a predecessor
choice `rem.length + 1` times until a node repeats, the
segment between occurrences being a directed cycle; and
together `topoSort_none_iff_cycle`: `none` iff a directed
cycle exists, both directions of the surface contract,
with `hasCycle_iff` for `graph_has_cycle` and
`topoSort_spec` stating the whole specification in one
disjunction. The indegree table and queue layout are not
modelled; the surface is tied to the specification by
`tests/formal/check_algo_linkage.py` (exact queue-order
oracle that also validates permutation/edge-forward or an
independently detected cycle per case) and the golden topo
lines. Not a whole-language claim; the limitations section
stays.

## Algo stdlib: heap array layout

The `AlgoHeapArr` model mechanizes the surface heap layout
itself: parent (i-1)/2, children 2i+1/2i+2, `heap_before`
with its `largest` direction parameter, sift-up/down, push
(append, sift up from the last index) and pop (root out,
last element to the root, sift down). `HeapArr` — every
in-bounds child below its parent in the chosen direction —
is preserved by push and pop for every list in both
directions (min-heap and max-heap both proved, not a dual
remark), pop returns an extremum of the whole array and
removes exactly that element, and sift-up/down restore the
invariant from their stated one-edge/one-node violations,
preserving length and permutation. Bottom-up heapify is
modelled as the surface loop itself (`heapifyDir`:
`i = len / 2`, decrement, sift down, down to 0) and proved
a heap permutation of its input for every list in both
directions (`heapifyDir_spec`), via a sift-down correctness
form relative to a parent-index bound (`siftDown_ge_spec`:
edges below the current index are already heap-ordered,
edges above it are not yet touched, and sift-down touches
no position before its first child index except its root).
Insertion-fold heapify is also a proved heap permutation.
The surface is tied to the model by
`tests/formal/check_algo_linkage.py` heapify drains and
exact heapify layouts and the golden heapify lines.
Correctness only — the bottom-up construction's linear-time
bound is not mechanized. Generic element type is abstracted
to `int`, Vec to list. Not a whole-language claim; the
limitations section stays.

## Algo stdlib: heap drain and heap sort

The `AlgoHeapDrain` model composes the array-layout pop
over a whole drain: repeatedly popping a heap
(`drainDir`, the `heap_sort` extraction loop) yields
every element exactly once in direction order --
pairwise `leDir`, a permutation of the heap, same
length (`drainDir_spec`) -- for every heap and both
directions, and heapify-then-drain (`heapSortDir`, the
surface `heap_sort` / `heap_sort_desc` shape) is a
sorted permutation of every input list
(`heapSortDir_spec`; ascending and descending readings
stated separately).  This discharges, for the pop-only
regime, the extract-min contract the Dijkstra/A*/Prim
frontier models abstract their heap to: each pop
returns an extremum of the whole remaining array and
preserves the layout invariant (`popArr_spec`), and the
drain theorem is the induction composing those facts.
Interleaved push/pop frontier discipline, equal-key tie
order, the generic element type (abstracted to `int`)
and the `Vec` layout are not modelled; the surface is
tied to the model by `tests/formal/check_algo_linkage.py`
(heap drains, exact heapify layouts, and `heap_sort` /
`heap_sort_desc` cases against a sorted oracle) and the
golden heap lines.  Correctness only -- no complexity
bound is mechanized and stability is not claimed (the
surface documents `heap_sort` as not stable).  Not a
whole-language claim; the limitations section stays.

## Algo stdlib: Floyd-Warshall in-place sweep

The `AlgoFloydInPlace` model closes the aliasing gap
the simultaneous-update `AlgoFloyd` recurrence left
pinned by linkage.  The surface `graph_floyd_warshall`
updates one flat table in place, so a cell read later
in a `k` phase may already have been written in that
phase.  Proved for every table, every `k` and every
cell order, repeats included: while the `k` diagonal
is not negative (`DiagNonneg`), the `k` row and column
are fixed points of the step (`fwStep_row`,
`fwStep_col` -- relaxing through `k` adds the
non-negative diagonal), so every in-place write
computes the simultaneous value
(`fwSweep_eq_simultaneous`: swept cells hold their
step value against the starting table, unswept cells
are untouched), and a covering sweep starting from
`fw E k` lands exactly on `fw E (k + 1)` at every cell
below `n` (`fwSweep_fw`).  Agreement is therefore
phase by phase exactly while no negative diagonal has
appeared, which is the condition under which the
surface returns a table at all; the
negative-diagonal divergence, the flat `Vec` layout,
the reachability side-table and overflow are not
modelled and stay pinned by
`tests/formal/check_algo_linkage.py` Floyd cases and
the golden Floyd lines.  Not a whole-language claim;
the limitations section stays.

## Algo stdlib: lower/upper bound

The `AlgoBounds` model mechanizes
`algo_lower_bound` / `algo_upper_bound` /
`algo_count_sorted` as one fuelled half-open binary
search over a monotone predicate (`boundSearch`:
`lo = 0`, `hi = len`, probe
`mid = lo + (hi - lo) / 2`, discard the half
sortedness rules out), proved once for every sorted
list and monotone predicate: the result is the exact
transition index, predicate false below it and true
from it on (`boundSearch_spec`).  The surface bounds
are its two readings -- below the lower bound every
element is `< x` and from it on `≥ x`
(`lowerBound_spec`), dually for the upper bound --
and the equal range is exactly `[lower, upper)` with
`lower ≤ upper` (`countSorted_spec`), so
`count_sorted` counts the indices holding `x`.
Unsorted input is outside the surface contract and
outside the theorem; the generic element type is
abstracted to `int`, `Vec` to list, and the surface
is tied by `tests/formal/check_algo_linkage.py`
bound cases against a bisect oracle and the golden
bound lines.  `algo_binary_search` (a collections
forward) is not modelled, and the logarithmic probe
bound is not mechanized.  Not a whole-language
claim; the limitations section stays.

## Algo stdlib: prefix sums and range sum

The `AlgoPrefix` model mechanizes
`algo_prefix_sum_int` -- the exclusive scan with the
total appended, `out[0] = 0`,
`out[i + 1] = out[i] + v[i]` -- and
`algo_range_sum_int`, for every list: the scan has
`len + 1` entries, entry `n` is the sum of the first
`n` elements (`prefixSums_getAt`), consecutive
entries differ by the element between them, the last
entry is the whole sum, and the one-subtraction range
query is exactly the window sum
(`rangeSum_spec`: `prefix[hi] - prefix[lo]` is the
sum of `v[lo..hi)` for `lo ≤ hi ≤ len`).
Out-of-range windows panic on the surface and are
outside the theorem; the float twin is not modelled
(rounding is not exact), `Vec` is abstracted to list,
and the surface is tied by
`tests/formal/check_algo_linkage.py` prefix cases
and the golden prefix lines.  Not a whole-language
claim; the limitations section stays.

## Algo stdlib: extremum scan and sorted check

The `AlgoExtremum` model mechanizes `algo_min` /
`algo_max` (one-pass best-so-far scan, `None` on
empty) and `algo_is_sorted` (adjacent-pair check) for
every list: the extremum is `none` exactly on the
empty list, and a returned extremum is an element of
the list bounding every element (`algoMin_spec`,
`algoMax_spec`); the adjacent check decides pairwise
sortedness exactly (`isSortedCheck_iff`) -- the same
sortedness the bound-search and merge-sort theorems
consume, so the check's output feeds those contracts.
Extremum index and tie position
(`algo_min_index` / `algo_max_index`) are not
modelled; the generic element type is abstracted to
`int`, `Vec` to list, and the surface is tied by
`tests/formal/check_algo_linkage.py` extremum cases
and the golden lines.  Not a whole-language claim;
the limitations section stays.

## Algo stdlib: quickselect

The `AlgoQuickselect` model mechanizes
`algo_kth_smallest` (middle-element pivot, Lomuto
partition scan, narrow to the side holding `k`) for
every list and index: an in-range `k` returns an
element of the list with at least `k + 1` elements
`≤` it and at least `length - k` elements `≥` it
(`kthSmallest_spec`) -- the counting form of
"the result is `sorted[k]`", duplicates included --
and the result is `none` exactly when `k` is out of
range (`kthSmallest_eq_none_iff`). The partition scan
itself is proved to split the non-pivot elements into
a `< pivot` segment and a `≥ pivot` segment that
together permute the input (`lomutoScan_spec`,
`partition_perm`). The surface window indices and
swap order are abstracted away (the model's right
segment keeps scan order; the surface swaps scramble
it, unobserved by the specification); correctness
only, no expected-linear-time claim; generic element
type and `Vec` layout stay pinned by
`check_algo_linkage.py` quickselect cases. Source:
Hoare, "Algorithm 65: Find", *Communications of the
ACM* 4(7), 1961; Lomuto partition as in Bentley,
*Programming Pearls*, 1986. Not a whole-language
claim, limitations stays, no `sorry`.

## Algo stdlib: next permutation

The `AlgoNextPerm` model mechanizes
`algo_next_permutation_int` (rightmost-ascent pivot,
swap with the least greater element to its right,
reverse the suffix; descending input resets to
ascending with `false`) for every list: the output is
always a permutation of the input; on `true` it is
lexicographically greater and immediate -- no
permutation of the input lies strictly between -- and
on `false` the input is descending and the output
ascending (`nextPermutation_spec`, over the inductive
lexicographic order `LexLt`). The model reads the
pivot scan from the right functionally
(`nextPermStep`); the ascending suffix is the
already-proved heap sort, the ascending form of the
surface reversal. In-place mutation and `Vec` layout
are abstracted to list values, pinned by
`check_algo_linkage.py` next-permutation cases.
Sources: Narayana Pandita, *Ganita Kaumudi*, 1356;
Knuth, TAoCP vol. 4A, §7.2.1.2. Not a whole-language
claim, limitations stays, no `sorry`.

## Algo stdlib: rotate and median

The `AlgoRotateMedian` model mechanizes
`algo_rotate_left` (wrapped shift, negative rotates
right) and `algo_median_int` (sorted middle / mean of
middles, `None` on empty) for every list: rotation
preserves length, permutes the input, rotation by
`0` and by the length is the identity, and rotations
compose by adding shifts (`rotateLeft_add`); the
median is `none` exactly on the empty list and
otherwise the exact rational sorted middle / mean of
middles with at most half the elements strictly on
either side (`medianInt_spec`). The surface median
returns a float cast of the exact value, which can
round for very large inputs; the model is exact.
Generic element type and `Vec` layout stay pinned by
`check_algo_linkage.py` rotate/median cases. Sources:
Bentley, *Programming Pearls*, 1986, §2.3; Knuth,
TAoCP vol. 3, §5.3.3. Not a whole-language claim,
limitations stays, no `sorry`.

## Algo stdlib: A* re-expansion

The `AlgoAStarReopen` model mechanizes `graph_astar`'s
actual process -- no closed set, stale heap entries
skipped, every strict `g` improvement pushed -- for
every edge list and every admissible heuristic with
`h goal = 0`, including admissible-but-inconsistent
heuristics under which a node is expanded, improved,
and expanded again. The invariant is coverage: every
finite `g` either has its exact frontier entry present
or was expanded at that value, so every walk to the
goal is shadowed by a frontier entry with `f` no larger
than its cost (`cover_path`). For every fuel, if the
process returns, a returned cost is an achievable walk
cost no walk beats and a returned `none` means the goal
is unreachable (`astarReopen_spec`). Honest scope:
termination (a fuel bound) is not modelled, parent
pointers and path reconstruction stay pinned by
`check_algo_linkage.py` A* cases (including an
inconsistent-heuristic case whose optimum needs a
re-expansion), and `h goal = 0` is now stated in the
surface contract -- admissibility alone allows
`h goal < 0`, which understates the goal's `f`.
Sources: Hart, Nilsson & Raphael, *IEEE Trans. SSC*
4(2), 1968; Dechter & Pearl, *JACM* 32(3), 1985. Not a
whole-language claim, limitations stays, no `sorry`.

## Algo linkage: generated axis

The algo linkage check
(`tests/formal/check_algo_linkage.py`) no longer rests
on one hand-written case table.  Beyond that table, a
seeded generator (the project's own LCG, no library
randomness, so every run is reproducible) appends
222 generated cases on every algo axis -- small-
alphabet strings for KMP/pi, directed graphs for
BFS/topo/SCC, weighted graphs for Dijkstra,
Bellman-Ford and Floyd-Warshall (negative edges where
the specification allows them), A* graphs whose
heuristics are drawn between 0 and the exact
distance-to-goal (admissible by construction,
`h[goal] = 0`, usually inconsistent, so re-expansion
is exercised beyond the one hand-written case), MST
edge sets with self-loops and duplicates, and integer
lists with duplicates and negatives for heap, bounds,
prefix, extremum, quickselect, next-permutation,
rotate and median.  The default seed is fixed for CI
(667 output lines agree); `XPHAGE_LINKAGE_SEED=<int>`
selects a different generated family, so the linkage
axis is a family of case tables rather than one
table, and seed sweeps are a mechanical way to widen
it further.  Generated cases are judged by the same
independent oracles as the hand-written ones,
including their per-case specification assertions
(topo permutation/forward edges or independent cycle
detection, SCC mutual-reachability classes,
shortest-path enumeration, MST brute-force optimum);
the first seed sweep already exposed and fixed an
oracle bug (the Prim brute-force optimum must be
restricted to the start component, or negative edges
elsewhere lower it).  Honest scope: each run is still
finite, there is no shrinking, and generated testing
is not a proof that the surface refines the models on
every input.  Source: Claessen & Hughes, "QuickCheck:
A Lightweight Tool for Random Testing of Haskell
Programs", *ICFP* 2000, pp. 268-279 -- generated
cases judged against an executable specification;
the generator and oracles here are this project's
own, no code copied.  Not a whole-language claim,
limitations stays, no `sorry`.

## Backend control flow and calls ∀-theorem

The `BackendControl` model extends the straight-line
`SExpr` subset with `if a < b then t else e`, a
`while a < b` loop over an accumulator (bound as
`var 0` in the condition and body, starting at 0,
returning the final accumulator), one-argument calls
into a function table (parameter `var 0` in the
callee, recursion included, bounded by source fuel),
and addition/multiplication of subexpressions so call
results compose. Compilation emits relative jumps --
forward for branch and loop exit, backward for the
loop back-edge -- a compare-and-jump that pops both
operands (the emitter's `cmp`/`jcc` shape), and
`call`/`ret` over an explicit frame stack (saved
code, return pc, saved environment; the argument
moves into a fresh one-slot environment, the result
stays on the value stack). Each function compiles to
its own segment ending in `ret`.

Proved for every source program, function table,
environment, stack, frame stack, and code placement:
if the source evaluates to `v` within its fuel, the
machine steps from the compiled segment to just past
it with `v` pushed and the environment and frames
restored (`compileC_preserves`, by source-fuel
induction with the loop statement carried alongside);
in particular a whole program halts -- no further
step -- holding exactly the source value
(`compileC_program_halts`). The statement is
placement-independent (`Seg`: the segment occurs at
the pc), so compiled fragments compose inside larger
code, branches, loops and callees alike. Examples
pin recursive factorial (`fact 5 = 120`, source and
machine) and the accumulator loop counting to 5.
Honest scope: mathematical integers, one argument,
no aggregates/closures/FFI, label resolution is
relative offsets only (no assembler encoding), the
panic paths and the C++ emitter are outside, and
this is not a verified compiler. Sources: Leroy,
"Formal Verification of a Realistic Compiler",
*CACM* 52(7), 2009 (simulation/preservation
discipline); Appel, *Modern Compiler
Implementation*, 1998 (frames and calling
conventions). The model and proofs are this
project's own. Not a whole-language claim,
limitations stays, no `sorry`.

### Fuel monotonicity and halt determinism ∀-theorems

Two properties the preservation theorem relies on are
now mechanized in the same `BackendControl` model.
Fuel adequacy: a source program (loops and recursive
calls included) that evaluates to `v` within `fuel`
evaluates to the same `v` within any larger budget
`fuel + k` (`cEval_fuel_mono`, with the loop form
`cWhile_fuel_mono`, by source-fuel induction carrying
both statements), so preservation is not an artefact
of one exact fuel count. Halt determinism: the
machine step is a function, so two runs from one
state that both halt end in the same state
(`CSteps_halt_deterministic`); composed with
preservation, any halting run of a compiled whole
program ends holding exactly the source value
(`compileC_result_unique`) -- the result is unique,
not merely existent. Sources: Leroy, *CACM* 52(7),
2009 (fuel/adequacy discipline); Pierce, *Types and
Programming Languages*, 2002, ch. 3 (determinism of
a functional small-step semantics). Statements and
proofs are this project's own. Honest scope
unchanged: the modelled fragment only, not a
verified compiler, not a whole-language claim,
limitations stays, no `sorry`.

## References

- Wright & Felleisen, "A Syntactic Approach to Type Soundness",
  *Information and Computation* 115(1), 1994 — progress and
  preservation as the soundness method.
- Igarashi, Pierce & Wadler, "Featherweight Java", *ACM TOPLAS*
  23(3), 2001 — the minimal-core-calculus approach this document
  follows.
- Jung, Jourdan, Krebbers & Dreyer, "RustBelt", *POPL 2018* —
  mechanized safety for a Rust core calculus; cited as the
  standard we have **not** met.
- Micinski, *Type Soundness for STLC* (CIS 352 lecture
  notes, kmicinski.com/cis352-s26/stlc-formal) — the
  Lean 4 progress/preservation mechanization pattern for
  function application, adapted here to first-order
  calls with region bounds; no code copied.
- Nipkow & Paulson, "Proof Pearl: Defining Functions
  over Finite Sets", TPHOLs 2005 — finite sets built by
  insert over the empty set, with repetition and order
  ignored; the membership-after-insert/erase laws the
  `Set<int>` core proves in its own list form, no code
  copied.
- Lasser & Egolf, "Verbatim: A Verified Lexer Generator",
  *LangSec* 2021 — maximal-munch lexer correctness; the
  front-end core mechanizes longest-match tokenisation for
  the real XPhage token rules in its own form, no code
  copied.
- Chassot & Kunčak, "Formally Verified Linear-Time
  Invertible Lexing", arXiv:2510.18479 — longest-match
  lexing with printing/lexing invertibility under
  separability; the canonical-token round trip here is
  that property for the modelled fragment, no code copied.
- Williams, "Algorithm 232: Heapsort", *CACM* 7(6), 1964 —
  the binary heap whose array layout the heap core
  mechanizes, no code copied.
- Floyd, "Algorithm 245: Treesort 3", *CACM* 7(12), 1964 —
  bottom-up heap construction, the loop shape the heapify
  core mechanizes, no code copied.
- Moore, "The shortest path through a maze", *Proc. Int.
  Symp. on the Theory of Switching*, 1959 — breadth-first
  layering the BFS core mechanizes, no code copied.
- Kahn, "Topological sorting of large networks", *CACM*
  5(11), 1962 — the indegree queue whose ready condition
  the topological-sort core mechanizes, no code copied.
- Knuth, Morris & Pratt, "Fast pattern matching in
  strings", *SIAM Journal on Computing* 6(2), 1977 — the
  failure function the KMP core mechanizes; the scan never
  moves backwards in the text, no code copied.
- Pratt, "Top Down Operator Precedence", *POPL* 1973 —
  precedence as data with a minimum-binding-power
  threshold; the grammar fragment mirrors the real
  parser's precedence table and associativity in that
  shape, no code copied.
- Lean 4 theorem prover (leanprover/lean4) — the proof
  assistant checking `tests/formal/lean/` (layer modules under `XPhageCore/`, root `XPhageCore.lean`);
  toolchain pinned in `tests/formal/lean/lean-toolchain`.
- The Rust Reference, "Expressions" (place expressions,
  moved and copied types) and "Patterns" (partial move
  by mixed move/reference bindings), doc.rust-lang.org
  — the place discipline the partial-move core
  mechanizes in its own form; no code copied.
- Reynolds, "Types, abstraction and parametric
  polymorphism", 1983, and Wadler, "Theorems for
  free!", FPCA 1989 — parametricity; the
  generic-parameter core mechanizes the substitution
  lemma and free theorems in its own form, no code
  copied.
- Maranget, "Warnings for pattern matching",
  *Journal of Functional Programming* 17(3), 2007 —
  usefulness, exhaustiveness and specialization;
  the nested-pattern core mechanizes the
  specialization recursion in its own form, no code
  copied.
- Weiss, Gierczak, Patterson, Matsakis & Ahmed,
  "Oxide: The Essence of Rust", arXiv:1903.00982 — a
  source-level formalization of borrow checking proved
  by progress and preservation; the checker-core style
  here follows that shape, no code copied.
- Kildall, "A Unified Approach to Global Program
  Optimization", *POPL* 1973 — fact pools at program points,
  generate/kill transfer functions and intersection at merges;
  the copy-propagation core mechanizes that shape for
  register-copy facts, and the dead-assignment core its
  backward form (liveness, union at merges), in their own
  form, no code copied.
- Cousot & Cousot, "Abstract Interpretation: A Unified
  Lattice Model for Static Analysis of Programs by
  Construction or Approximation of Fixpoints", *POPL* 1977
  — the join as least upper bound of path states; the
  analyser-join core mechanizes that merge for
  moved/invalidated/places facts in its own form, no
  code copied.
- Sharir & Pnueli, "Two Approaches to Interprocedural
  Data Flow Analysis", in Muchnick & Jones (eds.),
  *Program Flow Analysis: Theory and Applications*,
  Prentice-Hall, 1981 — the functional approach: a
  procedure summarised once as entry-to-exit facts and
  applied at every call site; the analyser-summary core
  mechanizes that summary vocabulary and its least
  fixpoint in its own form, no code copied.
- Tofte & Talpin, "Implementation of the Typed
  Call-by-Value λ-calculus using a Stack of
  Regions", *POPL* 1994 — all runtime values,
  including closures, live in regions, and
  region/effect inference decides where they may be
  allocated and when a region may be deallocated;
  the analyser-lambda core mechanizes the closure
  region summary in its own form, no code copied.
- Talpin & Jouvelot, "Polymorphic Type, Region and
  Effect Inference", *Journal of Functional
  Programming* 2(3), 1992 — a function's effect is
  polymorphic in the closures supplied to it; the
  conditional store through a closure parameter
  mechanizes that shape in its own form, no code
  copied.
- Minamide, Morrisett & Harper, "Typed Closure
  Conversion", *POPL* 1996 — closure conversion
  separates code from data, the environment holding
  exactly the free variables; the capture analysis
  core mechanizes that collection and classification
  in its own form, no code copied.
- Sagiv, Reps & Horwitz, "Precise Interprocedural Dataflow
  Analysis via Graph Reachability", *POPL* 1995 —
  copy-constant propagation interpreting `x := y` (and
  `x := c`) precisely; the copy core models the copy half
  intraprocedurally and composes it with the constant half,
  no code copied.
- Allen, "Control Flow Analysis", *ACM SIGPLAN Notices*
  5(7), 1970 — the dataflow framing of loop optimization;
  the LICM core mechanizes the invariant-assignment hoist
  in that shape, in its own form, no code copied.
- Reynolds, "Definitional Interpreters for Higher-Order
  Programming Languages", *Proceedings of the ACM Annual
  Conference*, 1972, pp. 717-740 -- defunctionalization:
  a lambda becomes tagged data carrying its free
  variables and application dispatches on the tag; the
  backend closure layer mechanizes that shape in its
  own form, no code copied.
- Appel & Jim, "Continuation-Passing, Closure-Passing
  Style", *POPL* 1989 -- closure conversion: a closure
  as code pointer plus a flat environment record passed
  at the call; the closure layer's tag-plus-captures
  layout and indirect dispatch follow that shape, no
  code copied.
- Matthews & Findler, "Operational Semantics for
  Multi-Language Programs", *ACM Transactions on
  Programming Languages and Systems* 31(3), 2009 --
  multi-language operational semantics built around
  boundaries, the points where control flow and values
  cross between languages; the backend FFI layer
  mechanizes that boundary shape for scalar extern
  calls, in its own form, no code copied.
- Patterson & Ahmed, "The Next 700 Compiler Correctness
  Theorems (Functional Pearl)", *Proceedings of the ACM
  on Programming Languages* 3 (ICFP), 2019 -- compiler
  correctness in the presence of linking with
  components compiled from other languages; the FFI
  layer's preservation statement quantifies over the
  foreign table in that spirit, no code copied.
- Muchnick, *Advanced Compiler Design and Implementation*,
  Morgan Kaufmann, 1997, and Appel, *Modern Compiler
  Implementation*, Cambridge, 1998 — size-gated inlining,
  inlining as the enabling step for interprocedural
  optimization, and loop optimization with the zero-trip
  side condition; the inlining and LICM cores mechanize
  those shapes for the fragment in their own form, and
  Appel's frame/calling-convention shape is what the
  backend control-flow/call core mechanizes for its
  one-argument fragment, no code copied.
- Bernstein, "Analysis of Programs for Parallel
  Processing", *IEEE Transactions on Electronic
  Computers* 15(5), 1966, and Allen & Kennedy,
  *Optimizing Compilers for Modern Architectures*,
  Morgan Kaufmann, 2002 — the three disjointness
  conditions on read/write sets and dependence
  analysis as the licence for reordering; the
  scheduling core mechanizes adjacent independent
  swaps and a list scheduler inside that licence,
  in its own form, no code copied.
- Wegman & Zadeck, "Constant Propagation with
  Conditional Branches", *ACM Transactions on
  Programming Languages and Systems* 13(2), 1991
  — the three-level lattice, meet at merges,
  executable-edge tracking and worklists; the
  SCCP core mechanizes that shape over the
  structured fragment, in its own form, no code
  copied.
- Pnueli, Siegel & Singerman, "Translation Validation",
  *TACAS* 1998 — mechanically validating the artefact
  against the model decision by decision, with refinement
  as the stated relation; the ownership linkage check
  follows that shape for the XP3001-XP3021 decision table,
  no code copied.
- Leroy, "Formal Verification of a Realistic Compiler", *CACM*
  52(7), 2009 (CompCert) — verified compilation, including
  dead-code elimination against an observable-behaviour
  semantics; cited as the standard differential testing
  substitutes for here, for the weakened observation
  the dead-assignment core proves preservation under,
  and for the simulation/preservation discipline the
  backend control-flow/call core follows in its own
  form, no code copied.
- Cytron, Ferrante, Rosen, Wegman & Zadeck,
  "Efficiently Computing Static Single
  Assignment Form and the Control Dependence
  Graph", *ACM Transactions on Programming
  Languages and Systems* 13(4), 1991 — single
  assignment and phi-functions at merges; the
  SSA core mechanizes that data layer (versioned
  names, phi least upper bounds, executable-
  predecessor phis, def-use edges) in its own
  form, no code copied.
- Andersen, "Program Analysis and
  Specialization for the C Programming
  Language", DIKU Technical Report 94/19,
  1994 — inclusion-based points-to
  constraints (address-of, copy, load,
  store) and their least solution; the alias
  core mechanizes that constraint layer and
  its soundness bridge in its own form, no
  code copied.
- Steensgaard, "Points-to Analysis in Almost
  Linear Time", *POPL* 1996 — unification
  instead of inclusion; cited for the
  precision trade the alias core declines,
  keeping copy directed.
- Lengauer & Tarjan, "A Fast Algorithm for
  Finding Dominators in a Flowgraph",
  *TOPLAS* 1(1), 1979, and Cooper, Harvey &
  Kennedy, "A Simple, Fast Dominance
  Algorithm", Rice TR-06-33870, 2001 — the
  algorithms computing the dominance
  relation the SSA-construction core defines
  over paths; the dominator-algorithm core
  mechanizes the iterative-dataflow form in
  its own form, no code copied.
- Pearce, Kelly & Hankin, "Efficient
  Field-Sensitive Pointer Analysis for C",
  *PASTE* 2004 — separate points-to sets per
  field of an object; the alias-worklist
  core mechanizes that separation as a name
  encoding in its own form, no code copied.
- Shivers, "Control-Flow Analysis in
  Scheme", *PLDI* 1988, and Smaragdakis &
  Balatsouras, "Pointer Analysis",
  *Foundations and Trends in Programming
  Languages* 2015 — context sensitivity by
  distinguishing a variable per calling
  context; the alias-worklist core
  mechanizes the one-context-number form in
  its own form, no code copied.
- Lattner & Adve, "LLVM: A Compilation
  Framework for Lifelong Program Analysis &
  Transformation", *CGO* 2004 — the backend
  the LLVM corpus differential exercises; no
  code copied.
- Dechter & Pearl, "Generalized Best-First Search
  Strategies and the Optimality of A*", *Journal of the
  ACM* 32(3), 1985 — admissible-but-inconsistent
  heuristics and node re-expansion; the
  `AlgoAStarReopen` core mechanizes the re-expansion
  process in its own form, no code copied.
- Pierce, *Types and Programming Languages*, MIT
  Press, 2002, ch. 3 -- determinism of a functional
  small-step semantics; the backend halt-determinism
  core mechanizes that property for the modelled
  machine in its own form, no code copied.
- Claessen & Hughes, "QuickCheck: A Lightweight Tool
  for Random Testing of Haskell Programs", *ICFP*
  2000, pp. 268-279 — generated cases judged against
  an executable specification; the algo linkage
  generated axis follows that shape with its own
  seeded generator and oracles, no shrinking, no code
  copied.
- Java Language Specification, §14.20.2, "Execution
  of `try-finally` and `try-catch-finally`", and
  ECMA-262, §14.15, "The `try` Statement", with
  §6.2.4, the Completion Record — abrupt completion
  and the finally replacement rule; the Finally
  layer mechanizes the completion semantics with
  XP2079 removing the replacement case, in its own
  form, no code copied.
- SEI CERT ERR04-J, "Do not complete abruptly from
  a finally block" — the masking hazard an abrupt
  finally creates; XP2079 rejects it instead of
  relying on a style rule.
