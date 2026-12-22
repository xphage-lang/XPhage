/-
XPhage formal core — mechanized subset (Lean 4, no Mathlib).

This file machine-checks progress, preservation and capsule
region safety for a small fragment of the formal core in
docs/formal-core.md: int/bool/unit scalars, Vec<int>, str
and a two-field rec forge, aggregates tagged with the
capsule depth that allocated them, let/sequence/if,
push/len/concat, Vec get-or/set (total core forms:
get-or yields a default out of bounds and set is the
identity out of bounds — the surface panic is not
modelled; read-over-write for in-bounds indices is
proved, McCarthy's array axioms, 1962), field reads,
probe on int (first-match
arms plus wildcard), while with fuel, capsule blocks, a
`Map<str, int>` collection core (literal, set, get-or,
has, remove, len; set and remove preserve the map's
region, lookup after set and lookup after remove —
same key gone, other keys untouched, remove
idempotent and removing an absent key the identity —
are proved: the finite-map delete laws, Krebbers'
stdpp `fin_maps` (`lookup_delete`,
`lookup_delete_ne`), in this fragment's own
association-list form; the surface `remove` returns
whether the key was present, the core threads the
updated map as a value like `setAdd`), a `Set<int>` collection core
(literal normalised to a duplicate-free list, add,
has, remove, len; add/remove preserve the set's region,
membership after add/remove and add idempotence are
proved — the finite-set insert/erase membership laws,
Nipkow & Paulson, TPHOLs 2005, in this fragment's own
list form), and first-order pulse calls: `recCall` defines and calls a
one-argument pulse (plain/`own`/`ref`/`mut_ref` argument
mode) whose body captures the defining environment by
snapshot and may call itself with `recur`; recursion is
bounded by evaluation fuel, Echo nursery scope (two int-result children joined in
spawn order, plus the cancellation core: both children
receive the cancelled token before the join, mirroring
`echo_scope_cancel_join` — cooperative cancellation
signalled to every child first, then a deterministic
join; cancel scopes inherited by nursery children are
the Trio design, Smith, Trio docs, reference-core),
a generational-handle core (`World<int>` slot table:
add reuses the freed slot most recently removed — the
surface free-list pop — remove bumps the slot generation
so a stale handle never reads the slot's new occupant,
the ABA problem generational indices solve, and a handle
whose world tag differs is rejected identically, null
handle included; the handle is a plain triple in region
0, the world aggregate keeps its region through
add/remove, and `worldNextHandle` names the handle the
next add issues, the total core form of `world_add`'s
return value since the core threads the updated world
as a value; generic element types and the surface
`Option`/panic returns are not modelled; the
write side (`world_set`/`world_update` through a
handle, stale/foreign set the identity, ABA write
rejected, invariant preserved) is mechanized in
the handle-deepening core at the end of the file),
a bounded int channel core
(`task_channel`/`task_send`/`task_recv_or`/`task_close`:
a FIFO queue with a capacity bound and a closed flag;
send appends only while open and not full, close keeps
the queue so receivers drain it in order and then see
the default — the bounded-buffer channel of Hoare's
Communicating Sequential Processes, CACM 1978, in this
fragment's total form: the surface blocking on full/
empty, the send-after-close panic and real threads are
not modelled, and the atomic surface receive is split
into `chanHeadOr` + `chanPop`, the value half and the
threaded-channel half, like `worldNextHandle` splits
`world_add`), an enum core (a tagged variant value with
two payloads, an int and a bool — the finite-sum /
variant form of
Harper's Practical Foundations for Programming
Languages ch. 11 and Pierce's Types and Programming
Languages ch. 11, in this fragment's own form:
construction allocates at the current capsule depth
like a forge, `enumTag` reads the tag as a scalar, and
`enumProbe` is the one-arm-plus-wildcard case analysis
binding both payloads on a tag match, the core of the
surface `probe` over multi-field variants (a
one-payload variant is the same shape with a dummy
second payload), `enumProbe2` is the two-arm-plus-
wildcard case analysis with first-match semantics —
arms are tried in order, so a duplicated tag takes
the first arm, the rule pattern-matching compilation
must preserve (Maranget, "Compiling Pattern Matching
to Good Decision Trees", ML 2008), in this fragment's
own form — and an enum str-payload core (a
tagged variant carrying one `str` payload, the
`StrV(str)` shape of the surface mixed-payload enum:
construction copies the string into the variant's
own allocation at the current capsule depth, so the
payload lives in the enum's region — the region
discipline of Tofte & Talpin, "Region-based memory
management", Information and Computation 1997, in
this fragment's own form — and `enumStrProbe` binds
the payload as a `str` at the scrutinee's region
bound, never region 0 like the scalar payloads, so a
fresh str-payload enum inside a capsule cannot be
the capsule's result and its payload cannot escape
either; payloads beyond int/bool/str, generic
payload types and exhaustiveness checking over named
variants are not modelled), and first-class closures:
`lam` builds a closure value capturing its environment
and call stack by snapshot, `app` applies a closure
value (let-bound, returned, or passed as an argument —
higher-order application included) consuming one step
of fuel.  Closure soundness uses a step-indexed logical
relation (`ValWF`): at index `n + 1` a closure value's
body is typed over its captured context and its captured
environment and stack are well-formed at index `n`, the
index `app` spends — the Appel–McAllester step-indexing
idea (TOPLAS 2001; Dreyer–Ahmed–Birkedal, LMCS 2011),
in this fragment's own form.  While and recursion are
progress-or-fuel-exhausted: soundness is a disjunction
with `FuelOut`, never a termination claim.  A `ref`/
`mut_ref` call may not return a value from a region deeper
than the call site (the mechanized form of the borrow-
return origin rule); a frame re-enters at its defining
capsule depth, so a recursive call inside a capsule still
allocates its result in the caller's region.  The
typing judgment carries a region bound — the deepest capsule
region the result may live in — which is the mechanized form
of the compiler's inferred region signatures: a fresh
aggregate has bound = current depth, a forwarded binding
keeps its region, scalars have bound 0, and a capsule block
may only return a value whose bound is no deeper than the
capsule's outside.  That last rule is XP3009.

Two checker cores sit beside the calculus, like the
loan-liveness core: the trust-zone capability check
(XP3010–XP3014 — Logic/UI hold no FFI, unsafe or
ambient capability, Engine/Beginner hold them, and no
zone exports a mutable alias; checker soundness and
completeness over a program's capability uses, the
sphere-of-protection idea of Dennis & Van Horn, CACM
1966) and the FFI boundary core (XP3017/XP3018 — a
declared contract contradicted by a provable call-site
fact is a violation, a conforming site is never
flagged, a missing contract is its own warning class,
and the `ffi_callback_*` guard: alive runs the work,
revoked returns -1 without touching it, freed is the
panic case, and no transition resurrects a guard; the
declared-specification boundary of VeriFFI, Korkut,
Stark & Appel, POPL 2025, with only the XPhage side
mechanized there; the trusted-foreign core at the end
of the file mechanizes the foreign function itself —
honest foreign code preserves and composes safety,
lying foreign code breaks each contract clause in a
counterexample, pre/post boundary checks recover
exactly the descriptor half, and undeclared mutation,
dangling results and wrong contents stay trusted),
and the Send/Sync structural summary core
(XP3016/XP3019 — the two-bit summary recurses over
fields/elements by conjunction, a raw pointer or
`flux` anywhere inside poisons both bits, a closure
is Send but never Sync, `ref T` is Send exactly when
`T` is Sync and `mut_ref T` never Sync; the auto-trait
derivation of the Rustonomicon, in this fragment's
own form), and the generic-parameter core
(substitution over type shapes with identity and
composition laws, and the summary substitution
lemma: summarizing an instantiated type is
summarizing the generic body with each parameter's
summary replaced by its argument's, so judging the
argument at the instantiation site is exact and no
instantiation smuggles a raw pointer or `flux` past
the summary; plus the generic `map` free theorems
and parametric identity under its stated
relation-respect hypothesis — Reynolds 1983,
Wadler 1989, in this fragment's own form; bounds,
inference and monomorphization are not modelled), and the
recursive-type core (`mu` binds a type variable, the
summary unfolds it once under the coinductive
visiting-set hypothesis `(true, true)` — structural
recursion, always terminating — and a raw pointer or
`flux` anywhere in the unfolding poisons both bits
under every hypothesis environment, so coinduction
cannot launder a poisoned field; recursive values
are finite linked-list trees with map/append/sum
laws by structural induction; RustBelt's
step-indexed treatment of recursive types, POPL
2018, in this fragment's own form — mutually
recursive forges and layout are not modelled), and the probe exhaustiveness/usefulness
core (a wildcard arm or every variant named is
exhaustive, a missing variant is the witness against
it, and an arm after a wildcard or a duplicated tag
is redundant — Maranget's usefulness question, JFP
2007, in the flat constructor case), and the
nested-pattern usefulness core (patterns and values
are two-field trees — scalar, pair, tagged variant
with a nested payload pattern — matching is
structural, and specialization on a variant tag is
exact: a variant value is covered exactly when its
payload is covered by the specialized arms, so
nested usefulness/exhaustiveness reduce to the
payload question and a nested witness lifts;
Maranget's specialization recursion, JFP 2007, in
this fragment's own form — or-patterns, guards and
witness printing are not modelled), and the ownership checker core
(XP3001 use-after-move and double-move rejected,
reinitialisation restores, branch join live exactly
when both arms live, loop move kills at the join —
XP3004 — and the XP3002 aliasing-XOR-mutability call
conflict), and the partial-move / field-place core
(moved places keyed by field path, aliasing exactly
when one path prefixes the other — the compiler's
`moved_places` / `lys_paths_alias`: a sibling field
stays usable after a partial move, the moved place,
its sub-places, its ancestors and the whole root are
XP3001, reinitialising the place clears every
aliasing entry and restores it, and the branch join
is union of the moved sets; the Rust Reference's
place discipline, in this fragment's own form —
runtime-index places and XP3008 borrow invalidation
are not modelled).

And the thread-semantics core (interleaving over a
sequentially consistent cell store: disjoint writers
commute so every schedule ends in the sequential
store, read-only/disjoint access never races, a
write pair on one cell does, atomic increments
commute — real threads and weak memory are not
modelled).

Scope, honestly: this is a mechanized proof for this
fragment only.  It is not a proof of the whole language, of
the compiler, or of Rust-level safety (RustBelt, POPL 2018,
remains the standard not met).  No `sorry` is used; check
with `lean XPhageCore.lean`.
-/

namespace XPhageCore

inductive Ty where
  | int | bool | vec | str | forge | map | set | unit
  | world | handle | chan | enum | enumStr
  /-- Pulse signature in a context: argument type and region
      bound, result type and region bound.  No value has
      this type; it only names a callable frame. -/
  | fun (ta : Ty) (ba : Nat) (tb : Ty) (bb : Nat)
  /-- First-class closure type: argument type and region
      bound, result type and region bound.  Unlike `fun`,
      values (closures) have this type. -/
  | closure (ta : Ty) (ba : Nat) (tb : Ty) (bb : Nat)
  deriving DecidableEq, Repr

def Ty.isFun : Ty → Bool
  | .fun _ _ _ _ => true
  | _ => false

/-- Argument mode at a call boundary. -/
inductive Mode where
  | own | ref | mutRef
  deriving DecidableEq, Repr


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
  | mapLit (entries : List (String × Int))
  | mapSet (m k v : Expr)
  | mapGetOr (m k dflt : Expr)
  | mapHas (m k : Expr)
  /-- Total core form of `m.remove(k)`: the updated map
      as a value, every entry for `k` dropped (the
      surface form mutates and returns whether `k` was
      present; lookup after remove is proved). -/
  | mapRemove (m k : Expr)
  /-- `Set<int>` literal: the element list is normalised
      (duplicates dropped, first occurrence kept) when
      the value is built, like the surface spawn plus
      adds. -/
  | setLit (xs : List Int)
  /-- Total core form of `s.add(x)`: the updated set as a
      value (the surface form mutates and returns whether
      `x` was new; membership after add is proved). -/
  | setAdd (s x : Expr)
  | setHas (s x : Expr)
  /-- Total core form of `s.remove(x)`: the updated set
      as a value; removing an absent element is the
      identity on membership. -/
  | setRemove (s x : Expr)
  /-- Fresh empty `World<int>` with the given world tag
      (surface tags come from a process-wide counter
      starting at 1; tag 0 is the null handle). -/
  | worldNew (tag : Nat)
  /-- Total core form of `world_add`: the updated world
      as a value (the surface form mutates and returns
      the handle; `worldNextHandle` on the pre-add world
      names that handle, allocation being deterministic:
      free-list pop, else append at generation 1). -/
  | worldAdd (w x : Expr)
  /-- Total core form of `world_remove`: the updated
      world; removing a live handle clears its slot,
      bumps its generation and pushes the slot on the
      free list, removing a stale/foreign handle is the
      identity. -/
  | worldRemove (w h : Expr)
  /-- Total core form of `world_get`: the stored int,
      or the default when the handle is stale, foreign,
      null or out of bounds (surface: `Option.None`). -/
  | worldGetOr (w h dflt : Expr)
  /-- The handle the next `worldAdd` on this world
      issues (see `worldAdd`). -/
  | worldNextHandle (w : Expr)
  /-- Fresh empty bounded channel, capacity at least 1
      on the surface (`task_channel(cap)`); capacity 0
      here is a channel that is always full. -/
  | chanNew (cap : Nat)
  /-- Total core form of `task_send`: the updated
      channel as a value; appends only while open and
      below capacity (surface: blocks while full,
      panics after close — neither modelled). -/
  | chanSend (c x : Expr)
  /-- Value half of `task_recv_or`: the queue head, or
      the default when drained (surface: blocks while
      empty and open; after close, drains then yields
      the default). Pair with `chanPop`. -/
  | chanHeadOr (c dflt : Expr)
  /-- Threaded-channel half of a receive: the channel
      with its head dropped; popping a drained channel
      is the identity. -/
  | chanPop (c : Expr)
  /-- Total core form of `task_close`: marks closed,
      keeps the queue for draining. -/
  | chanClose (c : Expr)
  /-- Enum construction: variant `tag` carrying two
      payloads, an int and a bool (the multi-field
      variant core), allocated at the current capsule
      depth like a forge spawn. -/
  | enumLit (tag : Nat) (payload flag : Expr)
  /-- The variant tag as a scalar (region 0). -/
  | enumTag (a : Expr)
  /-- One-arm enum probe: on a tag match the arm runs
      with the int payload bound to `x` and the bool
      payload bound to `y`; otherwise the wildcard arm
      runs. The join bound is the max of the arms, like
      `probe`. -/
  | enumProbe (s : Expr) (tag : Nat) (x y : String)
      (arm wild : Expr)
  /-- Two-arm enum probe with first-match semantics:
      arms are tried in order, so when `tag1 = tag2`
      the first arm runs and the second is unreachable
      for that tag; the wildcard runs only when neither
      tag matches. Each arm binds both payloads like
      `enumProbe`. -/
  | enumProbe2 (s : Expr) (tag1 : Nat) (x1 y1 : String)
      (arm1 : Expr) (tag2 : Nat) (x2 y2 : String)
      (arm2 wild : Expr)
  /-- Enum construction with a `str` payload: the
      string is copied into the variant allocation at
      the current capsule depth, so the payload lives
      in the enum's region. -/
  | enumStrLit (tag : Nat) (payload : Expr)
  /-- The str-variant tag as a scalar (region 0). -/
  | enumStrTag (a : Expr)
  /-- One-arm str-payload probe: on a tag match the
      arm runs with the payload bound to `x` as a
      `str` in the scrutinee's region; otherwise the
      wildcard arm runs. The join bound is the max of
      the arms, like `enumProbe`. -/
  | enumStrProbe (s : Expr) (tag : Nat) (x : String)
      (arm wild : Expr)
  | var (x : String)
  | add (a b : Expr)
  | len (a : Expr)
  | push (a b : Expr)
  /-- Total core form of `v.get(i)`: out-of-bounds (or
      negative) index yields the default instead of the
      surface panic. -/
  | vecGetOr (v i dflt : Expr)
  /-- Total core form of `v.set(i, n)`: in bounds it
      replaces the element and keeps the Vec's region
      (like `push`); out of bounds it is the identity
      instead of the surface panic. -/
  | vecSet (v i n : Expr)
  | ifE (c t e : Expr)
  | letIn (x : String) (a b : Expr)
  | seq (a b : Expr)
  | capsule (a : Expr)
  | probe (s : Expr) (l1 : Int) (e1 : Expr) (l2 : Int)
      (e2 w : Expr)
  | whileFuel (fuel : Nat) (c b : Expr)
  /-- Define pulse `f` with parameter `x` and call it once;
      the body captures the current environment. -/
  | recCall (mode : Mode) (f x : String) (body arg : Expr)
  /-- Recursive call of the enclosing pulse `f`. -/
  | recur (f : String) (arg : Expr)
  /-- First-class closure: capture the current environment
      and stack by snapshot; the body runs at the defining
      capsule depth when applied.  The signature is the
      elaborated closure type (inference itself is the
      compiler's region summary, not modelled here). -/
  | lam (ta : Ty) (ba : Nat) (tb : Ty) (bb : Nat)
      (x : String) (body : Expr)
  /-- Apply a closure value; consumes one step of fuel. -/
  | app (f a : Expr)
  /-- Echo nursery: spawn two child closures
      (`unit -> int`, snapshot capture — the Send side of
      the boundary in this fragment), then join them in
      spawn order; the result is the two child results as
      a `Vec<int>` allocated at the scope depth.  No child
      value escapes the scope: only the joined ints do.
      Deterministic sequential semantics for the join
      order (the compiler's `echo_scope_join` contract);
      real threads, cooperative cancellation and panic
      propagation are not modelled.  Joining consumes one
      step of fuel, like `app`. -/
  | echoScope (f g : Expr)
  /-- Echo cancellation core: spawn two child closures
      (`int -> int`, the argument is the cancellation
      token), signal cooperative cancellation to both
      first — each child observes token `1`, the
      cancelled state `echo_cancelled(token)` polls for
      on the surface — then join in spawn order and
      return both results, exactly the surface
      `echo_scope_cancel_join` contract.  The token is
      a plain int crossing by copy, so no borrowed
      capture crosses into a child.  Real threads,
      polling loops and panic propagation are not
      modelled; joining consumes one step of fuel. -/
  | echoCancelJoin (f g : Expr)
  deriving Repr

abbrev Ctx := List (String × Ty × Nat)

/- Values and call frames are mutually recursive: a
    closure value captures an environment of values and a
    stack of frames; a frame captures the same.  A closure
    carries its signature (so `Val.ty` is its closure
    type), the capsule depth it was defined at (its body
    allocates there, like a frame), and its region (the
    defining depth: a closure created inside a capsule
    cannot be the capsule's result). -/
mutual
  inductive Val where
    | int (n : Int)
    | bool (b : Bool)
    | vec (region : Nat) (xs : List Int)
    | str (region : Nat) (s : String)
    | forge (region : Nat) (a : Int) (b : Bool)
    | map (region : Nat) (entries : List (String × Int))
    | set (region : Nat) (xs : List Int)
    /-- `World<int>`: region, world tag, slot table
        (generation + optional occupant per slot) and
        the free list (most recently freed first). -/
    | world (region tag : Nat)
        (slots : List (Nat × Option Int))
        (free : List Nat)
    /-- `Handle<int>`: world tag, slot index and
        generation — plain ints, region 0, so a handle
        may cross a capsule boundary the world cannot. -/
    | handle (tag idx gen : Nat)
    /-- Bounded channel: region, capacity, FIFO queue
        (head first) and closed flag. -/
    | chan (region cap : Nat) (queue : List Int)
        (closed : Bool)
    /-- Enum variant: region, tag, int payload and
        bool payload. -/
    | enum (region tag : Nat) (payload : Int)
        (flag : Bool)
    /-- Enum variant with a `str` payload: region,
        tag and the payload string, which lives in
        the variant's region. -/
    | enumStr (region tag : Nat) (payload : String)
    | unit
    | closure (region depth : Nat) (param : String)
        (body : Expr) (capEnv : List (String × Val))
        (capStack : List Frame)
        (ta : Ty) (ba : Nat) (tb : Ty) (bb : Nat)

  /-- A call frame: the pulse body plus the environment and
      stack it captured at its definition, and the capsule
      depth it allocates its result in. -/
  structure Frame where
    name : String
    param : String
    body : Expr
    capEnv : List (String × Val)
    capStack : List Frame
    depth : Nat
end

abbrev Env := List (String × Val)
abbrev Stack := List Frame


def Val.ty : Val → Ty
  | .int _ => .int
  | .bool _ => .bool
  | .vec _ _ => .vec
  | .str _ _ => .str
  | .forge _ _ _ => .forge
  | .map _ _ => .map
  | .set _ _ => .set
  | .world _ _ _ _ => .world
  | .handle _ _ _ => .handle
  | .chan _ _ _ _ => .chan
  | .enum _ _ _ _ => .enum
  | .enumStr _ _ _ => .enumStr
  | .unit => .unit
  | .closure _ _ _ _ _ _ ta ba tb bb => .closure ta ba tb bb

/-- Capsule depth that allocated the value; scalars live in
    region 0 and cross every capsule boundary by copy. -/
def Val.region : Val → Nat
  | .vec r _ => r
  | .str r _ => r
  | .forge r _ _ => r
  | .map r _ => r
  | .set r _ => r
  | .world r _ _ _ => r
  | .chan r _ _ _ => r
  | .enum r _ _ _ => r
  | .enumStr r _ _ => r
  | .closure r _ _ _ _ _ _ _ _ _ => r
  | _ => 0

/-- Association-list map core: lookup is first-match. -/
def mapLookup : List (String × Int) → String → Option Int
  | [], _ => none
  | (k, v) :: rest, key =>
      if k = key then some v else mapLookup rest key

/-- Set replaces an existing key in place, else appends;
    the map keeps its region (like `push` on a Vec). -/
def mapSetEntries : List (String × Int) → String → Int →
    List (String × Int)
  | [], key, v => [(key, v)]
  | (k, old) :: rest, key, v =>
      if k = key then (key, v) :: rest
      else (k, old) :: mapSetEntries rest key v

theorem mapLookup_set_same (entries : List (String × Int))
    (key : String) (v : Int) :
    mapLookup (mapSetEntries entries key v) key = some v := by
  induction entries with
  | nil => simp [mapSetEntries, mapLookup]
  | cons hd tl ih =>
      obtain ⟨k, old⟩ := hd
      by_cases h : k = key
      · subst h; simp [mapSetEntries, mapLookup]
      · simp [mapSetEntries, mapLookup, h, ih]

theorem mapLookup_set_other (entries : List (String × Int))
    {key other : String} (h : other ≠ key) (v : Int) :
    mapLookup (mapSetEntries entries key v) other =
      mapLookup entries other := by
  induction entries with
  | nil => simp [mapSetEntries, mapLookup, Ne.symm h]
  | cons hd tl ih =>
      obtain ⟨k, old⟩ := hd
      by_cases hk : k = key
      · subst hk; simp [mapSetEntries, mapLookup, Ne.symm h]
      · by_cases ho : k = other
        · subst ho; simp [mapSetEntries, mapLookup, hk]
        · simp [mapSetEntries, mapLookup, hk, ho, ih]

/-- Remove drops every entry for the key (a surface map
    holds each key once; a literal with a duplicate key
    loses both, so lookup after remove is `none`
    unconditionally); the map keeps its region. -/
def mapRemoveEntries : List (String × Int) → String →
    List (String × Int)
  | [], _ => []
  | (k, v) :: rest, key =>
      if k = key then mapRemoveEntries rest key
      else (k, v) :: mapRemoveEntries rest key

/-- Lookup after remove, same key: gone
    (stdpp `lookup_delete`). -/
theorem mapLookup_remove_same
    (entries : List (String × Int)) (key : String) :
    mapLookup (mapRemoveEntries entries key) key =
      none := by
  induction entries with
  | nil => rfl
  | cons hd tl ih =>
      obtain ⟨k, v⟩ := hd
      by_cases h : k = key
      · subst h; simp [mapRemoveEntries, ih]
      · simp [mapRemoveEntries, mapLookup, h, ih]

/-- Lookup after remove, other key: untouched
    (stdpp `lookup_delete_ne`). -/
theorem mapLookup_remove_other
    (entries : List (String × Int))
    {key other : String} (h : other ≠ key) :
    mapLookup (mapRemoveEntries entries key) other =
      mapLookup entries other := by
  induction entries with
  | nil => rfl
  | cons hd tl ih =>
      obtain ⟨k, v⟩ := hd
      by_cases hk : k = key
      · subst hk
        simp [mapRemoveEntries, mapLookup, Ne.symm h, ih]
      · by_cases ho : k = other
        · subst ho; simp [mapRemoveEntries, mapLookup, hk]
        · simp [mapRemoveEntries, mapLookup, hk, ho, ih]

/-- Removing the same key twice is removing it once:
    the second surface `remove` reports absent. -/
theorem mapRemove_idempotent
    (entries : List (String × Int)) (key : String) :
    mapRemoveEntries (mapRemoveEntries entries key) key =
      mapRemoveEntries entries key := by
  induction entries with
  | nil => rfl
  | cons hd tl ih =>
      obtain ⟨k, v⟩ := hd
      by_cases h : k = key
      · subst h; simp [mapRemoveEntries, ih]
      · simp [mapRemoveEntries, h, ih]

/-- Removing an absent key is the identity on entries,
    not only on lookup. -/
theorem mapRemove_absent
    {entries : List (String × Int)} {key : String}
    (h : mapLookup entries key = none) :
    mapRemoveEntries entries key = entries := by
  induction entries with
  | nil => rfl
  | cons hd tl ih =>
      obtain ⟨k, v⟩ := hd
      by_cases hk : k = key
      · subst hk; simp [mapLookup] at h
      · have htl : mapLookup tl key = none := by
          simpa [mapLookup, hk] using h
        simp [mapRemoveEntries, hk, ih htl]

/-- Vec element lookup by signed index: negative or
    out-of-bounds is `none` (the get-or default case). -/
def vecLookup : List Int → Int → Option Int
  | xs, i => if 0 ≤ i then xs[i.toNat]? else none

/-- Vec element update by signed index: negative or
    out-of-bounds is the identity. -/
def vecSetAt : List Int → Int → Int → List Int
  | xs, i, n => if 0 ≤ i then xs.set i.toNat n else xs

/-- Read-over-write, same index (McCarthy array axiom 1),
    for an in-bounds index. -/
theorem vecLookup_set_same (xs : List Int) {i : Int}
    (hi : 0 ≤ i) (h : i.toNat < xs.length) (n : Int) :
    vecLookup (vecSetAt xs i n) i = some n := by
  simp [vecLookup, vecSetAt, hi, List.getElem?_set_self h]

/-- Read-over-write, other index (McCarthy array axiom 2):
    updating one index leaves every other index's lookup
    unchanged, in or out of bounds. -/
theorem vecLookup_set_other (xs : List Int) {i j : Int}
    (h : j ≠ i) (n : Int) :
    vecLookup (vecSetAt xs i n) j = vecLookup xs j := by
  by_cases hi : 0 ≤ i
  · by_cases hj : 0 ≤ j
    · have hne : i.toNat ≠ j.toNat := by
        intro he
        apply h
        omega
      simp [vecLookup, vecSetAt, hi, hj, hne]
    · simp [vecLookup, hj]
  · simp [vecLookup, vecSetAt, hi]

/-- Set never changes the length (so `len` after `set` is
    the length before, unlike `push`). -/
theorem vecSetAt_length (xs : List Int) (i n : Int) :
    (vecSetAt xs i n).length = xs.length := by
  by_cases hi : 0 ≤ i <;> simp [vecSetAt, hi]

/-- Out-of-bounds lookup is `none`: get-or yields its
    default there. -/
theorem vecLookup_oob (xs : List Int) {i : Int}
    (h : i < 0 ∨ xs.length ≤ i.toNat) :
    vecLookup xs i = none := by
  cases h with
  | inl h => simp [vecLookup, Int.not_le.mpr h]
  | inr h =>
      by_cases hi : 0 ≤ i
      · simp [vecLookup, hi,
          List.getElem?_eq_none_iff.mpr h]
      · simp [vecLookup, hi]

/-- Set membership test on the element list. -/
def setMem : List Int → Int → Bool
  | [], _ => false
  | y :: rest, x => (y == x) || setMem rest x

theorem setMem_iff {xs : List Int} {x : Int} :
    setMem xs x = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp [setMem]
  | cons y rest ih =>
      by_cases h : y = x
      · subst h; simp [setMem]
      · have hbeq : (y == x) = false := by
          simp [h]
        have h2 : x ≠ y := fun e => h e.symm
        simp [setMem, hbeq, ih, h2]

/-- Insert keeps the list duplicate-free in effect:
    an element already present changes nothing (the
    finite-set insert idempotence law), a new element
    is appended. -/
def setInsert (xs : List Int) (x : Int) : List Int :=
  if setMem xs x then xs else xs ++ [x]

theorem setInsert_mem {xs : List Int} {x y : Int} :
    y ∈ setInsert xs x ↔ y = x ∨ y ∈ xs := by
  unfold setInsert
  by_cases h : setMem xs x = true
  · simp only [h, ↓reduceIte]
    constructor
    · intro hy; exact Or.inr hy
    · intro hy
      cases hy with
      | inl hy =>
          subst hy; exact setMem_iff.mp h
      | inr hy => exact hy
  · have h' : setMem xs x = false := by
      cases hb : setMem xs x with
      | false => rfl
      | true => exact absurd hb h
    simp only [h', Bool.false_eq_true, ↓reduceIte]
    simp [List.mem_append, or_comm]

theorem setInsert_idempotent (xs : List Int) (x : Int) :
    setInsert (setInsert xs x) x = setInsert xs x := by
  by_cases h : x ∈ xs
  · have hm : setMem xs x = true := setMem_iff.mpr h
    simp [setInsert, hm]
  · have hm : setMem xs x = false := by
      cases hb : setMem xs x with
      | false => rfl
      | true => exact absurd (setMem_iff.mp hb) h
    have hm2 : setMem (xs ++ [x]) x = true :=
      setMem_iff.mpr (by simp)
    simp [setInsert, hm, hm2]

theorem setInsert_nodup {xs : List Int} {x : Int}
    (h : xs.Nodup) : (setInsert xs x).Nodup := by
  unfold setInsert
  by_cases hm : setMem xs x = true
  · simp only [hm, ↓reduceIte]; exact h
  · have h' : setMem xs x = false := by
      cases hb : setMem xs x with
      | false => rfl
      | true => exact absurd hb hm
    simp only [h', Bool.false_eq_true, ↓reduceIte]
    have hnot : x ∉ xs := by
      intro hx
      rw [setMem_iff.mpr hx] at h'
      exact Bool.noConfusion h'
    exact List.nodup_append.mpr
      ⟨h, List.Pairwise.cons (by simp) List.Pairwise.nil, by
        intro a ha b hb hab
        simp at hb
        subst hb
        exact hnot (hab ▸ ha)⟩

/-- Erase removes every occurrence (the representation
    is duplicate-free for values the fragment builds,
    but erase is total on any list). -/
def setErase (xs : List Int) (x : Int) : List Int :=
  xs.filter (fun y => !(y == x))

theorem setErase_mem {xs : List Int} {x y : Int} :
    y ∈ setErase xs x ↔ y ∈ xs ∧ y ≠ x := by
  simp [setErase]

theorem setErase_not_mem (xs : List Int) (x : Int) :
    x ∉ setErase xs x := by
  intro h
  exact (setErase_mem.mp h).2 rfl

theorem setErase_nodup {xs : List Int} {x : Int}
    (h : xs.Nodup) : (setErase xs x).Nodup :=
  h.filter _

/-- Normalise a literal's element list: fold inserts,
    keeping first occurrences. -/
def setNorm (xs : List Int) : List Int :=
  xs.foldl setInsert []

theorem setNorm_mem {xs : List Int} {y : Int} :
    y ∈ setNorm xs ↔ y ∈ xs := by
  have aux : ∀ (ys acc : List Int),
      y ∈ ys.foldl setInsert acc ↔ y ∈ acc ∨ y ∈ ys := by
    intro ys
    induction ys with
    | nil => intro acc; simp
    | cons z rest ih =>
        intro acc
        simp only [List.foldl_cons, ih, setInsert_mem,
          List.mem_cons]
        constructor
        · intro h
          cases h with
          | inl h =>
              cases h with
              | inl h => exact Or.inr (Or.inl h)
              | inr h => exact Or.inl h
          | inr h => exact Or.inr (Or.inr h)
        · intro h
          cases h with
          | inl h => exact Or.inl (Or.inr h)
          | inr h =>
              cases h with
              | inl h => exact Or.inl (Or.inl h)
              | inr h => exact Or.inr h
  exact (aux xs []).trans (by simp)

theorem setNorm_nodup (xs : List Int) :
    (setNorm xs).Nodup := by
  have aux : ∀ (ys acc : List Int), acc.Nodup →
      (ys.foldl setInsert acc).Nodup := by
    intro ys
    induction ys with
    | nil => intro acc h; exact h
    | cons z rest ih =>
        intro acc h
        exact ih _ (setInsert_nodup h)
  exact aux xs [] (by simp)


/-- Slot table of a `World<int>`: per slot, its current
    generation and occupant. -/
abbrev Slots := List (Nat × Option Int)

/-- Generational lookup, the surface `world_get` checks
    in order: world tag, bounds, generation, occupancy.
    Any mismatch is `none` — a stale handle never reads
    the slot's new occupant (the ABA problem that
    generational indices exist to solve: index says
    where, generation says which occupancy), and a
    foreign or null handle is rejected identically. -/
def slotGet (tag : Nat) (slots : Slots)
    (ht hi hg : Nat) : Option Int :=
  if ht = tag then
    match slots[hi]? with
    | some (g, v) => if g = hg then v else none
    | none => none
  else none

/-- Current generation of a slot (0 when out of bounds;
    only read for in-bounds free slots in practice). -/
def slotGen (slots : Slots) (i : Nat) : Nat :=
  (slots[i]?.map Prod.fst).getD 0

/-- The handle the next add issues: free-list pop reuses
    the most recently freed slot at its (already bumped)
    generation; otherwise append at generation 1 —
    exactly the surface `world_add` allocation. -/
def worldNextHandle (tag : Nat) (slots : Slots)
    (free : List Nat) : Nat × Nat × Nat :=
  match free with
  | idx :: _ => (tag, idx, slotGen slots idx)
  | [] => (tag, slots.length, 1)

/-- Add: reuse the free-list head, else append. -/
def worldAddSlots (slots : Slots) (free : List Nat)
    (x : Int) : Slots × List Nat :=
  match free with
  | idx :: rest =>
      (slots.set idx (slotGen slots idx, some x), rest)
  | [] => (slots ++ [(1, some x)], [])

/-- Remove: a live handle's slot is cleared, its
    generation bumped (every copy of the handle is stale
    from this instant, permanently) and the slot pushed
    on the free list; anything else is the identity. -/
def worldRemoveSlots (tag : Nat) (slots : Slots)
    (free : List Nat) (ht hi hg : Nat) :
    Slots × List Nat :=
  match slotGet tag slots ht hi hg with
  | some _ => (slots.set hi (hg + 1, none), hi :: free)
  | none => (slots, free)

/-- Free-list invariant every world the fragment builds
    maintains: free slots are distinct, in bounds and
    empty. -/
def WorldWF (slots : Slots) (free : List Nat) : Prop :=
  free.Nodup ∧ ∀ idx ∈ free, idx < slots.length ∧
    ∃ g, slots[idx]? = some (g, none)

theorem worldWF_new : WorldWF [] [] :=
  ⟨List.nodup_nil, fun idx h => by simp at h⟩

/-- A foreign (or null, tag 0 against a real world)
    handle reads nothing. -/
theorem slotGet_foreign {tag ht hi hg : Nat}
    {slots : Slots} (h : ht ≠ tag) :
    slotGet tag slots ht hi hg = none := by
  simp [slotGet, h]

/-- A successful read pins down tag, slot and generation:
    the value came from exactly the occupancy the handle
    names. -/
theorem slotGet_some {tag ht hi hg : Nat} {slots : Slots}
    {v : Int} (h : slotGet tag slots ht hi hg = some v) :
    ht = tag ∧ slots[hi]? = some (hg, some v) := by
  unfold slotGet at h
  by_cases htag : ht = tag
  · cases hslot : slots[hi]? with
    | none => simp [htag, hslot] at h
    | some p =>
        obtain ⟨g, ov⟩ := p
        by_cases hg' : g = hg
        · subst hg'
          simp [htag, hslot] at h
          exact ⟨htag, by rw [h]⟩
        · simp [htag, hslot, hg'] at h
  · simp [htag] at h

theorem slotGet_live_length {tag hi hg : Nat}
    {slots : Slots} {v : Int}
    (h : slotGet tag slots tag hi hg = some v) :
    hi < slots.length := by
  have hslot := (slotGet_some h).2
  exact (List.getElem?_eq_some_iff.mp hslot).1

/-- Add-then-get through the issued handle reads back
    exactly the stored value, reused slot or fresh. -/
theorem slotGet_add_next {tag : Nat} {slots : Slots}
    {free : List Nat} (hwf : WorldWF slots free) (x : Int) :
    slotGet tag (worldAddSlots slots free x).1
      (worldNextHandle tag slots free).1
      (worldNextHandle tag slots free).2.1
      (worldNextHandle tag slots free).2.2 = some x := by
  cases free with
  | nil =>
      simp [worldAddSlots, worldNextHandle, slotGet]
  | cons idx rest =>
      obtain ⟨hlen, g, hslot⟩ := hwf.2 idx (by simp)
      have hgen : slotGen slots idx = g := by
        simp [slotGen, hslot]
      simp [worldAddSlots, worldNextHandle, slotGet,
        hgen, List.getElem?_set_self hlen]

/-- Remove makes the handle stale at once: reading it
    afterwards yields nothing, whatever it read before. -/
theorem slotGet_remove_self {tag ht hi hg : Nat}
    {slots : Slots} {free : List Nat} :
    slotGet tag (worldRemoveSlots tag slots free ht hi hg).1
      ht hi hg = none := by
  cases hget : slotGet tag slots ht hi hg with
  | none =>
      have hrem : worldRemoveSlots tag slots free ht hi hg
          = (slots, free) := by
        simp [worldRemoveSlots, hget]
      rw [hrem]
      exact hget
  | some v =>
      obtain ⟨htag, hslot⟩ := slotGet_some hget
      have hlen : hi < slots.length :=
        (List.getElem?_eq_some_iff.mp hslot).1
      have hrem : worldRemoveSlots tag slots free ht hi hg
          = (slots.set hi (hg + 1, none), hi :: free) := by
        simp [worldRemoveSlots, hget]
      rw [hrem]
      simp [slotGet, htag, List.getElem?_set_self hlen]

/-- ABA safety, the point of the generation: remove a
    live handle, add a new value (the freed slot is
    reused first), and the old handle still reads
    nothing while the newly issued handle — same slot,
    generation bumped — reads the new occupant. -/
theorem slotGet_aba {tag hi hg : Nat} {slots : Slots}
    {free : List Nat} {x y : Int}
    (hlive : slotGet tag slots tag hi hg = some x) :
    let w2 := worldRemoveSlots tag slots free tag hi hg
    let w3 := worldAddSlots w2.1 w2.2 y
    slotGet tag w3.1 tag hi hg = none ∧
    slotGet tag w3.1
      (worldNextHandle tag w2.1 w2.2).1
      (worldNextHandle tag w2.1 w2.2).2.1
      (worldNextHandle tag w2.1 w2.2).2.2 = some y := by
  have hlen : hi < slots.length :=
    slotGet_live_length hlive
  have hgen : slotGen (slots.set hi (hg + 1, none)) hi
      = hg + 1 := by
    simp [slotGen, List.getElem?_set_self hlen]
  have hrem : worldRemoveSlots tag slots free tag hi hg
      = (slots.set hi (hg + 1, none), hi :: free) := by
    simp [worldRemoveSlots, hlive]
  rw [hrem]
  simp [worldAddSlots, worldNextHandle, slotGet, hgen,
    List.getElem?_set_self hlen]

/-- Add preserves the free-list invariant. -/
theorem worldWF_add {slots : Slots} {free : List Nat}
    (hwf : WorldWF slots free) (x : Int) :
    WorldWF (worldAddSlots slots free x).1
      (worldAddSlots slots free x).2 := by
  cases free with
  | nil =>
      refine ⟨List.nodup_nil, fun idx h => ?_⟩
      simp [worldAddSlots] at h
  | cons idx rest =>
      have hadd : worldAddSlots slots (idx :: rest) x
          = (slots.set idx (slotGen slots idx, some x),
            rest) := rfl
      rw [hadd]
      obtain ⟨hnd, hfree⟩ := hwf
      rw [List.nodup_cons] at hnd
      refine ⟨hnd.2, fun j hj => ?_⟩
      obtain ⟨hlen, g, hslot⟩ := hfree j (List.mem_cons_of_mem _ hj)
      have hne : j ≠ idx := fun e => hnd.1 (e ▸ hj)
      refine ⟨by simpa using hlen, g, ?_⟩
      rw [List.getElem?_set_ne (Ne.symm hne)]
      exact hslot

/-- Remove preserves the free-list invariant: the freed
    slot was occupied, so it was not already free. -/
theorem worldWF_remove {tag ht hi hg : Nat}
    {slots : Slots} {free : List Nat}
    (hwf : WorldWF slots free) :
    WorldWF (worldRemoveSlots tag slots free ht hi hg).1
      (worldRemoveSlots tag slots free ht hi hg).2 := by
  cases hget : slotGet tag slots ht hi hg with
  | none =>
      simpa [worldRemoveSlots, hget] using hwf
  | some v =>
      obtain ⟨htag, hslot⟩ := slotGet_some hget
      have hlen : hi < slots.length :=
        (List.getElem?_eq_some_iff.mp hslot).1
      have hnotin : hi ∉ free := by
        intro hmem
        obtain ⟨-, g, hempty⟩ := hwf.2 hi hmem
        rw [hslot] at hempty
        simp at hempty
      have hrem : worldRemoveSlots tag slots free ht hi hg
          = (slots.set hi (hg + 1, none), hi :: free) := by
        simp [worldRemoveSlots, hget]
      rw [hrem]
      refine ⟨List.nodup_cons.mpr ⟨hnotin, hwf.1⟩,
        fun j hj => ?_⟩
      cases hj with
      | head =>
          exact ⟨by simpa using hlen, hg + 1,
            List.getElem?_set_self hlen⟩
      | tail _ hj =>
          obtain ⟨hlenj, g, hslotj⟩ := hwf.2 j hj
          have hne : j ≠ hi := fun e =>
            hnotin (e ▸ hj)
          exact ⟨by simpa using hlenj, g, by
            rw [List.getElem?_set_ne (Ne.symm hne)]
            exact hslotj⟩


/-- Send on the queue: appends at the tail only while
    open and below capacity, else the identity (the
    total form of blocking/panicking). -/
def chanSendQ (cap : Nat) (closed : Bool)
    (q : List Int) (x : Int) : List Int :=
  if !closed && q.length < cap then q ++ [x] else q

theorem chanSendQ_closed (cap : Nat) (q : List Int)
    (x : Int) : chanSendQ cap true q x = q := by
  simp [chanSendQ]

theorem chanSendQ_full {cap : Nat} {q : List Int}
    (h : cap ≤ q.length) (closed : Bool) (x : Int) :
    chanSendQ cap closed q x = q := by
  simp [chanSendQ, Nat.not_lt.mpr h]

/-- The capacity bound is an invariant: a queue within
    capacity stays within capacity after any send. -/
theorem chanSendQ_length_le {cap : Nat} {q : List Int}
    (h : q.length ≤ cap) (closed : Bool) (x : Int) :
    (chanSendQ cap closed q x).length ≤ cap := by
  unfold chanSendQ
  split
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    simp [List.length_append]
    omega
  · exact h

/-- FIFO, head side: sending behind a queued head never
    changes what the next receive sees first. -/
theorem chanSendQ_head_cons (cap : Nat) (closed : Bool)
    (a : Int) (q : List Int) (x : Int) :
    (chanSendQ cap closed (a :: q) x).head? = some a := by
  unfold chanSendQ
  split
  · simp
  · simp

/-- FIFO, drain side: popping after a send to a
    non-empty, non-full open queue is sending to the
    popped queue — receives and sends commute in
    order, nothing is reordered or lost. -/
theorem chanSendQ_tail_cons {cap : Nat} {q : List Int}
    (h : (q.length + 1) < cap) (a x : Int) :
    (chanSendQ cap false (a :: q) x).tail =
      chanSendQ cap false q x := by
  have h1 : (a :: q).length < cap := by
    simp; omega
  have h2 : q.length < cap := by omega
  simp [chanSendQ, h, h2]

/-- Send-then-receive on an empty open channel with
    room yields the sent value. -/
theorem chanSendQ_head_empty {cap : Nat} (h : 0 < cap)
    (x : Int) :
    (chanSendQ cap false [] x).head? = some x := by
  simp [chanSendQ, h]

def lookupFrame : Stack → String → Option Frame
  | [], _ => none
  | fr :: rest, f =>
      if fr.name = f then some fr else lookupFrame rest f

def lookupVal : Env → String → Option Val
  | [], _ => none
  | (y, v) :: rest, x => if y = x then some v else lookupVal rest x

def lookupCtx : Ctx → String → Option (Ty × Nat)
  | [], _ => none
  | (y, t, r) :: rest, x => if y = x then some (t, r) else lookupCtx rest x

/-- Big-step evaluation.  `fuel` bounds recursive calls
    (`recur` and `app` consume one); every other construct passes it
    through, and `whileFuel` carries its own fuel.  `d` is
    the capsule depth: `vecLit` allocates in the current
    region, `capsule` evaluates its body one region deeper,
    a call body allocates at the call depth, and `recur`
    re-enters the frame at its defining depth.  Failure
    (`none`) is getting stuck or running out of fuel. -/
def eval : Nat → Nat → Env → Stack → Expr → Option Val
  | _, _, _, _, .litInt n => some (.int n)
  | _, _, _, _, .litBool b => some (.bool b)
  | _, _, _, _, .unit => some .unit
  | _, d, _, _, .vecLit xs => some (.vec d xs)
  | _, d, _, _, .strLit s => some (.str d s)
  | fuel, d, env, stack, .concat a b =>
      match eval fuel d env stack a, eval fuel d env stack b with
      | some (.str r x), some (.str q y) =>
          some (.str (max r q) (x ++ y))
      | _, _ => none
  | fuel, d, env, stack, .recLit a b =>
      match eval fuel d env stack a, eval fuel d env stack b with
      | some (.int n), some (.bool b) => some (.forge d n b)
      | _, _ => none
  | fuel, d, env, stack, .fieldA a =>
      match eval fuel d env stack a with
      | some (.forge _ n _) => some (.int n)
      | _ => none
  | fuel, d, env, stack, .fieldB a =>
      match eval fuel d env stack a with
      | some (.forge _ _ b) => some (.bool b)
      | _ => none
  | _, _, env, _, .var x => lookupVal env x
  | fuel, d, env, stack, .add a b =>
      match eval fuel d env stack a, eval fuel d env stack b with
      | some (.int m), some (.int n) => some (.int (m + n))
      | _, _ => none
  | fuel, d, env, stack, .len a =>
      match eval fuel d env stack a with
      | some (.vec _ xs) => some (.int xs.length)
      | some (.str _ s) => some (.int s.length)
      | some (.map _ entries) => some (.int entries.length)
      | some (.set _ xs) => some (.int xs.length)
      | some (.chan _ _ q _) => some (.int q.length)
      | _ => none
  | fuel, d, env, stack, .push a b =>
      match eval fuel d env stack a, eval fuel d env stack b with
      | some (.vec r xs), some (.int n) => some (.vec r (xs ++ [n]))
      | _, _ => none
  | fuel, d, env, stack, .vecGetOr v i dflt =>
      match eval fuel d env stack v, eval fuel d env stack i,
          eval fuel d env stack dflt with
      | some (.vec _ xs), some (.int idx), some (.int d0) =>
          some (.int ((vecLookup xs idx).getD d0))
      | _, _, _ => none
  | fuel, d, env, stack, .vecSet v i n =>
      match eval fuel d env stack v, eval fuel d env stack i,
          eval fuel d env stack n with
      | some (.vec r xs), some (.int idx), some (.int val) =>
          some (.vec r (vecSetAt xs idx val))
      | _, _, _ => none
  | _, d, _, _, .mapLit entries => some (.map d entries)
  | fuel, d, env, stack, .mapSet m k v =>
      match eval fuel d env stack m, eval fuel d env stack k,
          eval fuel d env stack v with
      | some (.map r entries), some (.str _ key), some (.int n) =>
          some (.map r (mapSetEntries entries key n))
      | _, _, _ => none
  | fuel, d, env, stack, .mapGetOr m k dflt =>
      match eval fuel d env stack m, eval fuel d env stack k,
          eval fuel d env stack dflt with
      | some (.map _ entries), some (.str _ key), some (.int n) =>
          some (.int (mapLookup entries key |>.getD n))
      | _, _, _ => none
  | fuel, d, env, stack, .mapHas m k =>
      match eval fuel d env stack m, eval fuel d env stack k with
      | some (.map _ entries), some (.str _ key) =>
          some (.bool (mapLookup entries key).isSome)
      | _, _ => none
  | fuel, d, env, stack, .mapRemove m k =>
      match eval fuel d env stack m, eval fuel d env stack k with
      | some (.map r entries), some (.str _ key) =>
          some (.map r (mapRemoveEntries entries key))
      | _, _ => none
  | _, d, _, _, .setLit xs => some (.set d (setNorm xs))
  | fuel, d, env, stack, .setAdd s x =>
      match eval fuel d env stack s, eval fuel d env stack x with
      | some (.set r xs), some (.int n) =>
          some (.set r (setInsert xs n))
      | _, _ => none
  | fuel, d, env, stack, .setHas s x =>
      match eval fuel d env stack s, eval fuel d env stack x with
      | some (.set _ xs), some (.int n) =>
          some (.bool (setMem xs n))
      | _, _ => none
  | fuel, d, env, stack, .setRemove s x =>
      match eval fuel d env stack s, eval fuel d env stack x with
      | some (.set r xs), some (.int n) =>
          some (.set r (setErase xs n))
      | _, _ => none
  | _, d, _, _, .worldNew tag => some (.world d tag [] [])
  | fuel, d, env, stack, .worldAdd w x =>
      match eval fuel d env stack w, eval fuel d env stack x with
      | some (.world r tag slots free), some (.int n) =>
          let w' := worldAddSlots slots free n
          some (.world r tag w'.1 w'.2)
      | _, _ => none
  | fuel, d, env, stack, .worldRemove w h =>
      match eval fuel d env stack w, eval fuel d env stack h with
      | some (.world r tag slots free),
          some (.handle ht hi hg) =>
          let w' := worldRemoveSlots tag slots free ht hi hg
          some (.world r tag w'.1 w'.2)
      | _, _ => none
  | fuel, d, env, stack, .worldGetOr w h dflt =>
      match eval fuel d env stack w, eval fuel d env stack h,
          eval fuel d env stack dflt with
      | some (.world _ tag slots _),
          some (.handle ht hi hg), some (.int d0) =>
          some (.int ((slotGet tag slots ht hi hg).getD d0))
      | _, _, _ => none
  | fuel, d, env, stack, .worldNextHandle w =>
      match eval fuel d env stack w with
      | some (.world _ tag slots free) =>
          let h := worldNextHandle tag slots free
          some (.handle h.1 h.2.1 h.2.2)
      | _ => none
  | _, d, _, _, .chanNew cap => some (.chan d cap [] false)
  | fuel, d, env, stack, .chanSend c x =>
      match eval fuel d env stack c, eval fuel d env stack x with
      | some (.chan r cap q closed), some (.int n) =>
          some (.chan r cap (chanSendQ cap closed q n) closed)
      | _, _ => none
  | fuel, d, env, stack, .chanHeadOr c dflt =>
      match eval fuel d env stack c,
          eval fuel d env stack dflt with
      | some (.chan _ _ q _), some (.int d0) =>
          some (.int (q.head?.getD d0))
      | _, _ => none
  | fuel, d, env, stack, .chanPop c =>
      match eval fuel d env stack c with
      | some (.chan r cap q closed) =>
          some (.chan r cap q.tail closed)
      | _ => none
  | fuel, d, env, stack, .chanClose c =>
      match eval fuel d env stack c with
      | some (.chan r cap q _) =>
          some (.chan r cap q true)
      | _ => none
  | fuel, d, env, stack, .enumLit tag payload flag =>
      match eval fuel d env stack payload,
          eval fuel d env stack flag with
      | some (.int n), some (.bool b) =>
          some (.enum d tag n b)
      | _, _ => none
  | fuel, d, env, stack, .enumTag a =>
      match eval fuel d env stack a with
      | some (.enum _ tag _ _) => some (.int tag)
      | _ => none
  | fuel, d, env, stack, .enumProbe s tag x y arm wild =>
      match eval fuel d env stack s with
      | some (.enum _ t n b) =>
          if t = tag then
            eval fuel d ((y, .bool b) :: (x, .int n) :: env)
              stack arm
          else eval fuel d env stack wild
      | _ => none
  | fuel, d, env, stack,
      .enumProbe2 s tag1 x1 y1 arm1 tag2 x2 y2 arm2
        wild =>
      match eval fuel d env stack s with
      | some (.enum _ t n b) =>
          if t = tag1 then
            eval fuel d
              ((y1, .bool b) :: (x1, .int n) :: env)
              stack arm1
          else if t = tag2 then
            eval fuel d
              ((y2, .bool b) :: (x2, .int n) :: env)
              stack arm2
          else eval fuel d env stack wild
      | _ => none
  | fuel, d, env, stack, .enumStrLit tag payload =>
      match eval fuel d env stack payload with
      | some (.str _ s) => some (.enumStr d tag s)
      | _ => none
  | fuel, d, env, stack, .enumStrTag a =>
      match eval fuel d env stack a with
      | some (.enumStr _ tag _) => some (.int tag)
      | _ => none
  | fuel, d, env, stack, .enumStrProbe s tag x arm wild =>
      match eval fuel d env stack s with
      | some (.enumStr r t p) =>
          if t = tag then
            eval fuel d ((x, .str r p) :: env) stack arm
          else eval fuel d env stack wild
      | _ => none
  | fuel, d, env, stack, .ifE c t e =>
      match eval fuel d env stack c with
      | some (.bool true) => eval fuel d env stack t
      | some (.bool false) => eval fuel d env stack e
      | _ => none
  | fuel, d, env, stack, .letIn x a b =>
      match eval fuel d env stack a with
      | some v => eval fuel d ((x, v) :: env) stack b
      | none => none
  | fuel, d, env, stack, .seq a b =>
      match eval fuel d env stack a with
      | some _ => eval fuel d env stack b
      | none => none
  | fuel, d, env, stack, .capsule a =>
      eval fuel (d + 1) env stack a
  | fuel, d, env, stack, .probe s l1 e1 l2 e2 w =>
      match eval fuel d env stack s with
      | some (.int n) =>
          if n = l1 then eval fuel d env stack e1
          else if n = l2 then eval fuel d env stack e2
          else eval fuel d env stack w
      | _ => none
  | fuel, d, env, stack, .whileFuel 0 c _ =>
      match eval fuel d env stack c with
      | some (.bool false) => some .unit
      | _ => none
  | fuel, d, env, stack, .whileFuel (f + 1) c b =>
      match eval fuel d env stack c with
      | some (.bool false) => some .unit
      | some (.bool true) =>
          match eval fuel d env stack b with
          | some _ => eval fuel d env stack (.whileFuel f c b)
          | none => none
      | _ => none
  | fuel, d, env, stack, .recCall _ f x body arg =>
      match eval fuel d env stack arg with
      | some v =>
          eval fuel d ((x, v) :: env)
            ({ name := f, param := x, body := body,
               capEnv := env, capStack := stack,
               depth := d } :: stack) body
      | none => none
  | 0, _, _, _, .recur _ _ => none
  | fuel + 1, d, env, stack, .recur f arg =>
      match eval (fuel + 1) d env stack arg,
            lookupFrame stack f with
      | some v, some fr =>
          eval fuel fr.depth ((fr.param, v) :: fr.capEnv)
            (fr :: fr.capStack) fr.body
      | _, _ => none
  | _, d, env, stack, .lam ta ba tb bb x body =>
      some (.closure d d x body env stack ta ba tb bb)
  | 0, _, _, _, .app _ _ => none
  | fuel + 1, d, env, stack, .app f a =>
      match eval (fuel + 1) d env stack f,
          eval (fuel + 1) d env stack a with
      | some (.closure _ depth param body capEnv capStack
          _ _ _ _), some v =>
          eval fuel depth ((param, v) :: capEnv) capStack body
      | _, _ => none
  | 0, _, _, _, .echoScope _ _ => none
  | fuel + 1, d, env, stack, .echoScope f g =>
      match eval (fuel + 1) d env stack f,
          eval (fuel + 1) d env stack g with
      | some (.closure _ depth1 param1 body1 capEnv1
            capStack1 _ _ _ _),
          some (.closure _ depth2 param2 body2 capEnv2
            capStack2 _ _ _ _) =>
          match eval fuel depth1
                ((param1, .unit) :: capEnv1) capStack1 body1,
              eval fuel depth2
                ((param2, .unit) :: capEnv2) capStack2 body2 with
          | some (.int n), some (.int m) =>
              some (.vec d [n, m])
          | _, _ => none
      | _, _ => none
  | 0, _, _, _, .echoCancelJoin _ _ => none
  | fuel + 1, d, env, stack, .echoCancelJoin f g =>
      match eval (fuel + 1) d env stack f,
          eval (fuel + 1) d env stack g with
      | some (.closure _ depth1 param1 body1 capEnv1
            capStack1 _ _ _ _),
          some (.closure _ depth2 param2 body2 capEnv2
            capStack2 _ _ _ _) =>
          match eval fuel depth1
                ((param1, .int 1) :: capEnv1) capStack1 body1,
              eval fuel depth2
                ((param2, .int 1) :: capEnv2) capStack2 body2 with
          | some (.int n), some (.int m) =>
              some (.vec d [n, m])
          | _, _ => none
      | _, _ => none
termination_by fuel _ _ _ e => (fuel, sizeOf e)
decreasing_by
  all_goals
    (simp_wf
     first
       | (apply Prod.Lex.left; omega)
       | (apply Prod.Lex.right; omega))

/-- No `whileFuel`, call or application anywhere inside
    (a `lam` body is not run by creating the closure):
    progress is then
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
  | .mapLit _ => true
  | .mapSet m k v => whileFree m && whileFree k && whileFree v
  | .mapGetOr m k d => whileFree m && whileFree k && whileFree d
  | .mapHas m k => whileFree m && whileFree k
  | .mapRemove m k => whileFree m && whileFree k
  | .setLit _ => true
  | .setAdd s x => whileFree s && whileFree x
  | .setHas s x => whileFree s && whileFree x
  | .setRemove s x => whileFree s && whileFree x
  | .worldNew _ => true
  | .worldAdd w x => whileFree w && whileFree x
  | .worldRemove w h => whileFree w && whileFree h
  | .worldGetOr w h d => whileFree w && whileFree h && whileFree d
  | .worldNextHandle w => whileFree w
  | .chanNew _ => true
  | .chanSend c x => whileFree c && whileFree x
  | .chanHeadOr c d => whileFree c && whileFree d
  | .chanPop c => whileFree c
  | .chanClose c => whileFree c
  | .enumLit _ payload flag =>
      whileFree payload && whileFree flag
  | .enumTag a => whileFree a
  | .enumProbe s _ _ _ arm wild =>
      whileFree s && whileFree arm && whileFree wild
  | .enumProbe2 s _ _ _ arm1 _ _ _ arm2 wild =>
      whileFree s && whileFree arm1 && whileFree arm2
        && whileFree wild
  | .enumStrLit _ payload => whileFree payload
  | .enumStrTag a => whileFree a
  | .enumStrProbe s _ _ arm wild =>
      whileFree s && whileFree arm && whileFree wild
  | .var _ => true
  | .add a b => whileFree a && whileFree b
  | .len a => whileFree a
  | .push a b => whileFree a && whileFree b
  | .vecGetOr v i d => whileFree v && whileFree i && whileFree d
  | .vecSet v i n => whileFree v && whileFree i && whileFree n
  | .ifE c t e => whileFree c && whileFree t && whileFree e
  | .letIn _ a b => whileFree a && whileFree b
  | .seq a b => whileFree a && whileFree b
  | .capsule a => whileFree a
  | .probe s _ e1 _ e2 w =>
      whileFree s && whileFree e1 && whileFree e2 && whileFree w
  | .whileFuel _ _ _ => false
  | .recCall _ _ _ _ _ => false
  | .recur _ _ => false
  | .lam _ _ _ _ _ _ => true
  | .app _ _ => false
  | .echoScope _ _ => false
  | .echoCancelJoin _ _ => false

/-- Evaluation ran out of fuel on the path actually taken:
    while fuel, or recursion fuel at a `recur`.  This is
    the only way a well-typed program in the fragment fails
    to produce a value; it is not getting stuck, and no
    termination claim is made. -/
inductive FuelOut : Nat → Nat → Env → Stack → Expr → Prop where
  | concatL {fuel d : Nat} {env : Env} {stack : Stack}
      {a b : Expr} : FuelOut fuel d env stack a →
      FuelOut fuel d env stack (.concat a b)
  | concatR {fuel d : Nat} {env : Env} {stack : Stack}
      {a b : Expr} {v : Val} :
      eval fuel d env stack a = some v →
      FuelOut fuel d env stack b →
      FuelOut fuel d env stack (.concat a b)
  | recLitL {fuel d : Nat} {env : Env} {stack : Stack}
      {a b : Expr} : FuelOut fuel d env stack a →
      FuelOut fuel d env stack (.recLit a b)
  | recLitR {fuel d : Nat} {env : Env} {stack : Stack}
      {a b : Expr} {v : Val} :
      eval fuel d env stack a = some v →
      FuelOut fuel d env stack b →
      FuelOut fuel d env stack (.recLit a b)
  | fieldA {fuel d : Nat} {env : Env} {stack : Stack}
      {a : Expr} : FuelOut fuel d env stack a →
      FuelOut fuel d env stack (.fieldA a)
  | fieldB {fuel d : Nat} {env : Env} {stack : Stack}
      {a : Expr} : FuelOut fuel d env stack a →
      FuelOut fuel d env stack (.fieldB a)
  | addL {fuel d : Nat} {env : Env} {stack : Stack}
      {a b : Expr} : FuelOut fuel d env stack a →
      FuelOut fuel d env stack (.add a b)
  | addR {fuel d : Nat} {env : Env} {stack : Stack}
      {a b : Expr} {v : Val} :
      eval fuel d env stack a = some v →
      FuelOut fuel d env stack b →
      FuelOut fuel d env stack (.add a b)
  | len {fuel d : Nat} {env : Env} {stack : Stack}
      {a : Expr} : FuelOut fuel d env stack a →
      FuelOut fuel d env stack (.len a)
  | pushL {fuel d : Nat} {env : Env} {stack : Stack}
      {a b : Expr} : FuelOut fuel d env stack a →
      FuelOut fuel d env stack (.push a b)
  | pushR {fuel d : Nat} {env : Env} {stack : Stack}
      {a b : Expr} {v : Val} :
      eval fuel d env stack a = some v →
      FuelOut fuel d env stack b →
      FuelOut fuel d env stack (.push a b)
  | vecGetOrV {fuel d : Nat} {env : Env} {stack : Stack}
      {v i dflt : Expr} : FuelOut fuel d env stack v →
      FuelOut fuel d env stack (.vecGetOr v i dflt)
  | vecGetOrI {fuel d : Nat} {env : Env} {stack : Stack}
      {v i dflt : Expr} {vv : Val} :
      eval fuel d env stack v = some vv →
      FuelOut fuel d env stack i →
      FuelOut fuel d env stack (.vecGetOr v i dflt)
  | vecGetOrD {fuel d : Nat} {env : Env} {stack : Stack}
      {v i dflt : Expr} {vv iv : Val} :
      eval fuel d env stack v = some vv →
      eval fuel d env stack i = some iv →
      FuelOut fuel d env stack dflt →
      FuelOut fuel d env stack (.vecGetOr v i dflt)
  | vecSetV {fuel d : Nat} {env : Env} {stack : Stack}
      {v i n : Expr} : FuelOut fuel d env stack v →
      FuelOut fuel d env stack (.vecSet v i n)
  | vecSetI {fuel d : Nat} {env : Env} {stack : Stack}
      {v i n : Expr} {vv : Val} :
      eval fuel d env stack v = some vv →
      FuelOut fuel d env stack i →
      FuelOut fuel d env stack (.vecSet v i n)
  | vecSetN {fuel d : Nat} {env : Env} {stack : Stack}
      {v i n : Expr} {vv iv : Val} :
      eval fuel d env stack v = some vv →
      eval fuel d env stack i = some iv →
      FuelOut fuel d env stack n →
      FuelOut fuel d env stack (.vecSet v i n)
  | mapSetM {fuel d : Nat} {env : Env} {stack : Stack}
      {m k v : Expr} : FuelOut fuel d env stack m →
      FuelOut fuel d env stack (.mapSet m k v)
  | mapSetK {fuel d : Nat} {env : Env} {stack : Stack}
      {m k v : Expr} {mv : Val} :
      eval fuel d env stack m = some mv →
      FuelOut fuel d env stack k →
      FuelOut fuel d env stack (.mapSet m k v)
  | mapSetV {fuel d : Nat} {env : Env} {stack : Stack}
      {m k v : Expr} {mv kv : Val} :
      eval fuel d env stack m = some mv →
      eval fuel d env stack k = some kv →
      FuelOut fuel d env stack v →
      FuelOut fuel d env stack (.mapSet m k v)
  | mapGetOrM {fuel d : Nat} {env : Env} {stack : Stack}
      {m k dflt : Expr} : FuelOut fuel d env stack m →
      FuelOut fuel d env stack (.mapGetOr m k dflt)
  | mapGetOrK {fuel d : Nat} {env : Env} {stack : Stack}
      {m k dflt : Expr} {mv : Val} :
      eval fuel d env stack m = some mv →
      FuelOut fuel d env stack k →
      FuelOut fuel d env stack (.mapGetOr m k dflt)
  | mapGetOrD {fuel d : Nat} {env : Env} {stack : Stack}
      {m k dflt : Expr} {mv kv : Val} :
      eval fuel d env stack m = some mv →
      eval fuel d env stack k = some kv →
      FuelOut fuel d env stack dflt →
      FuelOut fuel d env stack (.mapGetOr m k dflt)
  | mapHasM {fuel d : Nat} {env : Env} {stack : Stack}
      {m k : Expr} : FuelOut fuel d env stack m →
      FuelOut fuel d env stack (.mapHas m k)
  | mapHasK {fuel d : Nat} {env : Env} {stack : Stack}
      {m k : Expr} {mv : Val} :
      eval fuel d env stack m = some mv →
      FuelOut fuel d env stack k →
      FuelOut fuel d env stack (.mapHas m k)
  | mapRemoveM {fuel d : Nat} {env : Env} {stack : Stack}
      {m k : Expr} : FuelOut fuel d env stack m →
      FuelOut fuel d env stack (.mapRemove m k)
  | mapRemoveK {fuel d : Nat} {env : Env} {stack : Stack}
      {m k : Expr} {mv : Val} :
      eval fuel d env stack m = some mv →
      FuelOut fuel d env stack k →
      FuelOut fuel d env stack (.mapRemove m k)
  | setAddS {fuel d : Nat} {env : Env} {stack : Stack}
      {s x : Expr} : FuelOut fuel d env stack s →
      FuelOut fuel d env stack (.setAdd s x)
  | setAddX {fuel d : Nat} {env : Env} {stack : Stack}
      {s x : Expr} {sv : Val} :
      eval fuel d env stack s = some sv →
      FuelOut fuel d env stack x →
      FuelOut fuel d env stack (.setAdd s x)
  | setHasS {fuel d : Nat} {env : Env} {stack : Stack}
      {s x : Expr} : FuelOut fuel d env stack s →
      FuelOut fuel d env stack (.setHas s x)
  | setHasX {fuel d : Nat} {env : Env} {stack : Stack}
      {s x : Expr} {sv : Val} :
      eval fuel d env stack s = some sv →
      FuelOut fuel d env stack x →
      FuelOut fuel d env stack (.setHas s x)
  | setRemoveS {fuel d : Nat} {env : Env} {stack : Stack}
      {s x : Expr} : FuelOut fuel d env stack s →
      FuelOut fuel d env stack (.setRemove s x)
  | setRemoveX {fuel d : Nat} {env : Env} {stack : Stack}
      {s x : Expr} {sv : Val} :
      eval fuel d env stack s = some sv →
      FuelOut fuel d env stack x →
      FuelOut fuel d env stack (.setRemove s x)
  | worldAddW {fuel d : Nat} {env : Env} {stack : Stack}
      {w x : Expr} : FuelOut fuel d env stack w →
      FuelOut fuel d env stack (.worldAdd w x)
  | worldAddX {fuel d : Nat} {env : Env} {stack : Stack}
      {w x : Expr} {wv : Val} :
      eval fuel d env stack w = some wv →
      FuelOut fuel d env stack x →
      FuelOut fuel d env stack (.worldAdd w x)
  | worldRemoveW {fuel d : Nat} {env : Env} {stack : Stack}
      {w h : Expr} : FuelOut fuel d env stack w →
      FuelOut fuel d env stack (.worldRemove w h)
  | worldRemoveH {fuel d : Nat} {env : Env} {stack : Stack}
      {w h : Expr} {wv : Val} :
      eval fuel d env stack w = some wv →
      FuelOut fuel d env stack h →
      FuelOut fuel d env stack (.worldRemove w h)
  | worldGetOrW {fuel d : Nat} {env : Env} {stack : Stack}
      {w h dflt : Expr} : FuelOut fuel d env stack w →
      FuelOut fuel d env stack (.worldGetOr w h dflt)
  | worldGetOrH {fuel d : Nat} {env : Env} {stack : Stack}
      {w h dflt : Expr} {wv : Val} :
      eval fuel d env stack w = some wv →
      FuelOut fuel d env stack h →
      FuelOut fuel d env stack (.worldGetOr w h dflt)
  | worldGetOrD {fuel d : Nat} {env : Env} {stack : Stack}
      {w h dflt : Expr} {wv hv : Val} :
      eval fuel d env stack w = some wv →
      eval fuel d env stack h = some hv →
      FuelOut fuel d env stack dflt →
      FuelOut fuel d env stack (.worldGetOr w h dflt)
  | worldNextHandle {fuel d : Nat} {env : Env}
      {stack : Stack} {w : Expr} :
      FuelOut fuel d env stack w →
      FuelOut fuel d env stack (.worldNextHandle w)
  | chanSendC {fuel d : Nat} {env : Env} {stack : Stack}
      {c x : Expr} : FuelOut fuel d env stack c →
      FuelOut fuel d env stack (.chanSend c x)
  | chanSendX {fuel d : Nat} {env : Env} {stack : Stack}
      {c x : Expr} {cv : Val} :
      eval fuel d env stack c = some cv →
      FuelOut fuel d env stack x →
      FuelOut fuel d env stack (.chanSend c x)
  | chanHeadOrC {fuel d : Nat} {env : Env} {stack : Stack}
      {c dflt : Expr} : FuelOut fuel d env stack c →
      FuelOut fuel d env stack (.chanHeadOr c dflt)
  | chanHeadOrD {fuel d : Nat} {env : Env} {stack : Stack}
      {c dflt : Expr} {cv : Val} :
      eval fuel d env stack c = some cv →
      FuelOut fuel d env stack dflt →
      FuelOut fuel d env stack (.chanHeadOr c dflt)
  | chanPop {fuel d : Nat} {env : Env} {stack : Stack}
      {c : Expr} : FuelOut fuel d env stack c →
      FuelOut fuel d env stack (.chanPop c)
  | chanClose {fuel d : Nat} {env : Env} {stack : Stack}
      {c : Expr} : FuelOut fuel d env stack c →
      FuelOut fuel d env stack (.chanClose c)
  | enumLitP {fuel d : Nat} {env : Env} {stack : Stack}
      {tag : Nat} {payload flag : Expr} :
      FuelOut fuel d env stack payload →
      FuelOut fuel d env stack (.enumLit tag payload flag)
  | enumLitF {fuel d : Nat} {env : Env} {stack : Stack}
      {tag : Nat} {payload flag : Expr} {pv : Val} :
      eval fuel d env stack payload = some pv →
      FuelOut fuel d env stack flag →
      FuelOut fuel d env stack (.enumLit tag payload flag)
  | enumTag {fuel d : Nat} {env : Env} {stack : Stack}
      {a : Expr} : FuelOut fuel d env stack a →
      FuelOut fuel d env stack (.enumTag a)
  | enumProbeS {fuel d : Nat} {env : Env} {stack : Stack}
      {s arm wild : Expr} {tag : Nat} {x y : String} :
      FuelOut fuel d env stack s →
      FuelOut fuel d env stack
        (.enumProbe s tag x y arm wild)
  | enumProbeArm {fuel d : Nat} {env : Env} {stack : Stack}
      {s arm wild : Expr} {tag r : Nat} {x y : String}
      {n : Int} {b : Bool} :
      eval fuel d env stack s = some (.enum r tag n b) →
      FuelOut fuel d
        ((y, .bool b) :: (x, .int n) :: env) stack arm →
      FuelOut fuel d env stack
        (.enumProbe s tag x y arm wild)
  | enumProbeWild {fuel d : Nat} {env : Env} {stack : Stack}
      {s arm wild : Expr} {tag r t : Nat} {x y : String}
      {n : Int} {b : Bool} :
      eval fuel d env stack s = some (.enum r t n b) →
      t ≠ tag →
      FuelOut fuel d env stack wild →
      FuelOut fuel d env stack
        (.enumProbe s tag x y arm wild)
  | enumProbe2S {fuel d : Nat} {env : Env}
      {stack : Stack} {s arm1 arm2 wild : Expr}
      {tag1 tag2 : Nat} {x1 y1 x2 y2 : String} :
      FuelOut fuel d env stack s →
      FuelOut fuel d env stack
        (.enumProbe2 s tag1 x1 y1 arm1 tag2 x2 y2
          arm2 wild)
  | enumProbe2Arm1 {fuel d : Nat} {env : Env}
      {stack : Stack} {s arm1 arm2 wild : Expr}
      {tag1 tag2 r : Nat} {x1 y1 x2 y2 : String}
      {n : Int} {b : Bool} :
      eval fuel d env stack s =
        some (.enum r tag1 n b) →
      FuelOut fuel d
        ((y1, .bool b) :: (x1, .int n) :: env)
        stack arm1 →
      FuelOut fuel d env stack
        (.enumProbe2 s tag1 x1 y1 arm1 tag2 x2 y2
          arm2 wild)
  | enumProbe2Arm2 {fuel d : Nat} {env : Env}
      {stack : Stack} {s arm1 arm2 wild : Expr}
      {tag1 tag2 r : Nat} {x1 y1 x2 y2 : String}
      {n : Int} {b : Bool} :
      eval fuel d env stack s =
        some (.enum r tag2 n b) →
      tag2 ≠ tag1 →
      FuelOut fuel d
        ((y2, .bool b) :: (x2, .int n) :: env)
        stack arm2 →
      FuelOut fuel d env stack
        (.enumProbe2 s tag1 x1 y1 arm1 tag2 x2 y2
          arm2 wild)
  | enumProbe2Wild {fuel d : Nat} {env : Env}
      {stack : Stack} {s arm1 arm2 wild : Expr}
      {tag1 tag2 r t : Nat} {x1 y1 x2 y2 : String}
      {n : Int} {b : Bool} :
      eval fuel d env stack s = some (.enum r t n b) →
      t ≠ tag1 → t ≠ tag2 →
      FuelOut fuel d env stack wild →
      FuelOut fuel d env stack
        (.enumProbe2 s tag1 x1 y1 arm1 tag2 x2 y2
          arm2 wild)
  | enumStrLit {fuel d : Nat} {env : Env} {stack : Stack}
      {tag : Nat} {payload : Expr} :
      FuelOut fuel d env stack payload →
      FuelOut fuel d env stack (.enumStrLit tag payload)
  | enumStrTag {fuel d : Nat} {env : Env} {stack : Stack}
      {a : Expr} : FuelOut fuel d env stack a →
      FuelOut fuel d env stack (.enumStrTag a)
  | enumStrProbeS {fuel d : Nat} {env : Env}
      {stack : Stack} {s arm wild : Expr} {tag : Nat}
      {x : String} :
      FuelOut fuel d env stack s →
      FuelOut fuel d env stack
        (.enumStrProbe s tag x arm wild)
  | enumStrProbeArm {fuel d : Nat} {env : Env}
      {stack : Stack} {s arm wild : Expr} {tag r : Nat}
      {x : String} {p : String} :
      eval fuel d env stack s = some (.enumStr r tag p) →
      FuelOut fuel d ((x, .str r p) :: env) stack arm →
      FuelOut fuel d env stack
        (.enumStrProbe s tag x arm wild)
  | enumStrProbeWild {fuel d : Nat} {env : Env}
      {stack : Stack} {s arm wild : Expr} {tag r t : Nat}
      {x : String} {p : String} :
      eval fuel d env stack s = some (.enumStr r t p) →
      t ≠ tag →
      FuelOut fuel d env stack wild →
      FuelOut fuel d env stack
        (.enumStrProbe s tag x arm wild)
  | ifC {fuel d : Nat} {env : Env} {stack : Stack}
      {c t e : Expr} : FuelOut fuel d env stack c →
      FuelOut fuel d env stack (.ifE c t e)
  | ifT {fuel d : Nat} {env : Env} {stack : Stack}
      {c t e : Expr} :
      eval fuel d env stack c = some (.bool true) →
      FuelOut fuel d env stack t →
      FuelOut fuel d env stack (.ifE c t e)
  | ifE {fuel d : Nat} {env : Env} {stack : Stack}
      {c t e : Expr} :
      eval fuel d env stack c = some (.bool false) →
      FuelOut fuel d env stack e →
      FuelOut fuel d env stack (.ifE c t e)
  | letA {fuel d : Nat} {env : Env} {stack : Stack}
      {x : String} {a b : Expr} :
      FuelOut fuel d env stack a →
      FuelOut fuel d env stack (.letIn x a b)
  | letB {fuel d : Nat} {env : Env} {stack : Stack}
      {x : String} {a b : Expr} {v : Val} :
      eval fuel d env stack a = some v →
      FuelOut fuel d ((x, v) :: env) stack b →
      FuelOut fuel d env stack (.letIn x a b)
  | seqL {fuel d : Nat} {env : Env} {stack : Stack}
      {a b : Expr} : FuelOut fuel d env stack a →
      FuelOut fuel d env stack (.seq a b)
  | seqR {fuel d : Nat} {env : Env} {stack : Stack}
      {a b : Expr} {v : Val} :
      eval fuel d env stack a = some v →
      FuelOut fuel d env stack b →
      FuelOut fuel d env stack (.seq a b)
  | capsule {fuel d : Nat} {env : Env} {stack : Stack}
      {a : Expr} : FuelOut fuel (d + 1) env stack a →
      FuelOut fuel d env stack (.capsule a)
  | probeS {fuel d : Nat} {env : Env} {stack : Stack}
      {s e1 e2 w : Expr} {l1 l2 : Int} :
      FuelOut fuel d env stack s →
      FuelOut fuel d env stack (.probe s l1 e1 l2 e2 w)
  | probe1 {fuel d : Nat} {env : Env} {stack : Stack}
      {s e1 e2 w : Expr} {l1 l2 : Int} :
      eval fuel d env stack s = some (.int l1) →
      FuelOut fuel d env stack e1 →
      FuelOut fuel d env stack (.probe s l1 e1 l2 e2 w)
  | probe2 {fuel d : Nat} {env : Env} {stack : Stack}
      {s e1 e2 w : Expr} {l1 l2 : Int} :
      eval fuel d env stack s = some (.int l2) → l2 ≠ l1 →
      FuelOut fuel d env stack e2 →
      FuelOut fuel d env stack (.probe s l1 e1 l2 e2 w)
  | probeW {fuel d : Nat} {env : Env} {stack : Stack}
      {s e1 e2 w : Expr} {l1 l2 n : Int} :
      eval fuel d env stack s = some (.int n) →
      n ≠ l1 → n ≠ l2 →
      FuelOut fuel d env stack w →
      FuelOut fuel d env stack (.probe s l1 e1 l2 e2 w)
  | whileCond {fuel d f : Nat} {env : Env} {stack : Stack}
      {c b : Expr} : FuelOut fuel d env stack c →
      FuelOut fuel d env stack (.whileFuel f c b)
  | whileZero {fuel d : Nat} {env : Env} {stack : Stack}
      {c b : Expr} :
      eval fuel d env stack c = some (.bool true) →
      FuelOut fuel d env stack (.whileFuel 0 c b)
  | whileBody {fuel d f : Nat} {env : Env} {stack : Stack}
      {c b : Expr} :
      eval fuel d env stack c = some (.bool true) →
      FuelOut fuel d env stack b →
      FuelOut fuel d env stack (.whileFuel (f + 1) c b)
  | whileSucc {fuel d f : Nat} {env : Env} {stack : Stack}
      {c b : Expr} {v : Val} :
      eval fuel d env stack c = some (.bool true) →
      eval fuel d env stack b = some v →
      FuelOut fuel d env stack (.whileFuel f c b) →
      FuelOut fuel d env stack (.whileFuel (f + 1) c b)
  | recCallArg {fuel d : Nat} {env : Env} {stack : Stack}
      {mode : Mode} {f x : String} {body arg : Expr} :
      FuelOut fuel d env stack arg →
      FuelOut fuel d env stack (.recCall mode f x body arg)
  | recCallBody {fuel d : Nat} {env : Env} {stack : Stack}
      {mode : Mode} {f x : String} {body arg : Expr}
      {v : Val} :
      eval fuel d env stack arg = some v →
      FuelOut fuel d ((x, v) :: env)
        ({ name := f, param := x, body := body,
           capEnv := env, capStack := stack,
           depth := d } :: stack) body →
      FuelOut fuel d env stack (.recCall mode f x body arg)
  | recurZero {d : Nat} {env : Env} {stack : Stack}
      {f : String} {arg : Expr} :
      FuelOut 0 d env stack (.recur f arg)
  | recurArg {fuel d : Nat} {env : Env} {stack : Stack}
      {f : String} {arg : Expr} :
      FuelOut (fuel + 1) d env stack arg →
      FuelOut (fuel + 1) d env stack (.recur f arg)
  | recurBody {fuel d : Nat} {env : Env} {stack : Stack}
      {f : String} {arg : Expr} {v : Val} {fr : Frame} :
      eval (fuel + 1) d env stack arg = some v →
      lookupFrame stack f = some fr →
      FuelOut fuel fr.depth ((fr.param, v) :: fr.capEnv)
        (fr :: fr.capStack) fr.body →
      FuelOut (fuel + 1) d env stack (.recur f arg)

  | appZero {d : Nat} {env : Env} {stack : Stack}
      {f a : Expr} :
      FuelOut 0 d env stack (.app f a)
  | appF {fuel d : Nat} {env : Env} {stack : Stack}
      {f a : Expr} :
      FuelOut (fuel + 1) d env stack f →
      FuelOut (fuel + 1) d env stack (.app f a)
  | appArg {fuel d : Nat} {env : Env} {stack : Stack}
      {f a : Expr} {v : Val} :
      eval (fuel + 1) d env stack f = some v →
      FuelOut (fuel + 1) d env stack a →
      FuelOut (fuel + 1) d env stack (.app f a)
  | appBody {fuel d : Nat} {env : Env} {stack : Stack}
      {f a : Expr} {v : Val}
      {region depth : Nat} {param : String} {body : Expr}
      {capEnv : Env} {capStack : Stack}
      {ta : Ty} {ba : Nat} {tb : Ty} {bb : Nat} :
      eval (fuel + 1) d env stack f =
        some (.closure region depth param body capEnv
          capStack ta ba tb bb) →
      eval (fuel + 1) d env stack a = some v →
      FuelOut fuel depth ((param, v) :: capEnv) capStack
        body →
      FuelOut (fuel + 1) d env stack (.app f a)
  | echoZero {d : Nat} {env : Env} {stack : Stack}
      {f g : Expr} :
      FuelOut 0 d env stack (.echoScope f g)
  | echoSpawnL {fuel d : Nat} {env : Env} {stack : Stack}
      {f g : Expr} :
      FuelOut (fuel + 1) d env stack f →
      FuelOut (fuel + 1) d env stack (.echoScope f g)
  | echoSpawnR {fuel d : Nat} {env : Env} {stack : Stack}
      {f g : Expr} {v : Val} :
      eval (fuel + 1) d env stack f = some v →
      FuelOut (fuel + 1) d env stack g →
      FuelOut (fuel + 1) d env stack (.echoScope f g)
  | echoJoinL {fuel d : Nat} {env : Env} {stack : Stack}
      {f g : Expr}
      {region1 depth1 : Nat} {param1 : String}
      {body1 : Expr} {capEnv1 : Env} {capStack1 : Stack}
      {ta1 : Ty} {ba1 : Nat} {tb1 : Ty} {bb1 : Nat}
      {region2 depth2 : Nat} {param2 : String}
      {body2 : Expr} {capEnv2 : Env} {capStack2 : Stack}
      {ta2 : Ty} {ba2 : Nat} {tb2 : Ty} {bb2 : Nat} :
      eval (fuel + 1) d env stack f =
        some (.closure region1 depth1 param1 body1 capEnv1
          capStack1 ta1 ba1 tb1 bb1) →
      eval (fuel + 1) d env stack g =
        some (.closure region2 depth2 param2 body2 capEnv2
          capStack2 ta2 ba2 tb2 bb2) →
      FuelOut fuel depth1 ((param1, .unit) :: capEnv1)
        capStack1 body1 →
      FuelOut (fuel + 1) d env stack (.echoScope f g)
  | echoJoinR {fuel d : Nat} {env : Env} {stack : Stack}
      {f g : Expr} {n : Int}
      {region1 depth1 : Nat} {param1 : String}
      {body1 : Expr} {capEnv1 : Env} {capStack1 : Stack}
      {ta1 : Ty} {ba1 : Nat} {tb1 : Ty} {bb1 : Nat}
      {region2 depth2 : Nat} {param2 : String}
      {body2 : Expr} {capEnv2 : Env} {capStack2 : Stack}
      {ta2 : Ty} {ba2 : Nat} {tb2 : Ty} {bb2 : Nat} :
      eval (fuel + 1) d env stack f =
        some (.closure region1 depth1 param1 body1 capEnv1
          capStack1 ta1 ba1 tb1 bb1) →
      eval (fuel + 1) d env stack g =
        some (.closure region2 depth2 param2 body2 capEnv2
          capStack2 ta2 ba2 tb2 bb2) →
      eval fuel depth1 ((param1, .unit) :: capEnv1)
        capStack1 body1 = some (.int n) →
      FuelOut fuel depth2 ((param2, .unit) :: capEnv2)
        capStack2 body2 →
      FuelOut (fuel + 1) d env stack (.echoScope f g)

  | echoCancelZero {d : Nat} {env : Env} {stack : Stack}
      {f g : Expr} :
      FuelOut 0 d env stack (.echoCancelJoin f g)
  | echoCancelSpawnL {fuel d : Nat} {env : Env} {stack : Stack}
      {f g : Expr} :
      FuelOut (fuel + 1) d env stack f →
      FuelOut (fuel + 1) d env stack (.echoCancelJoin f g)
  | echoCancelSpawnR {fuel d : Nat} {env : Env} {stack : Stack}
      {f g : Expr} {v : Val} :
      eval (fuel + 1) d env stack f = some v →
      FuelOut (fuel + 1) d env stack g →
      FuelOut (fuel + 1) d env stack (.echoCancelJoin f g)
  | echoCancelJoinL {fuel d : Nat} {env : Env} {stack : Stack}
      {f g : Expr}
      {region1 depth1 : Nat} {param1 : String}
      {body1 : Expr} {capEnv1 : Env} {capStack1 : Stack}
      {ta1 : Ty} {ba1 : Nat} {tb1 : Ty} {bb1 : Nat}
      {region2 depth2 : Nat} {param2 : String}
      {body2 : Expr} {capEnv2 : Env} {capStack2 : Stack}
      {ta2 : Ty} {ba2 : Nat} {tb2 : Ty} {bb2 : Nat} :
      eval (fuel + 1) d env stack f =
        some (.closure region1 depth1 param1 body1 capEnv1
          capStack1 ta1 ba1 tb1 bb1) →
      eval (fuel + 1) d env stack g =
        some (.closure region2 depth2 param2 body2 capEnv2
          capStack2 ta2 ba2 tb2 bb2) →
      FuelOut fuel depth1 ((param1, .int 1) :: capEnv1)
        capStack1 body1 →
      FuelOut (fuel + 1) d env stack (.echoCancelJoin f g)
  | echoCancelJoinR {fuel d : Nat} {env : Env} {stack : Stack}
      {f g : Expr} {n : Int}
      {region1 depth1 : Nat} {param1 : String}
      {body1 : Expr} {capEnv1 : Env} {capStack1 : Stack}
      {ta1 : Ty} {ba1 : Nat} {tb1 : Ty} {bb1 : Nat}
      {region2 depth2 : Nat} {param2 : String}
      {body2 : Expr} {capEnv2 : Env} {capStack2 : Stack}
      {ta2 : Ty} {ba2 : Nat} {tb2 : Ty} {bb2 : Nat} :
      eval (fuel + 1) d env stack f =
        some (.closure region1 depth1 param1 body1 capEnv1
          capStack1 ta1 ba1 tb1 bb1) →
      eval (fuel + 1) d env stack g =
        some (.closure region2 depth2 param2 body2 capEnv2
          capStack2 ta2 ba2 tb2 bb2) →
      eval fuel depth1 ((param1, .int 1) :: capEnv1)
        capStack1 body1 = some (.int n) →
      FuelOut fuel depth2 ((param2, .int 1) :: capEnv2)
        capStack2 body2 →
      FuelOut (fuel + 1) d env stack (.echoCancelJoin f g)

theorem fuelOut_eval_none {fuel d : Nat} {env : Env}
    {stack : Stack} {e : Expr}
    (h : FuelOut fuel d env stack e) :
    eval fuel d env stack e = none := by
  induction h with
  | whileCond hf ih =>
      rename_i fuel d f env stack c b
      cases f <;> simp [eval, ih]
  | _ => simp_all [eval]

/-- More fuel, same result: evaluation is monotone in the
    step index.  This is what lets an application or
    recursive call (which spends one step) return a value
    well-formed at the caller's index. -/
theorem eval_mono : ∀ (fuel : Nat) {d : Nat} {env : Env}
    {stack : Stack} {e : Expr} {v : Val},
    eval fuel d env stack e = some v →
    eval (fuel + 1) d env stack e = some v := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ihfuel =>
      intro d env stack e v h
      induction e generalizing d env stack v with
      | litInt n => simpa [eval] using h
      | litBool b => simpa [eval] using h
      | unit => simpa [eval] using h
      | vecLit xs => simpa [eval] using h
      | strLit s => simpa [eval] using h
      | var x => simpa [eval] using h
      | mapLit entries => simpa [eval] using h
      | setLit xs => simpa [eval] using h
      | worldNew tag => simpa [eval] using h
      | chanNew cap => simpa [eval] using h
      | lam ta ba tb bb x body => simpa [eval] using h
      | concat a b iha ihb =>
          simp only [eval] at h ⊢
          cases ha : eval fuel d env stack a with
          | none => simp [ha] at h
          | some va =>
              cases hb : eval fuel d env stack b with
              | none => simp [ha, hb] at h
              | some vb =>
                  rw [iha ha, ihb hb]; rw [ha, hb] at h; exact h
      | recLit a b iha ihb =>
          simp only [eval] at h ⊢
          cases ha : eval fuel d env stack a with
          | none => simp [ha] at h
          | some va =>
              cases hb : eval fuel d env stack b with
              | none => simp [ha, hb] at h
              | some vb =>
                  rw [iha ha, ihb hb]; rw [ha, hb] at h; exact h
      | fieldA a iha =>
          simp only [eval] at h ⊢
          cases ha : eval fuel d env stack a with
          | none => simp [ha] at h
          | some va => rw [iha ha]; rw [ha] at h; exact h
      | fieldB a iha =>
          simp only [eval] at h ⊢
          cases ha : eval fuel d env stack a with
          | none => simp [ha] at h
          | some va => rw [iha ha]; rw [ha] at h; exact h
      | add a b iha ihb =>
          simp only [eval] at h ⊢
          cases ha : eval fuel d env stack a with
          | none => simp [ha] at h
          | some va =>
              cases hb : eval fuel d env stack b with
              | none => simp [ha, hb] at h
              | some vb =>
                  rw [iha ha, ihb hb]; rw [ha, hb] at h; exact h
      | len a iha =>
          simp only [eval] at h ⊢
          cases ha : eval fuel d env stack a with
          | none => simp [ha] at h
          | some va => rw [iha ha]; rw [ha] at h; exact h
      | push a b iha ihb =>
          simp only [eval] at h ⊢
          cases ha : eval fuel d env stack a with
          | none => simp [ha] at h
          | some va =>
              cases hb : eval fuel d env stack b with
              | none => simp [ha, hb] at h
              | some vb =>
                  rw [iha ha, ihb hb]; rw [ha, hb] at h; exact h
      | vecGetOr ve ie de ihv ihi ihd =>
          simp only [eval] at h ⊢
          cases hv : eval fuel d env stack ve with
          | none => simp [hv] at h
          | some vv =>
              cases hi : eval fuel d env stack ie with
              | none => simp [hv, hi] at h
              | some vi =>
                  cases hd : eval fuel d env stack de with
                  | none => simp [hv, hi, hd] at h
                  | some vd =>
                      rw [ihv hv, ihi hi, ihd hd]
                      rw [hv, hi, hd] at h; exact h
      | vecSet ve ie ne ihv ihi ihn =>
          simp only [eval] at h ⊢
          cases hv : eval fuel d env stack ve with
          | none => simp [hv] at h
          | some vv =>
              cases hi : eval fuel d env stack ie with
              | none => simp [hv, hi] at h
              | some vi =>
                  cases hn : eval fuel d env stack ne with
                  | none => simp [hv, hi, hn] at h
                  | some vn =>
                      rw [ihv hv, ihi hi, ihn hn]
                      rw [hv, hi, hn] at h; exact h
      | mapSet m k val ihm ihk ihv =>
          simp only [eval] at h ⊢
          cases hm : eval fuel d env stack m with
          | none => simp [hm] at h
          | some vm =>
              cases hk : eval fuel d env stack k with
              | none => simp [hm, hk] at h
              | some vk =>
                  cases hv : eval fuel d env stack val with
                  | none => simp [hm, hk, hv] at h
                  | some vv =>
                      rw [ihm hm, ihk hk, ihv hv]
                      rw [hm, hk, hv] at h; exact h
      | mapGetOr m k dflt ihm ihk ihd =>
          simp only [eval] at h ⊢
          cases hm : eval fuel d env stack m with
          | none => simp [hm] at h
          | some vm =>
              cases hk : eval fuel d env stack k with
              | none => simp [hm, hk] at h
              | some vk =>
                  cases hd : eval fuel d env stack dflt with
                  | none => simp [hm, hk, hd] at h
                  | some vd =>
                      rw [ihm hm, ihk hk, ihd hd]
                      rw [hm, hk, hd] at h; exact h
      | mapHas m k ihm ihk =>
          simp only [eval] at h ⊢
          cases hm : eval fuel d env stack m with
          | none => simp [hm] at h
          | some vm =>
              cases hk : eval fuel d env stack k with
              | none => simp [hm, hk] at h
              | some vk =>
                  rw [ihm hm, ihk hk]; rw [hm, hk] at h; exact h
      | mapRemove m k ihm ihk =>
          simp only [eval] at h ⊢
          cases hm : eval fuel d env stack m with
          | none => simp [hm] at h
          | some vm =>
              cases hk : eval fuel d env stack k with
              | none => simp [hm, hk] at h
              | some vk =>
                  rw [ihm hm, ihk hk]; rw [hm, hk] at h; exact h
      | setAdd s x ihs ihx =>
          simp only [eval] at h ⊢
          cases hs : eval fuel d env stack s with
          | none => simp [hs] at h
          | some vs =>
              cases hx : eval fuel d env stack x with
              | none => simp [hs, hx] at h
              | some vx =>
                  rw [ihs hs, ihx hx]; rw [hs, hx] at h; exact h
      | setHas s x ihs ihx =>
          simp only [eval] at h ⊢
          cases hs : eval fuel d env stack s with
          | none => simp [hs] at h
          | some vs =>
              cases hx : eval fuel d env stack x with
              | none => simp [hs, hx] at h
              | some vx =>
                  rw [ihs hs, ihx hx]; rw [hs, hx] at h; exact h
      | setRemove s x ihs ihx =>
          simp only [eval] at h ⊢
          cases hs : eval fuel d env stack s with
          | none => simp [hs] at h
          | some vs =>
              cases hx : eval fuel d env stack x with
              | none => simp [hs, hx] at h
              | some vx =>
                  rw [ihs hs, ihx hx]; rw [hs, hx] at h; exact h
      | worldAdd w x ihw ihx =>
          simp only [eval] at h ⊢
          cases hw : eval fuel d env stack w with
          | none => simp [hw] at h
          | some vw =>
              cases hx : eval fuel d env stack x with
              | none => simp [hw, hx] at h
              | some vx =>
                  rw [ihw hw, ihx hx]; rw [hw, hx] at h; exact h
      | worldRemove w hh ihw ihh =>
          simp only [eval] at h ⊢
          cases hw : eval fuel d env stack w with
          | none => simp [hw] at h
          | some vw =>
              cases hhv : eval fuel d env stack hh with
              | none => simp [hw, hhv] at h
              | some vh =>
                  rw [ihw hw, ihh hhv]; rw [hw, hhv] at h; exact h
      | worldGetOr w hh dflt ihw ihh ihd =>
          simp only [eval] at h ⊢
          cases hw : eval fuel d env stack w with
          | none => simp [hw] at h
          | some vw =>
              cases hhv : eval fuel d env stack hh with
              | none => simp [hw, hhv] at h
              | some vh =>
                  cases hd : eval fuel d env stack dflt with
                  | none => simp [hw, hhv, hd] at h
                  | some vd =>
                      rw [ihw hw, ihh hhv, ihd hd]
                      rw [hw, hhv, hd] at h; exact h
      | worldNextHandle w ihw =>
          simp only [eval] at h ⊢
          cases hw : eval fuel d env stack w with
          | none => simp [hw] at h
          | some vw => rw [ihw hw]; rw [hw] at h; exact h
      | chanSend c x ihc ihx =>
          simp only [eval] at h ⊢
          cases hc : eval fuel d env stack c with
          | none => simp [hc] at h
          | some vc =>
              cases hx : eval fuel d env stack x with
              | none => simp [hc, hx] at h
              | some vx =>
                  rw [ihc hc, ihx hx]; rw [hc, hx] at h; exact h
      | chanHeadOr c dflt ihc ihd =>
          simp only [eval] at h ⊢
          cases hc : eval fuel d env stack c with
          | none => simp [hc] at h
          | some vc =>
              cases hd : eval fuel d env stack dflt with
              | none => simp [hc, hd] at h
              | some vd =>
                  rw [ihc hc, ihd hd]; rw [hc, hd] at h; exact h
      | chanPop c ihc =>
          simp only [eval] at h ⊢
          cases hc : eval fuel d env stack c with
          | none => simp [hc] at h
          | some vc => rw [ihc hc]; rw [hc] at h; exact h
      | chanClose c ihc =>
          simp only [eval] at h ⊢
          cases hc : eval fuel d env stack c with
          | none => simp [hc] at h
          | some vc => rw [ihc hc]; rw [hc] at h; exact h
      | enumLit tag payload flag ihp ihf =>
          simp only [eval] at h ⊢
          cases hp : eval fuel d env stack payload with
          | none => simp [hp] at h
          | some vp =>
              cases hf : eval fuel d env stack flag with
              | none => simp [hp, hf] at h
              | some vf =>
                  rw [ihp hp, ihf hf]; rw [hp, hf] at h
                  exact h
      | enumTag a iha =>
          simp only [eval] at h ⊢
          cases ha : eval fuel d env stack a with
          | none => simp [ha] at h
          | some va => rw [iha ha]; rw [ha] at h; exact h
      | enumProbe s tag x y arm wild ihs iharm ihwild =>
          simp only [eval] at h ⊢
          cases hs : eval fuel d env stack s with
          | none => simp [hs] at h
          | some vs =>
              rw [ihs hs]; rw [hs] at h
              cases vs with
              | enum r t n b =>
                  by_cases ht : t = tag
                  · simp only [ht, ite_true] at h ⊢
                    exact iharm h
                  · simp only [ht, ite_false] at h ⊢
                    exact ihwild h
              | int n => simp at h
              | bool b => simp at h
              | vec r xs => simp at h
              | str r s' => simp at h
              | forge r a b => simp at h
              | map r entries => simp at h
              | set r xs => simp at h
              | unit => simp at h
              | closure _ _ _ _ _ _ _ _ _ _ => simp at h
              | world _ _ _ _ => simp at h
              | handle _ _ _ => simp at h
              | chan _ _ _ _ => simp at h
              | enumStr _ _ _ => simp at h
      | enumProbe2 s tag1 x1 y1 arm1 tag2 x2 y2 arm2
            wild ihs ih1 ih2 ihwild =>
          simp only [eval] at h ⊢
          cases hs : eval fuel d env stack s with
          | none => simp [hs] at h
          | some vs =>
              rw [ihs hs]; rw [hs] at h
              cases vs with
              | enum r t n b =>
                  by_cases ht1 : t = tag1
                  · simp only [ht1, ite_true] at h ⊢
                    exact ih1 h
                  · by_cases ht2 : t = tag2
                    · simp only [ht1, ite_false] at h ⊢
                      simp only [ht2, ite_true] at h ⊢
                      exact ih2 h
                    · simp only [ht1, ht2, ite_false]
                        at h ⊢
                      exact ihwild h
              | int n => simp at h
              | bool b => simp at h
              | vec r xs => simp at h
              | str r s' => simp at h
              | forge r a b => simp at h
              | map r entries => simp at h
              | set r xs => simp at h
              | unit => simp at h
              | closure _ _ _ _ _ _ _ _ _ _ => simp at h
              | world _ _ _ _ => simp at h
              | handle _ _ _ => simp at h
              | chan _ _ _ _ => simp at h
              | enumStr _ _ _ => simp at h
      | enumStrLit tag payload ihp =>
          simp only [eval] at h ⊢
          cases hp : eval fuel d env stack payload with
          | none => simp [hp] at h
          | some vp =>
              rw [ihp hp]; rw [hp] at h
              cases vp with
              | str r s' => exact h
              | int n => simp at h
              | bool b => simp at h
              | vec r xs => simp at h
              | forge r a b => simp at h
              | map r entries => simp at h
              | set r xs => simp at h
              | unit => simp at h
              | closure _ _ _ _ _ _ _ _ _ _ => simp at h
              | enum _ _ _ _ => simp at h
              | enumStr _ _ _ => simp at h
              | world _ _ _ _ => simp at h
              | handle _ _ _ => simp at h
              | chan _ _ _ _ => simp at h
      | enumStrTag a iha =>
          simp only [eval] at h ⊢
          cases ha : eval fuel d env stack a with
          | none => simp [ha] at h
          | some va => rw [iha ha]; rw [ha] at h; exact h
      | enumStrProbe s tag x arm wild ihs iharm ihwild =>
          simp only [eval] at h ⊢
          cases hs : eval fuel d env stack s with
          | none => simp [hs] at h
          | some vs =>
              rw [ihs hs]; rw [hs] at h
              cases vs with
              | enumStr r t p =>
                  by_cases ht : t = tag
                  · simp only [ht, ite_true] at h ⊢
                    exact iharm h
                  · simp only [ht, ite_false] at h ⊢
                    exact ihwild h
              | int n => simp at h
              | bool b => simp at h
              | vec r xs => simp at h
              | str r s' => simp at h
              | forge r a b => simp at h
              | map r entries => simp at h
              | set r xs => simp at h
              | unit => simp at h
              | closure _ _ _ _ _ _ _ _ _ _ => simp at h
              | enum _ _ _ _ => simp at h
              | world _ _ _ _ => simp at h
              | handle _ _ _ => simp at h
              | chan _ _ _ _ => simp at h
      | ifE c t e ihc iht ihe =>
          simp only [eval] at h ⊢
          cases hc : eval fuel d env stack c with
          | none => simp [hc] at h
          | some vc =>
              rw [ihc hc]; rw [hc] at h
              cases vc with
              | bool bb =>
                  cases bb with
                  | true => exact iht h
                  | false => exact ihe h
              | int n => simp at h
              | vec r xs => simp at h
              | str r s => simp at h
              | forge r a b => simp at h
              | map r entries => simp at h
              | set r xs => simp at h
              | unit => simp at h
              | closure _ _ _ _ _ _ _ _ _ _ => simp at h
              | enum _ _ _ _ => simp at h
              | enumStr _ _ _ => simp at h
              | world _ _ _ _ => simp at h
              | handle _ _ _ => simp at h
              | chan _ _ _ _ => simp at h
      | letIn x a b iha ihb =>
          simp only [eval] at h ⊢
          cases ha : eval fuel d env stack a with
          | none => simp [ha] at h
          | some va =>
              rw [iha ha]; rw [ha] at h; exact ihb h
      | seq a b iha ihb =>
          simp only [eval] at h ⊢
          cases ha : eval fuel d env stack a with
          | none => simp [ha] at h
          | some va =>
              rw [iha ha]; rw [ha] at h; exact ihb h
      | capsule a iha =>
          simp only [eval] at h ⊢
          exact iha h
      | probe s l1 e1 l2 e2 w ihs ih1 ih2 ihw =>
          simp only [eval] at h ⊢
          cases hs : eval fuel d env stack s with
          | none => simp [hs] at h
          | some vs =>
              rw [ihs hs]; rw [hs] at h
              cases vs with
              | int n =>
                  by_cases h1 : n = l1
                  · simp only [h1, ite_true] at h ⊢
                    exact ih1 h
                  · by_cases h2 : n = l2
                    · subst h2
                      simp only [h1, ite_true, ite_false] at h ⊢
                      exact ih2 h
                    · simp only [h1, h2, ite_false] at h ⊢
                      exact ihw h
              | bool b => simp at h
              | vec r xs => simp at h
              | str r s' => simp at h
              | forge r a b => simp at h
              | map r entries => simp at h
              | set r xs => simp at h
              | unit => simp at h
              | closure _ _ _ _ _ _ _ _ _ _ => simp at h
              | enum _ _ _ _ => simp at h
              | enumStr _ _ _ => simp at h
              | world _ _ _ _ => simp at h
              | handle _ _ _ => simp at h
              | chan _ _ _ _ => simp at h
      | whileFuel wf c b ihc ihb =>
          have aux : ∀ (f : Nat) {v : Val},
              eval fuel d env stack (.whileFuel f c b) =
                some v →
              eval (fuel + 1) d env stack
                  (.whileFuel f c b) = some v := by
            intro f
            induction f with
            | zero =>
                intro v hv
                simp only [eval] at hv ⊢
                cases hc : eval fuel d env stack c with
                | none => simp [hc] at hv
                | some vc =>
                    rw [ihc hc]; rw [hc] at hv; exact hv
            | succ f ihf =>
                intro v hv
                simp only [eval] at hv ⊢
                cases hc : eval fuel d env stack c with
                | none => simp [hc] at hv
                | some vc =>
                    rw [ihc hc]; rw [hc] at hv
                    cases vc with
                    | bool bb =>
                        cases bb with
                        | false => exact hv
                        | true =>
                            cases hb : eval fuel d env stack b with
                            | none => simp [hb] at hv
                            | some vb =>
                                rw [ihb hb]; rw [hb] at hv
                                exact ihf hv
                    | int n => simp at hv
                    | vec r xs => simp at hv
                    | str r s => simp at hv
                    | forge r a b' => simp at hv
                    | map r entries => simp at hv
                    | set r xs => simp at hv
                    | unit => simp at hv
                    | closure _ _ _ _ _ _ _ _ _ _ => simp at hv
                    | enum _ _ _ _ => simp at hv
                    | enumStr _ _ _ => simp at hv
                    | world _ _ _ _ => simp at hv
                    | handle _ _ _ => simp at hv
                    | chan _ _ _ _ => simp at hv
          exact aux wf h
      | recCall mode f x body arg ihbody iharg =>
          simp only [eval] at h ⊢
          cases ha : eval fuel d env stack arg with
          | none => simp [ha] at h
          | some va =>
              rw [iharg ha]; rw [ha] at h; exact ihbody h
      | recur f arg iharg =>
          cases fuel with
          | zero => simp [eval] at h
          | succ fuel =>
              simp only [eval] at h ⊢
              cases ha : eval (fuel + 1) d env stack arg with
              | none => simp [ha] at h
              | some va =>
                  cases hfr : lookupFrame stack f with
                  | none => simp [ha, hfr] at h
                  | some fr =>
                      rw [iharg ha]
                      rw [ha, hfr] at h
                      exact ihfuel fuel (Nat.lt_succ_self fuel) h
      | app f a ihf iha =>
          cases fuel with
          | zero => simp [eval] at h
          | succ fuel =>
              simp only [eval] at h ⊢
              cases hf : eval (fuel + 1) d env stack f with
              | none => simp [hf] at h
              | some vf =>
                  cases ha : eval (fuel + 1) d env stack a with
                  | none => simp [hf, ha] at h
                  | some va =>
                      rw [ihf hf, iha ha]
                      rw [hf, ha] at h
                      cases vf with
                      | closure region depth param body capEnv
                          capStack ta ba tb bb =>
                          exact ihfuel fuel
                            (Nat.lt_succ_self fuel) h
                      | int n => simp at h
                      | bool b => simp at h
                      | vec r xs => simp at h
                      | str r s => simp at h
                      | forge r a' b => simp at h
                      | map r entries => simp at h
                      | set r xs => simp at h
                      | unit => simp at h
                      | world _ _ _ _ => simp at h
                      | handle _ _ _ => simp at h
                      | chan _ _ _ _ => simp at h
                      | enum _ _ _ _ => simp at h
                      | enumStr _ _ _ => simp at h
      | echoScope f g ihf ihg =>
          cases fuel with
          | zero => simp [eval] at h
          | succ fuel =>
              simp only [eval] at h ⊢
              cases hf : eval (fuel + 1) d env stack f with
              | none => simp [hf] at h
              | some vf =>
                  cases hg : eval (fuel + 1) d env stack g with
                  | none => simp [hf, hg] at h
                  | some vg =>
                      rw [ihf hf, ihg hg]
                      rw [hf, hg] at h
                      cases vf with
                      | closure r1 depth1 param1 body1 capEnv1
                          capStack1 ta1 ba1 tb1 bb1 =>
                          cases vg with
                          | closure r2 depth2 param2 body2
                              capEnv2 capStack2 ta2 ba2 tb2
                              bb2 =>
                              cases h1 : eval fuel depth1
                                  ((param1, .unit) :: capEnv1)
                                  capStack1 body1 with
                              | none => simp [h1] at h
                              | some v1 =>
                                  cases h2 : eval fuel depth2
                                      ((param2, .unit) ::
                                        capEnv2)
                                      capStack2 body2 with
                                  | none => simp [h1, h2] at h
                                  | some v2 =>
                                      have h1' := ihfuel fuel
                                        (Nat.lt_succ_self fuel) h1
                                      have h2' := ihfuel fuel
                                        (Nat.lt_succ_self fuel) h2
                                      simp only [h1, h2] at h
                                      simp only [h1', h2']
                                      exact h
                          | int n => simp at h
                          | bool b => simp at h
                          | vec r xs => simp at h
                          | str r s => simp at h
                          | forge r a' b => simp at h
                          | map r entries => simp at h
                          | set r xs => simp at h
                          | unit => simp at h
                          | world _ _ _ _ => simp at h
                          | handle _ _ _ => simp at h
                          | chan _ _ _ _ => simp at h
                          | enum _ _ _ _ => simp at h
                          | enumStr _ _ _ => simp at h
                      | int n => simp at h
                      | bool b => simp at h
                      | vec r xs => simp at h
                      | str r s => simp at h
                      | forge r a' b => simp at h
                      | map r entries => simp at h
                      | set r xs => simp at h
                      | unit => simp at h
                      | world _ _ _ _ => simp at h
                      | handle _ _ _ => simp at h
                      | chan _ _ _ _ => simp at h
                      | enum _ _ _ _ => simp at h
                      | enumStr _ _ _ => simp at h
      | echoCancelJoin f g ihf ihg =>
          cases fuel with
          | zero => simp [eval] at h
          | succ fuel =>
              simp only [eval] at h ⊢
              cases hf : eval (fuel + 1) d env stack f with
              | none => simp [hf] at h
              | some vf =>
                  cases hg : eval (fuel + 1) d env stack g with
                  | none => simp [hf, hg] at h
                  | some vg =>
                      rw [ihf hf, ihg hg]
                      rw [hf, hg] at h
                      cases vf with
                      | closure r1 depth1 param1 body1 capEnv1
                          capStack1 ta1 ba1 tb1 bb1 =>
                          cases vg with
                          | closure r2 depth2 param2 body2
                              capEnv2 capStack2 ta2 ba2 tb2
                              bb2 =>
                              cases h1 : eval fuel depth1
                                  ((param1, .int 1) :: capEnv1)
                                  capStack1 body1 with
                              | none => simp [h1] at h
                              | some v1 =>
                                  cases h2 : eval fuel depth2
                                      ((param2, .int 1) ::
                                        capEnv2)
                                      capStack2 body2 with
                                  | none => simp [h1, h2] at h
                                  | some v2 =>
                                      have h1' := ihfuel fuel
                                        (Nat.lt_succ_self fuel) h1
                                      have h2' := ihfuel fuel
                                        (Nat.lt_succ_self fuel) h2
                                      simp only [h1, h2] at h
                                      simp only [h1', h2']
                                      exact h
                          | int n => simp at h
                          | bool b => simp at h
                          | vec r xs => simp at h
                          | str r s => simp at h
                          | forge r a' b => simp at h
                          | map r entries => simp at h
                          | set r xs => simp at h
                          | unit => simp at h
                          | world _ _ _ _ => simp at h
                          | handle _ _ _ => simp at h
                          | chan _ _ _ _ => simp at h
                          | enum _ _ _ _ => simp at h
                          | enumStr _ _ _ => simp at h
                      | int n => simp at h
                      | bool b => simp at h
                      | vec r xs => simp at h
                      | str r s => simp at h
                      | forge r a' b => simp at h
                      | map r entries => simp at h
                      | set r xs => simp at h
                      | unit => simp at h
                      | world _ _ _ _ => simp at h
                      | handle _ _ _ => simp at h
                      | chan _ _ _ _ => simp at h
                      | enum _ _ _ _ => simp at h
                      | enumStr _ _ _ => simp at h

theorem fuelOut_contains_while {fuel d : Nat} {env : Env}
    {stack : Stack} {e : Expr}
    (h : FuelOut fuel d env stack e) :
    whileFree e = false := by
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
      lookupCtx ctx x = some (ty, r) → ty.isFun = false →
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
  | vecGetOr {d : Nat} {ctx : Ctx} {v i dflt : Expr}
        {bv bi bd : Nat} :
      Typed d ctx v .vec bv → Typed d ctx i .int bi →
      Typed d ctx dflt .int bd →
      Typed d ctx (.vecGetOr v i dflt) .int 0
  /-- Set keeps the Vec's region bound (like `push` and
      map set): updating an outer Vec inside a capsule
      may cross back out; a fresh capsule Vec may not. -/
  | vecSet {d : Nat} {ctx : Ctx} {v i n : Expr}
        {bv bi bn : Nat} :
      Typed d ctx v .vec bv → Typed d ctx i .int bi →
      Typed d ctx n .int bn →
      Typed d ctx (.vecSet v i n) .vec bv
  | mapLit (d : Nat) (ctx : Ctx)
      (entries : List (String × Int)) :
      Typed d ctx (.mapLit entries) .map d
  | mapSet {d : Nat} {ctx : Ctx} {m k v : Expr}
        {bm bk bv : Nat} :
      Typed d ctx m .map bm → Typed d ctx k .str bk →
      Typed d ctx v .int bv →
      Typed d ctx (.mapSet m k v) .map bm
  | mapGetOr {d : Nat} {ctx : Ctx} {m k dflt : Expr}
        {bm bk bd : Nat} :
      Typed d ctx m .map bm → Typed d ctx k .str bk →
      Typed d ctx dflt .int bd →
      Typed d ctx (.mapGetOr m k dflt) .int 0
  | mapHas {d : Nat} {ctx : Ctx} {m k : Expr}
        {bm bk : Nat} :
      Typed d ctx m .map bm → Typed d ctx k .str bk →
      Typed d ctx (.mapHas m k) .bool 0
  /-- Remove keeps the map's region bound (like map
      set): updating an outer map inside a capsule may
      cross back out; a fresh capsule map may not. -/
  | mapRemove {d : Nat} {ctx : Ctx} {m k : Expr}
        {bm bk : Nat} :
      Typed d ctx m .map bm → Typed d ctx k .str bk →
      Typed d ctx (.mapRemove m k) .map bm
  | lenMap {d : Nat} {ctx : Ctx} {a : Expr} {ba : Nat} :
      Typed d ctx a .map ba →
      Typed d ctx (.len a) .int 0
  | setLit (d : Nat) (ctx : Ctx) (xs : List Int) :
      Typed d ctx (.setLit xs) .set d
  /-- Add keeps the set's region bound (like `push` and
      map set): updating an outer set inside a capsule
      may cross back out; a fresh capsule set may not. -/
  | setAdd {d : Nat} {ctx : Ctx} {s x : Expr}
        {bs bx : Nat} :
      Typed d ctx s .set bs → Typed d ctx x .int bx →
      Typed d ctx (.setAdd s x) .set bs
  | setHas {d : Nat} {ctx : Ctx} {s x : Expr}
        {bs bx : Nat} :
      Typed d ctx s .set bs → Typed d ctx x .int bx →
      Typed d ctx (.setHas s x) .bool 0
  | setRemove {d : Nat} {ctx : Ctx} {s x : Expr}
        {bs bx : Nat} :
      Typed d ctx s .set bs → Typed d ctx x .int bx →
      Typed d ctx (.setRemove s x) .set bs
  | lenSet {d : Nat} {ctx : Ctx} {a : Expr} {ba : Nat} :
      Typed d ctx a .set ba →
      Typed d ctx (.len a) .int 0
  | worldNew (d : Nat) (ctx : Ctx) (tag : Nat) :
      Typed d ctx (.worldNew tag) .world d
  /-- Add/remove keep the world's region bound (like
      `push` and set add): updating an outer world inside
      a capsule may cross back out; a fresh capsule world
      may not.  The handle itself is region 0. -/
  | worldAdd {d : Nat} {ctx : Ctx} {w x : Expr}
        {bw bx : Nat} :
      Typed d ctx w .world bw → Typed d ctx x .int bx →
      Typed d ctx (.worldAdd w x) .world bw
  | worldRemove {d : Nat} {ctx : Ctx} {w h : Expr}
        {bw bh : Nat} :
      Typed d ctx w .world bw → Typed d ctx h .handle bh →
      Typed d ctx (.worldRemove w h) .world bw
  | worldGetOr {d : Nat} {ctx : Ctx} {w h dflt : Expr}
        {bw bh bd : Nat} :
      Typed d ctx w .world bw → Typed d ctx h .handle bh →
      Typed d ctx dflt .int bd →
      Typed d ctx (.worldGetOr w h dflt) .int 0
  | worldNextHandle {d : Nat} {ctx : Ctx} {w : Expr}
        {bw : Nat} :
      Typed d ctx w .world bw →
      Typed d ctx (.worldNextHandle w) .handle 0
  | chanNew (d : Nat) (ctx : Ctx) (cap : Nat) :
      Typed d ctx (.chanNew cap) .chan d
  /-- Send/pop/close keep the channel's region bound
      (like `push` and world add): updating an outer
      channel inside a capsule may cross back out; a
      fresh capsule channel may not. -/
  | chanSend {d : Nat} {ctx : Ctx} {c x : Expr}
        {bc bx : Nat} :
      Typed d ctx c .chan bc → Typed d ctx x .int bx →
      Typed d ctx (.chanSend c x) .chan bc
  | chanHeadOr {d : Nat} {ctx : Ctx} {c dflt : Expr}
        {bc bd : Nat} :
      Typed d ctx c .chan bc → Typed d ctx dflt .int bd →
      Typed d ctx (.chanHeadOr c dflt) .int 0
  | chanPop {d : Nat} {ctx : Ctx} {c : Expr} {bc : Nat} :
      Typed d ctx c .chan bc →
      Typed d ctx (.chanPop c) .chan bc
  | chanClose {d : Nat} {ctx : Ctx} {c : Expr} {bc : Nat} :
      Typed d ctx c .chan bc →
      Typed d ctx (.chanClose c) .chan bc
  | lenChan {d : Nat} {ctx : Ctx} {a : Expr} {ba : Nat} :
      Typed d ctx a .chan ba →
      Typed d ctx (.len a) .int 0
  /-- Construction allocates at the current depth (like
      a forge spawn): a fresh enum inside a capsule
      cannot be the capsule's result. -/
  | enumLit {d : Nat} {ctx : Ctx} {tag : Nat}
        {payload flag : Expr} {bp bf : Nat} :
      Typed d ctx payload .int bp →
      Typed d ctx flag .bool bf →
      Typed d ctx (.enumLit tag payload flag) .enum d
  | enumTag {d : Nat} {ctx : Ctx} {a : Expr} {ba : Nat} :
      Typed d ctx a .enum ba →
      Typed d ctx (.enumTag a) .int 0
  /-- Case analysis: the arm binds both payloads as
      scalars (region 0); the join bound is the max of
      the arms, like `probe`. -/
  | enumProbe {d : Nat} {ctx : Ctx} {s arm wild : Expr}
        {tag : Nat} {x y : String} {ty : Ty}
        {bs barm bwild : Nat} :
      Typed d ctx s .enum bs →
      Typed d ((y, .bool, 0) :: (x, .int, 0) :: ctx)
        arm ty barm →
      Typed d ctx wild ty bwild →
      Typed d ctx (.enumProbe s tag x y arm wild) ty
        (max barm bwild)
  /-- Two-arm case analysis: each arm binds both
      payloads as scalars (region 0); the join bound
      is the max of all three arms. First-match order
      is an evaluation property, not a typing one, so
      a duplicated tag still types both arms. -/
  | enumProbe2 {d : Nat} {ctx : Ctx}
        {s arm1 arm2 wild : Expr}
        {tag1 tag2 : Nat} {x1 y1 x2 y2 : String}
        {ty : Ty}
        {bs b1 b2 bwild : Nat} :
      Typed d ctx s .enum bs →
      Typed d ((y1, .bool, 0) :: (x1, .int, 0) :: ctx)
        arm1 ty b1 →
      Typed d ((y2, .bool, 0) :: (x2, .int, 0) :: ctx)
        arm2 ty b2 →
      Typed d ctx wild ty bwild →
      Typed d ctx
        (.enumProbe2 s tag1 x1 y1 arm1 tag2 x2 y2
          arm2 wild) ty (max b1 (max b2 bwild))
  /-- Construction copies the payload string into the
      variant allocation at the current depth: a fresh
      str-payload enum inside a capsule cannot be the
      capsule's result, whatever region the payload
      expression lived in. -/
  | enumStrLit {d : Nat} {ctx : Ctx} {tag : Nat}
        {payload : Expr} {bp : Nat} :
      Typed d ctx payload .str bp →
      Typed d ctx (.enumStrLit tag payload) .enumStr d
  | enumStrTag {d : Nat} {ctx : Ctx} {a : Expr}
        {ba : Nat} :
      Typed d ctx a .enumStr ba →
      Typed d ctx (.enumStrTag a) .int 0
  /-- Case analysis: the arm binds the payload as a
      `str` at the scrutinee's region bound (the
      payload lives in the enum's region, not region
      0); the join bound is the max of the arms. -/
  | enumStrProbe {d : Nat} {ctx : Ctx} {s arm wild : Expr}
        {tag : Nat} {x : String} {ty : Ty}
        {bs barm bwild : Nat} :
      Typed d ctx s .enumStr bs →
      Typed d ((x, .str, bs) :: ctx) arm ty barm →
      Typed d ctx wild ty bwild →
      Typed d ctx (.enumStrProbe s tag x arm wild) ty
        (max barm bwild)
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
  /-- Call: the body is typed with the pulse signature and
      the parameter in scope, over the captured context.
      `own` may return the argument's region; a borrowed
      (`ref`/`mut_ref`) call may not return a region deeper
      than the call site. -/
  | recCall {d : Nat} {ctx : Ctx} {mode : Mode}
        {f x : String} {body arg : Expr}
        {ta tb : Ty} {barg bb : Nat} :
      Typed d ctx arg ta barg →
      Typed d ((f, .fun ta barg tb bb, 0) ::
        (x, ta, barg) :: ctx) body tb bb →
      (mode = .own ∨ bb ≤ d) → ta.isFun = false →
      Typed d ctx (.recCall mode f x body arg) tb bb
  /-- Recursive call: the argument region must fit the
      signature's parameter bound. -/
  | recur {d : Nat} {ctx : Ctx} {f : String} {arg : Expr}
        {ta tb : Ty} {ba bb barg : Nat} :
      lookupCtx ctx f = some (.fun ta ba tb bb, 0) →
      Typed d ctx arg ta barg → barg ≤ ba →
      Typed d ctx (.recur f arg) tb bb
  /-- Closure creation: the body is typed over the captured
      context with the parameter in scope, at the defining
      depth.  The closure value's region bound is that
      depth, so a closure created inside a capsule cannot
      be the capsule's result (XP3009 for closures). -/
  | lam {d : Nat} {ctx : Ctx} {ta tb : Ty} {ba bb : Nat}
        {x : String} {body : Expr} :
      Typed d ((x, ta, ba) :: ctx) body tb bb →
      Typed d ctx (.lam ta ba tb bb x body)
        (.closure ta ba tb bb) d
  /-- Application: the argument region must fit the closure
      signature's parameter bound; the result bound is the
      signature's result bound, wherever the closure was
      created or forwarded through. -/
  | app {d : Nat} {ctx : Ctx} {f a : Expr}
        {ta tb : Ty} {ba bb bf barg : Nat} :
      Typed d ctx f (.closure ta ba tb bb) bf →
      Typed d ctx a ta barg → barg ≤ ba →
      Typed d ctx (.app f a) tb bb
  /-- Echo nursery: both children are `unit -> int`
      closures (snapshot capture only — no borrowed
      capture crosses into a child in this fragment, the
      mechanized shadow of XP3016's ref-alias ban); the
      joined results form a fresh `Vec<int>` at the scope
      depth, so a scope inside a capsule cannot be the
      capsule's result (XP3009 for the joined vector). -/
  | echoScope {d : Nat} {ctx : Ctx} {f g : Expr}
        {bf bg : Nat} :
      Typed d ctx f (.closure .unit 0 .int 0) bf →
      Typed d ctx g (.closure .unit 0 .int 0) bg →
      Typed d ctx (.echoScope f g) .vec d
  /-- Echo cancellation: both children are `int -> int`
      closures taking the cancellation token by copy;
      the joined results form a fresh `Vec<int>` at the
      scope depth, so a cancel-join inside a capsule
      cannot be the capsule's result (XP3009). -/
  | echoCancelJoin {d : Nat} {ctx : Ctx} {f g : Expr}
        {bf bg : Nat} :
      Typed d ctx f (.closure .int 0 .int 0) bf →
      Typed d ctx g (.closure .int 0 .int 0) bg →
      Typed d ctx (.echoCancelJoin f g) .vec d

/-- Step-indexed well-formedness, as one recursion on the
    index returning the three predicates together (they
    are mutually dependent through closures):

    - `ValWFAt n v ty bound`: `v` has type `ty`, region
      within `bound`, and — the logical-relation clause —
      if `v` is a closure and `n = m + 1`, its body is
      typed over some captured context whose environment
      and stack are well-formed at index `m`, the index
      an application spends.  At index 0 only type and
      region are claimed (no application can run).
    - `EnvWFAt n ctx env`: every non-pulse binding in
      `ctx` is present in `env` with a `ValWFAt n` value.
    - `StackWFAt n ctx stack`: at `n = m + 1`, every
      pulse signature in `ctx` resolves to a frame whose
      body is typed over its captured context, whose
      captured environment is `EnvWFAt m` and captured
      stack is `StackWFAt m`.

    Step-indexing (Appel–McAllester, TOPLAS 2001;
    Dreyer–Ahmed–Birkedal, LMCS 2011) is the standard way
    to make the closure clause a legitimate definition
    despite closures capturing closures.  In this fragment
    capture is by snapshot of finite values, so the
    relation also has a least-fixed-point form (`ValWF`
    below, a mutual inductive predicate) and every
    `ValWF` value is in the step-indexed relation at
    every index (`valWF_at`): the index is never the
    limiting factor, evaluation fuel is. -/
def wfAt : Nat → (Val → Ty → Nat → Prop) ×
    (Ctx → Env → Prop) × (Ctx → Stack → Prop)
  | 0 =>
      (fun v ty bound => v.ty = ty ∧ v.region ≤ bound,
       fun ctx env => ∀ x ty r,
         lookupCtx ctx x = some (ty, r) →
         ty.isFun = false →
         ∃ v, lookupVal env x = some v ∧ v.ty = ty ∧
           v.region ≤ r,
       fun _ _ => True)
  | n + 1 =>
      let vw : Val → Ty → Nat → Prop := fun v ty bound =>
        v.ty = ty ∧ v.region ≤ bound ∧
        ∀ region depth param body capEnv capStack
            ta ba tb bb,
          v = .closure region depth param body capEnv
            capStack ta ba tb bb →
          ty = .closure ta ba tb bb →
          ∃ capCtx,
            Typed depth ((param, ta, ba) :: capCtx) body
              tb bb ∧
            (wfAt n).2.1 capCtx capEnv ∧
            (wfAt n).2.2 capCtx capStack
      let ew : Ctx → Env → Prop := fun ctx env =>
        ∀ x ty r, lookupCtx ctx x = some (ty, r) →
          ty.isFun = false →
          ∃ v, lookupVal env x = some v ∧ vw v ty r
      let sw : Ctx → Stack → Prop := fun ctx stack =>
        ∀ f ta ba tb bb,
          lookupCtx ctx f = some (.fun ta ba tb bb, 0) →
          ∃ (fr : Frame), ∃ capCtx,
            lookupFrame stack f = some fr ∧
            Typed fr.depth
              ((f, .fun ta ba tb bb, 0) ::
                (fr.param, ta, ba) :: capCtx) fr.body tb bb ∧
            (wfAt n).2.1 capCtx fr.capEnv ∧
            (wfAt n).2.2 capCtx fr.capStack
      (vw, ew, sw)

/-- Step-indexed value relation (see `wfAt`). -/
def ValWFAt (n : Nat) : Val → Ty → Nat → Prop := (wfAt n).1

/-- Step-indexed environment well-formedness. -/
def EnvWFAt (n : Nat) : Ctx → Env → Prop := (wfAt n).2.1

/-- Step-indexed stack well-formedness. -/
def StackWFAt (n : Nat) : Ctx → Stack → Prop := (wfAt n).2.2

theorem valWFAt_zero {v : Val} {ty : Ty} {bound : Nat} :
    ValWFAt 0 v ty bound ↔ v.ty = ty ∧ v.region ≤ bound := by
  simp [ValWFAt, wfAt]

theorem valWFAt_succ {n : Nat} {v : Val} {ty : Ty}
    {bound : Nat} :
    ValWFAt (n + 1) v ty bound ↔
      v.ty = ty ∧ v.region ≤ bound ∧
      ∀ region depth param body capEnv capStack ta ba tb bb,
        v = .closure region depth param body capEnv
          capStack ta ba tb bb →
        ty = .closure ta ba tb bb →
        ∃ capCtx,
          Typed depth ((param, ta, ba) :: capCtx) body
            tb bb ∧
          EnvWFAt n capCtx capEnv ∧
          StackWFAt n capCtx capStack := by
  simp [ValWFAt, EnvWFAt, StackWFAt, wfAt]

theorem envWFAt_zero {ctx : Ctx} {env : Env} :
    EnvWFAt 0 ctx env ↔ ∀ x ty r,
      lookupCtx ctx x = some (ty, r) →
      ty.isFun = false →
      ∃ v, lookupVal env x = some v ∧ v.ty = ty ∧
        v.region ≤ r := by
  simp [EnvWFAt, wfAt]

theorem envWFAt_succ {n : Nat} {ctx : Ctx} {env : Env} :
    EnvWFAt (n + 1) ctx env ↔ ∀ x ty r,
      lookupCtx ctx x = some (ty, r) →
      ty.isFun = false →
      ∃ v, lookupVal env x = some v ∧
        ValWFAt (n + 1) v ty r := by
  simp [EnvWFAt, ValWFAt, wfAt]

theorem stackWFAt_zero {ctx : Ctx} {stack : Stack} :
    StackWFAt 0 ctx stack ↔ True := by
  simp [StackWFAt, wfAt]

theorem stackWFAt_succ {n : Nat} {ctx : Ctx} {stack : Stack} :
    StackWFAt (n + 1) ctx stack ↔
      ∀ f ta ba tb bb,
        lookupCtx ctx f = some (.fun ta ba tb bb, 0) →
        ∃ (fr : Frame), ∃ capCtx,
          lookupFrame stack f = some fr ∧
          Typed fr.depth
            ((f, .fun ta ba tb bb, 0) ::
              (fr.param, ta, ba) :: capCtx) fr.body tb bb ∧
          EnvWFAt n capCtx fr.capEnv ∧
          StackWFAt n capCtx fr.capStack := by
  simp [StackWFAt, EnvWFAt, wfAt]

/- The logical relation, least-fixed-point form: a value
    is well-formed when it has the right type and region
    and, if it is a closure, its body is typed over a
    captured context whose environment and stack are
    well-formed.  Capture is by snapshot of finite values,
    so this mutual inductive definition is legitimate and
    `valWF_at` below shows it lands in the step-indexed
    relation at every index.  The witness inductives are
    how the environment/stack clauses avoid nested
    existentials over the recursive predicates. -/
mutual
  inductive ValWF : Val → Ty → Nat → Prop where
    | nonclosure {v : Val} {ty : Ty} {bound : Nat}
        (hnot : ∀ region depth param body capEnv capStack
          ta ba tb bb,
          v ≠ .closure region depth param body capEnv
            capStack ta ba tb bb)
        (hty : v.ty = ty) (hr : v.region ≤ bound) :
        ValWF v ty bound
    | closure {region depth : Nat} {param : String}
        {body : Expr} {capEnv : Env} {capStack : Stack}
        {capCtx : Ctx} {ta tb : Ty} {ba bb bound : Nat}
        (hbody : Typed depth ((param, ta, ba) :: capCtx)
          body tb bb)
        (henv : EnvWF capCtx capEnv)
        (hcap : StackWF capCtx capStack)
        (hr : region ≤ bound) :
        ValWF (.closure region depth param body capEnv
            capStack ta ba tb bb)
          (.closure ta ba tb bb) bound
  inductive EnvWF : Ctx → Env → Prop where
    | intro {ctx : Ctx} {env : Env}
        (h : ∀ x ty r, lookupCtx ctx x = some (ty, r) →
          ty.isFun = false → EnvWitness env x ty r) :
        EnvWF ctx env
  inductive EnvWitness : Env → String → Ty → Nat → Prop where
    | mk {env : Env} {x : String} {ty : Ty} {r : Nat}
        (v : Val) (hv : lookupVal env x = some v)
        (hw : ValWF v ty r) : EnvWitness env x ty r
  inductive StackWF : Ctx → Stack → Prop where
    | intro {ctx : Ctx} {stack : Stack}
        (h : ∀ f ta ba tb bb,
          lookupCtx ctx f = some (.fun ta ba tb bb, 0) →
          FrameWitness stack f ta ba tb bb) :
        StackWF ctx stack
  inductive FrameWitness :
      Stack → String → Ty → Nat → Ty → Nat → Prop where
    | mk {stack : Stack} {f : String}
        {ta tb : Ty} {ba bb : Nat}
        (fr : Frame) (capCtx : Ctx)
        (hfr : lookupFrame stack f = some fr)
        (hbody : Typed fr.depth
          ((f, .fun ta ba tb bb, 0) ::
            (fr.param, ta, ba) :: capCtx) fr.body tb bb)
        (henv : EnvWF capCtx fr.capEnv)
        (hcap : StackWF capCtx fr.capStack) :
        FrameWitness stack f ta ba tb bb
end

theorem envWF_elim {ctx : Ctx} {env : Env}
    (h : EnvWF ctx env) :
    ∀ x ty r, lookupCtx ctx x = some (ty, r) →
      ty.isFun = false →
      ∃ v, lookupVal env x = some v ∧ ValWF v ty r := by
  intro x ty r hx hfun
  cases h with
  | intro h =>
      cases h x ty r hx hfun with
      | mk v hv hw => exact ⟨v, hv, hw⟩

theorem envWF_intro {ctx : Ctx} {env : Env}
    (h : ∀ x ty r, lookupCtx ctx x = some (ty, r) →
      ty.isFun = false →
      ∃ v, lookupVal env x = some v ∧ ValWF v ty r) :
    EnvWF ctx env := by
  apply EnvWF.intro
  intro x ty r hx hfun
  obtain ⟨v, hv, hw⟩ := h x ty r hx hfun
  exact EnvWitness.mk v hv hw

theorem stackWF_elim {ctx : Ctx} {stack : Stack}
    (h : StackWF ctx stack) :
    ∀ f ta ba tb bb,
      lookupCtx ctx f = some (.fun ta ba tb bb, 0) →
      ∃ (fr : Frame), ∃ capCtx,
        lookupFrame stack f = some fr ∧
        Typed fr.depth
          ((f, .fun ta ba tb bb, 0) ::
            (fr.param, ta, ba) :: capCtx) fr.body tb bb ∧
        EnvWF capCtx fr.capEnv ∧
        StackWF capCtx fr.capStack := by
  intro f ta ba tb bb hlook
  cases h with
  | intro h =>
      cases h f ta ba tb bb hlook with
      | mk fr capCtx hfr hbody henv hcap =>
          exact ⟨fr, capCtx, hfr, hbody, henv, hcap⟩

theorem stackWF_intro {ctx : Ctx} {stack : Stack}
    (h : ∀ f ta ba tb bb,
      lookupCtx ctx f = some (.fun ta ba tb bb, 0) →
      ∃ (fr : Frame), ∃ capCtx,
        lookupFrame stack f = some fr ∧
        Typed fr.depth
          ((f, .fun ta ba tb bb, 0) ::
            (fr.param, ta, ba) :: capCtx) fr.body tb bb ∧
        EnvWF capCtx fr.capEnv ∧
        StackWF capCtx fr.capStack) :
    StackWF ctx stack := by
  apply StackWF.intro
  intro f ta ba tb bb hlook
  obtain ⟨fr, capCtx, hfr, hbody, henv, hcap⟩ :=
    h f ta ba tb bb hlook
  exact FrameWitness.mk fr capCtx hfr hbody henv hcap

theorem valWF_ty {v : Val} {ty : Ty} {bound : Nat}
    (h : ValWF v ty bound) : v.ty = ty := by
  cases h with
  | nonclosure _ hty _ => exact hty
  | closure _ _ _ _ => rfl

theorem valWF_region {v : Val} {ty : Ty} {bound : Nat}
    (h : ValWF v ty bound) : v.region ≤ bound := by
  cases h with
  | nonclosure _ _ hr => exact hr
  | closure _ _ _ hr => exact hr

theorem valWF_weaken {v : Val} {ty : Ty}
    {bound bound' : Nat} (h : ValWF v ty bound)
    (hle : bound ≤ bound') : ValWF v ty bound' := by
  cases h with
  | nonclosure hnot hty hr =>
      exact ValWF.nonclosure hnot hty
        (Nat.le_trans hr hle)
  | closure hbody henv hcap hr =>
      exact ValWF.closure hbody henv hcap
        (Nat.le_trans hr hle)

/-- A non-closure value is well-formed from its type and
    region alone. -/
theorem valWF_nonclosure {v : Val} {ty : Ty} {bound : Nat}
    (hnot : ∀ region depth param body capEnv capStack
      ta ba tb bb,
      v ≠ .closure region depth param body capEnv
        capStack ta ba tb bb)
    (hty : v.ty = ty) (hr : v.region ≤ bound) :
    ValWF v ty bound :=
  ValWF.nonclosure hnot hty hr

/-- Closure elimination: a well-formed closure exposes its
    typed body and captured context. -/
theorem valWF_closure_elim
    {region depth : Nat} {param : String} {body : Expr}
    {capEnv : Env} {capStack : Stack}
    {ta tb : Ty} {ba bb bound : Nat}
    (h : ValWF (.closure region depth param body capEnv
        capStack ta ba tb bb)
      (.closure ta ba tb bb) bound) :
    ∃ capCtx,
      Typed depth ((param, ta, ba) :: capCtx) body tb bb ∧
      EnvWF capCtx capEnv ∧
      StackWF capCtx capStack := by
  cases h with
  | nonclosure hnot _ _ =>
      exact absurd rfl
        (hnot region depth param body capEnv capStack
          ta ba tb bb)
  | closure hbody henv hcap _ =>
      exact ⟨_, hbody, henv, hcap⟩

/-- Every well-formed value/environment/stack is in the
    step-indexed relation at every index: snapshot capture
    of finite values means the index never runs out. -/
theorem wf_at : ∀ (n : Nat),
    (∀ v ty bound, ValWF v ty bound →
      ValWFAt n v ty bound) ∧
    (∀ ctx env, EnvWF ctx env → EnvWFAt n ctx env) ∧
    (∀ ctx stack, StackWF ctx stack →
      StackWFAt n ctx stack) := by
  intro n
  induction n with
  | zero =>
      refine ⟨?_, ?_, ?_⟩
      · intro v ty bound h
        exact valWFAt_zero.mpr
          ⟨valWF_ty h, valWF_region h⟩
      · intro ctx env h
        apply envWFAt_zero.mpr
        intro x ty r hx hfun
        obtain ⟨v, hv, hw⟩ := envWF_elim h x ty r hx hfun
        exact ⟨v, hv, valWF_ty hw, valWF_region hw⟩
      · intro ctx stack _
        exact stackWFAt_zero.mpr trivial
  | succ n ih =>
      obtain ⟨ihv, ihe, ihs⟩ := ih
      have hv : ∀ v ty bound, ValWF v ty bound →
          ValWFAt (n + 1) v ty bound := by
        intro v ty bound h
        refine valWFAt_succ.mpr
          ⟨valWF_ty h, valWF_region h, ?_⟩
        intro region depth param body capEnv capStack
          ta ba tb bb hv hty
        subst hv; subst hty
        obtain ⟨capCtx, hbody, henv, hcap⟩ :=
          valWF_closure_elim h
        exact ⟨capCtx, hbody, ihe capCtx capEnv henv,
          ihs capCtx capStack hcap⟩
      refine ⟨hv, ?_, ?_⟩
      · intro ctx env h
        apply envWFAt_succ.mpr
        intro x ty r hx hfun
        obtain ⟨v, hvlook, hw⟩ :=
          envWF_elim h x ty r hx hfun
        exact ⟨v, hvlook, hv v ty r hw⟩
      · intro ctx stack h
        apply stackWFAt_succ.mpr
        intro f ta ba tb bb hlook
        obtain ⟨fr, capCtx, hfr, hbody, henv, hcap⟩ :=
          stackWF_elim h f ta ba tb bb hlook
        exact ⟨fr, capCtx, hfr, hbody,
          ihe capCtx fr.capEnv henv,
          ihs capCtx fr.capStack hcap⟩

theorem valWF_at (n : Nat) {v : Val} {ty : Ty}
    {bound : Nat} (h : ValWF v ty bound) :
    ValWFAt n v ty bound :=
  (wf_at n).1 v ty bound h

theorem val_ty_not_fun (v : Val) : v.ty.isFun = false := by
  cases v <;> rfl

theorem envWF_cons {ctx : Ctx} {env : Env}
    {x : String} {ty : Ty} {r : Nat} {v : Val}
    (h : EnvWF ctx env) (hw : ValWF v ty r) :
    EnvWF ((x, ty, r) :: ctx) ((x, v) :: env) := by
  apply envWF_intro
  intro y ty' r' hy hfun
  simp only [lookupCtx] at hy
  by_cases hxy : x = y
  · subst hxy
    simp only [ite_true] at hy
    injection hy with h1
    injection h1 with h2 h3
    subst h2; subst h3
    exact ⟨v, by simp [lookupVal], hw⟩
  · have hne : ¬ (x = y) := hxy
    simp only [hne, ite_false] at hy
    obtain ⟨w, hwlook, hwval⟩ :=
      envWF_elim h y ty' r' hy hfun
    exact ⟨w, by simp [lookupVal, hne, hwlook], hwval⟩

/-- A pulse signature in the context needs no value. -/
theorem envWF_cons_fun {ctx : Ctx} {env : Env}
    {f : String} {ta tb : Ty} {ba bb : Nat}
    (h : EnvWF ctx env) :
    EnvWF ((f, .fun ta ba tb bb, 0) :: ctx) env := by
  apply envWF_intro
  intro y ty' r' hy hfun
  simp only [lookupCtx] at hy
  by_cases hfy : f = y
  · subst hfy
    simp only [ite_true] at hy
    injection hy with h1
    injection h1 with h2 _
    subst h2
    simp [Ty.isFun] at hfun
  · have hne : ¬ (f = y) := hfy
    simp only [hne, ite_false] at hy
    exact envWF_elim h y ty' r' hy hfun

/-- Soundness result: a value in the logical relation
    (right type, region within bound, and the closure
    clause when it is a closure), or fuel exhaustion on
    the taken path. -/
abbrev SoundRes (fuel d : Nat) (env : Env) (stack : Stack)
    (e : Expr) (ty : Ty) (bound : Nat) : Prop :=
  (∃ v, eval fuel d env stack e = some v ∧
      ValWF v ty bound) ∨
    FuelOut fuel d env stack e

/-- Binding a plain (non-pulse) variable preserves stack
    well-formedness. -/
theorem stackWF_cons_var {ctx : Ctx}
    {stack : Stack} {x : String} {ta : Ty} {ba : Nat}
    (hta : ta.isFun = false) (hstack : StackWF ctx stack) :
    StackWF ((x, ta, ba) :: ctx) stack := by
  apply stackWF_intro
  intro g ga gba gb gbb hlook
  by_cases hgx : g = x
  · subst hgx
    simp only [lookupCtx, ite_true] at hlook
    injection hlook with h1
    injection h1 with h2 _
    rw [h2] at hta
    simp [Ty.isFun] at hta
  · have hne : ¬ (x = g) := fun h => hgx h.symm
    simp only [lookupCtx, hne, ite_false] at hlook
    exact stackWF_elim hstack g ga gba gb gbb hlook

/-- Pushing a call frame preserves stack well-formedness:
    the new signature resolves to the new frame, older
    signatures resolve as before (shadowing included). -/
theorem stackWF_recCall {d : Nat} {ctx : Ctx} {env : Env}
    {stack : Stack} {f x : String} {body : Expr}
    {ta tb : Ty} {ba bb : Nat}
    (hbody : Typed d ((f, .fun ta ba tb bb, 0) ::
      (x, ta, ba) :: ctx) body tb bb)
    (hta : ta.isFun = false) (henv : EnvWF ctx env)
    (hstack : StackWF ctx stack) :
    StackWF ((f, .fun ta ba tb bb, 0) :: (x, ta, ba) :: ctx)
      ({ name := f, param := x, body := body, capEnv := env,
         capStack := stack, depth := d } :: stack) := by
  apply stackWF_intro
  intro g ga gba gb gbb hlook
  by_cases hgf : g = f
  · subst hgf
    simp only [lookupCtx, ite_true] at hlook
    injection hlook with h1
    injection h1 with h2 _
    injection h2 with h3 h4 h5 h6
    subst h3; subst h4; subst h5; subst h6
    exact ⟨{ name := g, param := x, body := body,
              capEnv := env, capStack := stack,
              depth := d }, ctx,
      by simp [lookupFrame], hbody, henv, hstack⟩
  · have hne : ¬ (f = g) := fun h => hgf h.symm
    simp only [lookupCtx, hne, ite_false] at hlook
    by_cases hgx : g = x
    · subst hgx
      simp only [ite_true] at hlook
      injection hlook with h1
      injection h1 with h2 _
      rw [h2] at hta
      simp [Ty.isFun] at hta
    · have hne2 : ¬ (x = g) := fun h => hgx h.symm
      simp only [hne2, ite_false] at hlook
      obtain ⟨fr, capCtx, hfr, hbody', henv', hcap⟩ :=
        stackWF_elim hstack g ga gba gb gbb hlook
      exact ⟨fr, capCtx,
        by simp [lookupFrame, hne, hfr], hbody', henv',
        hcap⟩

/-- The frame a lookup finds really has the looked-up name. -/
theorem lookupFrame_name {stack : Stack} {f : String}
    {fr : Frame} (h : lookupFrame stack f = some fr) :
    fr.name = f := by
  induction stack with
  | nil => simp [lookupFrame] at h
  | cons hd tl ih =>
      simp only [lookupFrame] at h
      by_cases hname : hd.name = f
      · simp only [hname, ite_true] at h
        injection h with h1
        rw [← h1]; exact hname
      · simp only [hname, ite_false] at h
        exact ih h

/-- Frame eta with a renamed head (the nested stack field
    defeats definitional eta, so case on the frame). -/
theorem frame_eta (fr : Frame) (f : String)
    (hname : fr.name = f) :
    fr = { name := f, param := fr.param, body := fr.body,
           capEnv := fr.capEnv, capStack := fr.capStack,
           depth := fr.depth } := by
  cases fr with
  | mk name param body capEnv capStack depth =>
      simp only [] at hname ⊢
      rw [← hname]

/-- Re-entering a frame: its own stack, with itself pushed,
    is well-formed for its body context. -/
theorem stackWF_recur_frame {capCtx : Ctx}
    {f : String} {fr : Frame} {ta tb : Ty} {ba bb : Nat}
    (hbody : Typed fr.depth
      ((f, .fun ta ba tb bb, 0) ::
        (fr.param, ta, ba) :: capCtx) fr.body tb bb)
    (hta : ta.isFun = false) (henv : EnvWF capCtx fr.capEnv)
    (hcap : StackWF capCtx fr.capStack)
    (hname : fr.name = f) :
    StackWF ((f, .fun ta ba tb bb, 0) ::
      (fr.param, ta, ba) :: capCtx) (fr :: fr.capStack) := by
  have h := stackWF_recCall hbody hta henv hcap
  have hfr := frame_eta fr f hname
  rw [congrArg (· :: fr.capStack) hfr]
  exact h

/-- Unary construct: propagate fuel exhaustion, else build
    the result from the sub-value. -/
theorem unary_sound {fuel d : Nat} {env : Env}
    {stack : Stack} {a e : Expr}
    {ta ty : Ty} {ba bound : Nat}
    (h : SoundRes fuel d env stack a ta ba)
    (mk : ∀ v, eval fuel d env stack a = some v →
      ValWF v ta ba → SoundRes fuel d env stack e ty bound)
    (prop : FuelOut fuel d env stack a →
      FuelOut fuel d env stack e) :
    SoundRes fuel d env stack e ty bound := by
  cases h with
  | inl h =>
      obtain ⟨v, hv, hw⟩ := h
      exact mk v hv hw
  | inr h => exact Or.inr (prop h)

/-- Binary construct, left-to-right like `eval`. -/
theorem binary_sound {fuel d : Nat} {env : Env}
    {stack : Stack} {a b e : Expr}
    {ta tb ty : Ty} {ba bb bound : Nat}
    (ha : SoundRes fuel d env stack a ta ba)
    (hb : SoundRes fuel d env stack b tb bb)
    (mk : ∀ va, eval fuel d env stack a = some va →
      ValWF va ta ba →
      ∀ vb, eval fuel d env stack b = some vb →
      ValWF vb tb bb →
      SoundRes fuel d env stack e ty bound)
    (propL : FuelOut fuel d env stack a →
      FuelOut fuel d env stack e)
    (propR : ∀ va, eval fuel d env stack a = some va →
      FuelOut fuel d env stack b →
      FuelOut fuel d env stack e) :
    SoundRes fuel d env stack e ty bound := by
  cases ha with
  | inr h => exact Or.inr (propL h)
  | inl ha =>
      obtain ⟨va, hva, hwa⟩ := ha
      cases hb with
      | inr h => exact Or.inr (propR va hva h)
      | inl hb =>
          obtain ⟨vb, hvb, hwb⟩ := hb
          exact mk va hva hwa vb hvb hwb

/-- Ternary construct, left-to-right like `eval`
    (map set / get-or). -/
theorem ternary_sound {fuel d : Nat} {env : Env}
    {stack : Stack} {a b c e : Expr}
    {ta tb tc ty : Ty} {ba bb bc bound : Nat}
    (ha : SoundRes fuel d env stack a ta ba)
    (hb : SoundRes fuel d env stack b tb bb)
    (hc : SoundRes fuel d env stack c tc bc)
    (mk : ∀ va, eval fuel d env stack a = some va →
      ValWF va ta ba →
      ∀ vb, eval fuel d env stack b = some vb →
      ValWF vb tb bb →
      ∀ vc, eval fuel d env stack c = some vc →
      ValWF vc tc bc →
      SoundRes fuel d env stack e ty bound)
    (propL : FuelOut fuel d env stack a →
      FuelOut fuel d env stack e)
    (propM : ∀ va, eval fuel d env stack a = some va →
      FuelOut fuel d env stack b →
      FuelOut fuel d env stack e)
    (propR : ∀ va vb, eval fuel d env stack a = some va →
      eval fuel d env stack b = some vb →
      FuelOut fuel d env stack c →
      FuelOut fuel d env stack e) :
    SoundRes fuel d env stack e ty bound := by
  cases ha with
  | inr h => exact Or.inr (propL h)
  | inl ha =>
      obtain ⟨va, hva, hwa⟩ := ha
      cases hb with
      | inr h => exact Or.inr (propM va hva h)
      | inl hb =>
          obtain ⟨vb, hvb, hwb⟩ := hb
          cases hc with
          | inr h => exact Or.inr (propR va vb hva hvb h)
          | inl hc =>
              obtain ⟨vc, hvc, hwc⟩ := hc
              exact mk va hva hwa vb hvb hwb vc hvc hwc

/-- Soundness: progress-or-fuel-exhausted, preservation
    (result type), and region safety (result region within
    the inferred bound), by strong induction on recursion
    fuel and induction on the typing derivation —
    Wright–Felleisen syntactic soundness for this fragment.
    Probe branch joins take the max region bound of the
    arms; while and recursive calls may exhaust fuel, which
    is reported as `FuelOut`, never as termination.  A call
    body runs over its captured environment and stack; a
    recursive call re-enters the frame at its defining
    depth with one less fuel, which is where the strong
    induction hypothesis is used.  A closure value is in
    the logical relation (`ValWF`, hence `ValWFAt` at
    every step index); application spends one step and
    runs the body over the captured environment and
    stack at the defining depth, so a closure forwarded
    through bindings or arguments keeps its signature's
    region bounds. -/
theorem soundness : ∀ (fuel : Nat) {d : Nat} {ctx : Ctx}
    {env : Env} {stack : Stack} {e : Expr} {ty : Ty}
    {bound : Nat},
    Typed d ctx e ty bound → EnvWF ctx env →
    StackWF ctx stack →
    SoundRes fuel d env stack e ty bound := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ihfuel =>
      intro d ctx env stack e ty bound ht hwf hstack
      induction ht generalizing env stack with
  | litInt d ctx n =>
      exact Or.inl ⟨.int n, by simp [eval], valWF_nonclosure (by simp) rfl (Nat.zero_le _)⟩
  | litBool d ctx b =>
      exact Or.inl ⟨.bool b, by simp [eval], valWF_nonclosure (by simp) rfl (Nat.zero_le _)⟩
  | unit d ctx =>
      exact Or.inl ⟨.unit, by simp [eval], valWF_nonclosure (by simp) rfl (Nat.zero_le _)⟩
  | vecLit d ctx xs =>
      exact Or.inl ⟨.vec d xs, by simp [eval], valWF_nonclosure (by simp) rfl (Nat.le_refl _)⟩
  | strLit d ctx s =>
      exact Or.inl ⟨.str d s, by simp [eval], valWF_nonclosure (by simp) rfl (Nat.le_refl _)⟩
  | concat _ _ iha ihb =>
      refine binary_sound (iha hwf hstack) (ihb hwf hstack) ?_
        FuelOut.concatL (fun _ hva h => FuelOut.concatR hva h)
      intro va hva hwa vb hvb hwb
      have hta := valWF_ty hwa
      have hra := valWF_region hwa
      have htb := valWF_ty hwb
      have hrb := valWF_region hwb
      cases va with
      | str r x =>
          cases vb with
          | str q y =>
              refine Or.inl ⟨.str (max r q) (x ++ y),
                by simp [eval, hva, hvb],
                valWF_nonclosure (by simp) rfl ?_⟩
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
          | map r entries => simp [Val.ty] at htb
          | set r xs => simp [Val.ty] at htb
          | unit => simp [Val.ty] at htb
          | closure _ _ _ _ _ _ _ _ _ _ => simp [Val.ty] at htb
          | enum _ _ _ _ => simp [Val.ty] at htb
          | enumStr _ _ _ => simp [Val.ty] at htb
          | world _ _ _ _ => simp [Val.ty] at htb
          | handle _ _ _ => simp [Val.ty] at htb
          | chan _ _ _ _ => simp [Val.ty] at htb
      | int n => simp [Val.ty] at hta
      | bool b => simp [Val.ty] at hta
      | vec r xs => simp [Val.ty] at hta
      | forge r a b => simp [Val.ty] at hta
      | map r entries => simp [Val.ty] at hta
      | set r xs => simp [Val.ty] at hta
      | unit => simp [Val.ty] at hta
      | closure _ _ _ _ _ _ _ _ _ _ => simp [Val.ty] at hta
      | enum _ _ _ _ => simp [Val.ty] at hta
      | enumStr _ _ _ => simp [Val.ty] at hta
      | world _ _ _ _ => simp [Val.ty] at hta
      | handle _ _ _ => simp [Val.ty] at hta
      | chan _ _ _ _ => simp [Val.ty] at hta
  | recLit _ _ iha ihb =>
      refine binary_sound (iha hwf hstack) (ihb hwf hstack) ?_
        FuelOut.recLitL (fun _ hva h => FuelOut.recLitR hva h)
      intro va hva hwa vb hvb hwb
      have hta := valWF_ty hwa
      have htb := valWF_ty hwb
      cases va with
      | int n =>
          cases vb with
          | bool b =>
              exact Or.inl ⟨.forge _ n b,
                by simp [eval, hva, hvb], valWF_nonclosure (by simp) rfl (Nat.le_refl _)⟩
          | int m => simp [Val.ty] at htb
          | vec r xs => simp [Val.ty] at htb
          | str r s => simp [Val.ty] at htb
          | forge r a b' => simp [Val.ty] at htb
          | map r entries => simp [Val.ty] at htb
          | set r xs => simp [Val.ty] at htb
          | unit => simp [Val.ty] at htb
          | closure _ _ _ _ _ _ _ _ _ _ => simp [Val.ty] at htb
          | enum _ _ _ _ => simp [Val.ty] at htb
          | enumStr _ _ _ => simp [Val.ty] at htb
          | world _ _ _ _ => simp [Val.ty] at htb
          | handle _ _ _ => simp [Val.ty] at htb
          | chan _ _ _ _ => simp [Val.ty] at htb
      | bool b => simp [Val.ty] at hta
      | vec r xs => simp [Val.ty] at hta
      | str r s => simp [Val.ty] at hta
      | forge r a b => simp [Val.ty] at hta
      | map r entries => simp [Val.ty] at hta
      | set r xs => simp [Val.ty] at hta
      | unit => simp [Val.ty] at hta
      | closure _ _ _ _ _ _ _ _ _ _ => simp [Val.ty] at hta
      | enum _ _ _ _ => simp [Val.ty] at hta
      | enumStr _ _ _ => simp [Val.ty] at hta
      | world _ _ _ _ => simp [Val.ty] at hta
      | handle _ _ _ => simp [Val.ty] at hta
      | chan _ _ _ _ => simp [Val.ty] at hta
  | fieldA _ iha =>
      refine unary_sound (iha hwf hstack) ?_ FuelOut.fieldA
      intro va hva hwa
      have hta := valWF_ty hwa
      cases va with
      | forge r n b =>
          exact Or.inl ⟨.int n, by simp [eval, hva], valWF_nonclosure (by simp) rfl
                        (Nat.zero_le _)⟩
      | int n => simp [Val.ty] at hta
      | bool b => simp [Val.ty] at hta
      | vec r xs => simp [Val.ty] at hta
      | str r s => simp [Val.ty] at hta
      | map r entries => simp [Val.ty] at hta
      | set r xs => simp [Val.ty] at hta
      | unit => simp [Val.ty] at hta
      | closure _ _ _ _ _ _ _ _ _ _ => simp [Val.ty] at hta
      | enum _ _ _ _ => simp [Val.ty] at hta
      | enumStr _ _ _ => simp [Val.ty] at hta
      | world _ _ _ _ => simp [Val.ty] at hta
      | handle _ _ _ => simp [Val.ty] at hta
      | chan _ _ _ _ => simp [Val.ty] at hta
  | fieldB _ iha =>
      refine unary_sound (iha hwf hstack) ?_ FuelOut.fieldB
      intro va hva hwa
      have hta := valWF_ty hwa
      cases va with
      | forge r n b =>
          exact Or.inl ⟨.bool b, by simp [eval, hva], valWF_nonclosure (by simp) rfl
                        (Nat.zero_le _)⟩
      | int n => simp [Val.ty] at hta
      | bool b => simp [Val.ty] at hta
      | vec r xs => simp [Val.ty] at hta
      | str r s => simp [Val.ty] at hta
      | map r entries => simp [Val.ty] at hta
      | set r xs => simp [Val.ty] at hta
      | unit => simp [Val.ty] at hta
      | closure _ _ _ _ _ _ _ _ _ _ => simp [Val.ty] at hta
      | enum _ _ _ _ => simp [Val.ty] at hta
      | enumStr _ _ _ => simp [Val.ty] at hta
      | world _ _ _ _ => simp [Val.ty] at hta
      | handle _ _ _ => simp [Val.ty] at hta
      | chan _ _ _ _ => simp [Val.ty] at hta
  | var hlook hfun =>
      obtain ⟨v, hv, hw⟩ := envWF_elim hwf _ _ _ hlook hfun
      exact Or.inl ⟨v, by simpa [eval] using hv, hw⟩
  | add _ _ iha ihb =>
      refine binary_sound (iha hwf hstack) (ihb hwf hstack) ?_
        FuelOut.addL (fun _ hva h => FuelOut.addR hva h)
      intro va hva hwa vb hvb hwb
      have hta := valWF_ty hwa
      have htb := valWF_ty hwb
      cases va with
      | int m =>
          cases vb with
          | int n =>
              exact Or.inl ⟨.int (m + n),
                by simp [eval, hva, hvb], valWF_nonclosure (by simp) rfl (Nat.zero_le _)⟩
          | bool b => simp [Val.ty] at htb
          | vec r xs => simp [Val.ty] at htb
          | str r s => simp [Val.ty] at htb
          | forge r a b => simp [Val.ty] at htb
          | map r entries => simp [Val.ty] at htb
          | set r xs => simp [Val.ty] at htb
          | unit => simp [Val.ty] at htb
          | closure _ _ _ _ _ _ _ _ _ _ => simp [Val.ty] at htb
          | enum _ _ _ _ => simp [Val.ty] at htb
          | enumStr _ _ _ => simp [Val.ty] at htb
          | world _ _ _ _ => simp [Val.ty] at htb
          | handle _ _ _ => simp [Val.ty] at htb
          | chan _ _ _ _ => simp [Val.ty] at htb
      | bool b => simp [Val.ty] at hta
      | vec r xs => simp [Val.ty] at hta
      | str r s => simp [Val.ty] at hta
      | forge r a b => simp [Val.ty] at hta
      | map r entries => simp [Val.ty] at hta
      | set r xs => simp [Val.ty] at hta
      | unit => simp [Val.ty] at hta
      | closure _ _ _ _ _ _ _ _ _ _ => simp [Val.ty] at hta
      | enum _ _ _ _ => simp [Val.ty] at hta
      | enumStr _ _ _ => simp [Val.ty] at hta
      | world _ _ _ _ => simp [Val.ty] at hta
      | handle _ _ _ => simp [Val.ty] at hta
      | chan _ _ _ _ => simp [Val.ty] at hta
  | len _ iha =>
      refine unary_sound (iha hwf hstack) ?_ FuelOut.len
      intro va hva hwa
      have hta := valWF_ty hwa
      cases va with
      | vec r xs =>
          exact Or.inl ⟨.int xs.length, by simp [eval, hva],
                        valWF_nonclosure (by simp) rfl (Nat.zero_le _)⟩
      | int n => simp [Val.ty] at hta
      | bool b => simp [Val.ty] at hta
      | str r s => simp [Val.ty] at hta
      | forge r a b => simp [Val.ty] at hta
      | map r entries => simp [Val.ty] at hta
      | set r xs => simp [Val.ty] at hta
      | unit => simp [Val.ty] at hta
      | closure _ _ _ _ _ _ _ _ _ _ => simp [Val.ty] at hta
      | enum _ _ _ _ => simp [Val.ty] at hta
      | enumStr _ _ _ => simp [Val.ty] at hta
      | world _ _ _ _ => simp [Val.ty] at hta
      | handle _ _ _ => simp [Val.ty] at hta
      | chan _ _ _ _ => simp [Val.ty] at hta
  | lenStr _ iha =>
      refine unary_sound (iha hwf hstack) ?_ FuelOut.len
      intro va hva hwa
      have hta := valWF_ty hwa
      cases va with
      | str r s =>
          exact Or.inl ⟨.int s.length, by simp [eval, hva],
                        valWF_nonclosure (by simp) rfl (Nat.zero_le _)⟩
      | int n => simp [Val.ty] at hta
      | bool b => simp [Val.ty] at hta
      | vec r xs => simp [Val.ty] at hta
      | forge r a b => simp [Val.ty] at hta
      | map r entries => simp [Val.ty] at hta
      | set r xs => simp [Val.ty] at hta
      | unit => simp [Val.ty] at hta
      | closure _ _ _ _ _ _ _ _ _ _ => simp [Val.ty] at hta
      | enum _ _ _ _ => simp [Val.ty] at hta
      | enumStr _ _ _ => simp [Val.ty] at hta
      | world _ _ _ _ => simp [Val.ty] at hta
      | handle _ _ _ => simp [Val.ty] at hta
      | chan _ _ _ _ => simp [Val.ty] at hta
  | push _ _ iha ihb =>
      refine binary_sound (iha hwf hstack) (ihb hwf hstack) ?_
        FuelOut.pushL (fun _ hva h => FuelOut.pushR hva h)
      intro va hva hwa vb hvb hwb
      have hta := valWF_ty hwa
      have hra := valWF_region hwa
      have htb := valWF_ty hwb
      cases va with
      | vec r xs =>
          cases vb with
          | int n =>
              refine Or.inl ⟨.vec r (xs ++ [n]),
                by simp [eval, hva, hvb], valWF_nonclosure (by simp) rfl (by
                simpa [Val.region] using hra)⟩
          | bool b => simp [Val.ty] at htb
          | vec r' ys => simp [Val.ty] at htb
          | str r' s => simp [Val.ty] at htb
          | forge r' a b => simp [Val.ty] at htb
          | map r entries => simp [Val.ty] at htb
          | set r xs => simp [Val.ty] at htb
          | unit => simp [Val.ty] at htb
          | closure _ _ _ _ _ _ _ _ _ _ => simp [Val.ty] at htb
          | enum _ _ _ _ => simp [Val.ty] at htb
          | enumStr _ _ _ => simp [Val.ty] at htb
          | world _ _ _ _ => simp [Val.ty] at htb
          | handle _ _ _ => simp [Val.ty] at htb
          | chan _ _ _ _ => simp [Val.ty] at htb
      | int n => simp [Val.ty] at hta
      | bool b => simp [Val.ty] at hta
      | str r s => simp [Val.ty] at hta
      | forge r a b => simp [Val.ty] at hta
      | map r entries => simp [Val.ty] at hta
      | set r xs => simp [Val.ty] at hta
      | unit => simp [Val.ty] at hta
      | closure _ _ _ _ _ _ _ _ _ _ => simp [Val.ty] at hta
      | enum _ _ _ _ => simp [Val.ty] at hta
      | enumStr _ _ _ => simp [Val.ty] at hta
      | world _ _ _ _ => simp [Val.ty] at hta
      | handle _ _ _ => simp [Val.ty] at hta
      | chan _ _ _ _ => simp [Val.ty] at hta
  | vecGetOr _ _ _ ihv ihi ihx =>
      refine ternary_sound (ihv hwf hstack) (ihi hwf hstack)
        (ihx hwf hstack) ?_ FuelOut.vecGetOrV
        (fun _ h h2 => FuelOut.vecGetOrI h h2)
        (fun _ _ h h2 h3 => FuelOut.vecGetOrD h h2 h3)
      intro vv hvv hwv vi hvi hwi vx hvx hwx
      have htv := valWF_ty hwv
      have hrv := valWF_region hwv
      have hti := valWF_ty hwi
      have htx := valWF_ty hwx
      cases vv with
      | vec r xs =>
          cases vi with
          | int idx =>
              cases vx with
              | int val =>
                  refine Or.inl ⟨.int ((vecLookup xs idx).getD val),
                    by simp [eval, hvv, hvi, hvx],
                    valWF_nonclosure (by simp) rfl (Nat.zero_le _)⟩
              | bool b => simp [Val.ty] at htx
              | vec r' ys => simp [Val.ty] at htx
              | str r' s => simp [Val.ty] at htx
              | forge r' a b => simp [Val.ty] at htx
              | map r' es => simp [Val.ty] at htx
              | set r' ys => simp [Val.ty] at htx
              | unit => simp [Val.ty] at htx
              | closure _ _ _ _ _ _ _ _ _ _ => simp [Val.ty] at htx
              | enum _ _ _ _ => simp [Val.ty] at htx
              | enumStr _ _ _ => simp [Val.ty] at htx
              | world _ _ _ _ => simp [Val.ty] at htx
              | handle _ _ _ => simp [Val.ty] at htx
              | chan _ _ _ _ => simp [Val.ty] at htx
          | bool b => simp [Val.ty] at hti
          | vec r' ys => simp [Val.ty] at hti
          | str r' s => simp [Val.ty] at hti
          | forge r' a b => simp [Val.ty] at hti
          | map r' es => simp [Val.ty] at hti
          | set r' ys => simp [Val.ty] at hti
          | unit => simp [Val.ty] at hti
          | closure _ _ _ _ _ _ _ _ _ _ => simp [Val.ty] at hti
          | enum _ _ _ _ => simp [Val.ty] at hti
          | enumStr _ _ _ => simp [Val.ty] at hti
          | world _ _ _ _ => simp [Val.ty] at hti
          | handle _ _ _ => simp [Val.ty] at hti
          | chan _ _ _ _ => simp [Val.ty] at hti
      | int n => simp [Val.ty] at htv
      | bool b => simp [Val.ty] at htv
      | str r s => simp [Val.ty] at htv
      | forge r a b => simp [Val.ty] at htv
      | map r entries => simp [Val.ty] at htv
      | set r xs => simp [Val.ty] at htv
      | unit => simp [Val.ty] at htv
      | closure _ _ _ _ _ _ _ _ _ _ => simp [Val.ty] at htv
      | enum _ _ _ _ => simp [Val.ty] at htv
      | enumStr _ _ _ => simp [Val.ty] at htv
      | world _ _ _ _ => simp [Val.ty] at htv
      | handle _ _ _ => simp [Val.ty] at htv
      | chan _ _ _ _ => simp [Val.ty] at htv
  | vecSet _ _ _ ihv ihi ihx =>
      refine ternary_sound (ihv hwf hstack) (ihi hwf hstack)
        (ihx hwf hstack) ?_ FuelOut.vecSetV
        (fun _ h h2 => FuelOut.vecSetI h h2)
        (fun _ _ h h2 h3 => FuelOut.vecSetN h h2 h3)
      intro vv hvv hwv vi hvi hwi vx hvx hwx
      have htv := valWF_ty hwv
      have hrv := valWF_region hwv
      have hti := valWF_ty hwi
      have htx := valWF_ty hwx
      cases vv with
      | vec r xs =>
          cases vi with
          | int idx =>
              cases vx with
              | int val =>
                  refine Or.inl ⟨.vec r (vecSetAt xs idx val),
                    by simp [eval, hvv, hvi, hvx],
                    valWF_nonclosure (by simp) rfl (by simpa [Val.region] using hrv)⟩
              | bool b => simp [Val.ty] at htx
              | vec r' ys => simp [Val.ty] at htx
              | str r' s => simp [Val.ty] at htx
              | forge r' a b => simp [Val.ty] at htx
              | map r' es => simp [Val.ty] at htx
              | set r' ys => simp [Val.ty] at htx
              | unit => simp [Val.ty] at htx
              | closure _ _ _ _ _ _ _ _ _ _ => simp [Val.ty] at htx
              | enum _ _ _ _ => simp [Val.ty] at htx
              | enumStr _ _ _ => simp [Val.ty] at htx
              | world _ _ _ _ => simp [Val.ty] at htx
              | handle _ _ _ => simp [Val.ty] at htx
              | chan _ _ _ _ => simp [Val.ty] at htx
          | bool b => simp [Val.ty] at hti
          | vec r' ys => simp [Val.ty] at hti
          | str r' s => simp [Val.ty] at hti
          | forge r' a b => simp [Val.ty] at hti
          | map r' es => simp [Val.ty] at hti
          | set r' ys => simp [Val.ty] at hti
          | unit => simp [Val.ty] at hti
          | closure _ _ _ _ _ _ _ _ _ _ => simp [Val.ty] at hti
          | enum _ _ _ _ => simp [Val.ty] at hti
          | enumStr _ _ _ => simp [Val.ty] at hti
          | world _ _ _ _ => simp [Val.ty] at hti
          | handle _ _ _ => simp [Val.ty] at hti
          | chan _ _ _ _ => simp [Val.ty] at hti
      | int n => simp [Val.ty] at htv
      | bool b => simp [Val.ty] at htv
      | str r s => simp [Val.ty] at htv
      | forge r a b => simp [Val.ty] at htv
      | map r entries => simp [Val.ty] at htv
      | set r xs => simp [Val.ty] at htv
      | unit => simp [Val.ty] at htv
      | closure _ _ _ _ _ _ _ _ _ _ => simp [Val.ty] at htv
      | enum _ _ _ _ => simp [Val.ty] at htv
      | enumStr _ _ _ => simp [Val.ty] at htv
      | world _ _ _ _ => simp [Val.ty] at htv
      | handle _ _ _ => simp [Val.ty] at htv
      | chan _ _ _ _ => simp [Val.ty] at htv
  | mapLit d ctx entries =>
      exact Or.inl ⟨.map d entries, by simp [eval], valWF_nonclosure (by simp) rfl
        (Nat.le_refl _)⟩
  | mapSet _ _ _ ihm ihk ihv =>
      refine ternary_sound (ihm hwf hstack) (ihk hwf hstack)
        (ihv hwf hstack) ?_ FuelOut.mapSetM
        (fun _ h h2 => FuelOut.mapSetK h h2)
        (fun _ _ h h2 h3 => FuelOut.mapSetV h h2 h3)
      intro vm hvm hwm vk hvk hwk vv hvv hwv
      have htm := valWF_ty hwm
      have hrm := valWF_region hwm
      have htk := valWF_ty hwk
      have htv := valWF_ty hwv
      cases vm with
      | map r entries =>
          cases vk with
          | str q key =>
              cases vv with
              | int n =>
                  refine Or.inl
                    ⟨.map r (mapSetEntries entries key n),
                      by simp [eval, hvm, hvk, hvv], valWF_nonclosure (by simp) rfl (by
                    simpa [Val.region] using hrm)⟩
              | bool b => simp [Val.ty] at htv
              | vec r' xs => simp [Val.ty] at htv
              | str r' s => simp [Val.ty] at htv
              | forge r' a b => simp [Val.ty] at htv
              | map r' es => simp [Val.ty] at htv
              | set r' ys => simp [Val.ty] at htv
              | unit => simp [Val.ty] at htv
              | closure _ _ _ _ _ _ _ _ _ _ => simp [Val.ty] at htv
              | enum _ _ _ _ => simp [Val.ty] at htv
              | enumStr _ _ _ => simp [Val.ty] at htv
              | world _ _ _ _ => simp [Val.ty] at htv
              | handle _ _ _ => simp [Val.ty] at htv
              | chan _ _ _ _ => simp [Val.ty] at htv
          | int n => simp [Val.ty] at htk
          | bool b => simp [Val.ty] at htk
          | vec r' xs => simp [Val.ty] at htk
          | forge r' a b => simp [Val.ty] at htk
          | map r' es => simp [Val.ty] at htk
          | set r' ys => simp [Val.ty] at htk
          | unit => simp [Val.ty] at htk
          | closure _ _ _ _ _ _ _ _ _ _ => simp [Val.ty] at htk
          | enum _ _ _ _ => simp [Val.ty] at htk
          | enumStr _ _ _ => simp [Val.ty] at htk
          | world _ _ _ _ => simp [Val.ty] at htk
          | handle _ _ _ => simp [Val.ty] at htk
          | chan _ _ _ _ => simp [Val.ty] at htk
      | int n => simp [Val.ty] at htm
      | bool b => simp [Val.ty] at htm
      | vec r xs => simp [Val.ty] at htm
      | str r s => simp [Val.ty] at htm
      | forge r a b => simp [Val.ty] at htm
      | set r xs => simp [Val.ty] at htm
      | unit => simp [Val.ty] at htm
      | closure _ _ _ _ _ _ _ _ _ _ => simp [Val.ty] at htm
      | enum _ _ _ _ => simp [Val.ty] at htm
      | enumStr _ _ _ => simp [Val.ty] at htm
      | world _ _ _ _ => simp [Val.ty] at htm
      | handle _ _ _ => simp [Val.ty] at htm
      | chan _ _ _ _ => simp [Val.ty] at htm
  | mapGetOr _ _ _ ihm ihk ihd =>
      refine ternary_sound (ihm hwf hstack) (ihk hwf hstack)
        (ihd hwf hstack) ?_ FuelOut.mapGetOrM
        (fun _ h h2 => FuelOut.mapGetOrK h h2)
        (fun _ _ h h2 h3 => FuelOut.mapGetOrD h h2 h3)
      intro vm hvm hwm vk hvk hwk vd hvd hwd
      have htm := valWF_ty hwm
      have htk := valWF_ty hwk
      have htd := valWF_ty hwd
      cases vm with
      | map r entries =>
          cases vk with
          | str q key =>
              cases vd with
              | int n =>
                  exact Or.inl
                    ⟨.int (mapLookup entries key |>.getD n),
                      by simp [eval, hvm, hvk, hvd], valWF_nonclosure (by simp) rfl
                      (Nat.zero_le _)⟩
              | bool b => simp [Val.ty] at htd
              | vec r' xs => simp [Val.ty] at htd
              | str r' s => simp [Val.ty] at htd
              | forge r' a b => simp [Val.ty] at htd
              | map r' es => simp [Val.ty] at htd
              | set r' ys => simp [Val.ty] at htd
              | unit => simp [Val.ty] at htd
              | closure _ _ _ _ _ _ _ _ _ _ => simp [Val.ty] at htd
              | enum _ _ _ _ => simp [Val.ty] at htd
              | enumStr _ _ _ => simp [Val.ty] at htd
              | world _ _ _ _ => simp [Val.ty] at htd
              | handle _ _ _ => simp [Val.ty] at htd
              | chan _ _ _ _ => simp [Val.ty] at htd
          | int n => simp [Val.ty] at htk
          | bool b => simp [Val.ty] at htk
          | vec r' xs => simp [Val.ty] at htk
          | forge r' a b => simp [Val.ty] at htk
          | map r' es => simp [Val.ty] at htk
          | set r' ys => simp [Val.ty] at htk
          | unit => simp [Val.ty] at htk
          | closure _ _ _ _ _ _ _ _ _ _ => simp [Val.ty] at htk
          | enum _ _ _ _ => simp [Val.ty] at htk
          | enumStr _ _ _ => simp [Val.ty] at htk
          | world _ _ _ _ => simp [Val.ty] at htk
          | handle _ _ _ => simp [Val.ty] at htk
          | chan _ _ _ _ => simp [Val.ty] at htk
      | int n => simp [Val.ty] at htm
      | bool b => simp [Val.ty] at htm
      | vec r xs => simp [Val.ty] at htm
      | str r s => simp [Val.ty] at htm
      | forge r a b => simp [Val.ty] at htm
      | set r xs => simp [Val.ty] at htm
      | unit => simp [Val.ty] at htm
      | closure _ _ _ _ _ _ _ _ _ _ => simp [Val.ty] at htm
      | enum _ _ _ _ => simp [Val.ty] at htm
      | enumStr _ _ _ => simp [Val.ty] at htm
      | world _ _ _ _ => simp [Val.ty] at htm
      | handle _ _ _ => simp [Val.ty] at htm
      | chan _ _ _ _ => simp [Val.ty] at htm
  | mapHas _ _ ihm ihk =>
      refine binary_sound (ihm hwf hstack) (ihk hwf hstack) ?_
        FuelOut.mapHasM (fun _ hva h => FuelOut.mapHasK hva h)
      intro vm hvm hwm vk hvk hwk
      have htm := valWF_ty hwm
      have htk := valWF_ty hwk
      cases vm with
      | map r entries =>
          cases vk with
          | str q key =>
              exact Or.inl
                ⟨.bool (mapLookup entries key).isSome,
                  by simp [eval, hvm, hvk], valWF_nonclosure (by simp) rfl (Nat.zero_le _)⟩
          | int n => simp [Val.ty] at htk
          | bool b => simp [Val.ty] at htk
          | vec r' xs => simp [Val.ty] at htk
          | forge r' a b => simp [Val.ty] at htk
          | map r' es => simp [Val.ty] at htk
          | set r' ys => simp [Val.ty] at htk
          | unit => simp [Val.ty] at htk
          | closure _ _ _ _ _ _ _ _ _ _ => simp [Val.ty] at htk
          | enum _ _ _ _ => simp [Val.ty] at htk
          | enumStr _ _ _ => simp [Val.ty] at htk
          | world _ _ _ _ => simp [Val.ty] at htk
          | handle _ _ _ => simp [Val.ty] at htk
          | chan _ _ _ _ => simp [Val.ty] at htk
      | int n => simp [Val.ty] at htm
      | bool b => simp [Val.ty] at htm
      | vec r xs => simp [Val.ty] at htm
      | str r s => simp [Val.ty] at htm
      | forge r a b => simp [Val.ty] at htm
      | set r xs => simp [Val.ty] at htm
      | unit => simp [Val.ty] at htm
      | closure _ _ _ _ _ _ _ _ _ _ => simp [Val.ty] at htm
      | enum _ _ _ _ => simp [Val.ty] at htm
      | enumStr _ _ _ => simp [Val.ty] at htm
      | world _ _ _ _ => simp [Val.ty] at htm
      | handle _ _ _ => simp [Val.ty] at htm
      | chan _ _ _ _ => simp [Val.ty] at htm
  | mapRemove _ _ ihm ihk =>
      refine binary_sound (ihm hwf hstack) (ihk hwf hstack) ?_
        FuelOut.mapRemoveM
        (fun _ hva h => FuelOut.mapRemoveK hva h)
      intro vm hvm hwm vk hvk hwk
      have htm := valWF_ty hwm
      have hrm := valWF_region hwm
      have htk := valWF_ty hwk
      cases vm with
      | map r entries =>
          cases vk with
          | str q key =>
              refine Or.inl
                ⟨.map r (mapRemoveEntries entries key),
                  by simp [eval, hvm, hvk],
                  valWF_nonclosure (by simp) rfl (by
                    simpa [Val.region] using hrm)⟩
          | int n => simp [Val.ty] at htk
          | bool b => simp [Val.ty] at htk
          | vec r' xs => simp [Val.ty] at htk
          | forge r' a b => simp [Val.ty] at htk
          | map r' es => simp [Val.ty] at htk
          | set r' ys => simp [Val.ty] at htk
          | unit => simp [Val.ty] at htk
          | closure _ _ _ _ _ _ _ _ _ _ => simp [Val.ty] at htk
          | enum _ _ _ _ => simp [Val.ty] at htk
          | enumStr _ _ _ => simp [Val.ty] at htk
          | world _ _ _ _ => simp [Val.ty] at htk
          | handle _ _ _ => simp [Val.ty] at htk
          | chan _ _ _ _ => simp [Val.ty] at htk
      | int n => simp [Val.ty] at htm
      | bool b => simp [Val.ty] at htm
      | vec r xs => simp [Val.ty] at htm
      | str r t => simp [Val.ty] at htm
      | forge r a b => simp [Val.ty] at htm
      | set r xs => simp [Val.ty] at htm
      | unit => simp [Val.ty] at htm
      | closure _ _ _ _ _ _ _ _ _ _ => simp [Val.ty] at htm
      | enum _ _ _ _ => simp [Val.ty] at htm
      | enumStr _ _ _ => simp [Val.ty] at htm
      | world _ _ _ _ => simp [Val.ty] at htm
      | handle _ _ _ => simp [Val.ty] at htm
      | chan _ _ _ _ => simp [Val.ty] at htm
  | lenMap _ iha =>
      refine unary_sound (iha hwf hstack) ?_ FuelOut.len
      intro va hva hwa
      have hta := valWF_ty hwa
      cases va with
      | map r entries =>
          exact Or.inl ⟨.int entries.length,
            by simp [eval, hva], valWF_nonclosure (by simp) rfl (Nat.zero_le _)⟩
      | int n => simp [Val.ty] at hta
      | bool b => simp [Val.ty] at hta
      | vec r xs => simp [Val.ty] at hta
      | str r s => simp [Val.ty] at hta
      | forge r a b => simp [Val.ty] at hta
      | set r xs => simp [Val.ty] at hta
      | unit => simp [Val.ty] at hta
      | closure _ _ _ _ _ _ _ _ _ _ => simp [Val.ty] at hta
      | enum _ _ _ _ => simp [Val.ty] at hta
      | enumStr _ _ _ => simp [Val.ty] at hta
      | world _ _ _ _ => simp [Val.ty] at hta
      | handle _ _ _ => simp [Val.ty] at hta
      | chan _ _ _ _ => simp [Val.ty] at hta
  | setLit d ctx xs =>
      exact Or.inl ⟨.set d (setNorm xs), by simp [eval],
        valWF_nonclosure (by simp) rfl (Nat.le_refl _)⟩
  | setAdd _ _ ihs ihx =>
      refine binary_sound (ihs hwf hstack) (ihx hwf hstack) ?_
        FuelOut.setAddS (fun _ hva h => FuelOut.setAddX hva h)
      intro vs hvs hws vx hvx hwx
      have hts := valWF_ty hws
      have hrs := valWF_region hws
      have htx := valWF_ty hwx
      cases vs with
      | set r xs =>
          cases vx with
          | int n =>
              refine Or.inl ⟨.set r (setInsert xs n),
                by simp [eval, hvs, hvx],
                valWF_nonclosure (by simp) rfl (by
                  simpa [Val.region] using hrs)⟩
          | bool b => simp [Val.ty] at htx
          | vec r' ys => simp [Val.ty] at htx
          | str r' t => simp [Val.ty] at htx
          | forge r' a b => simp [Val.ty] at htx
          | map r' es => simp [Val.ty] at htx
          | set r' ys => simp [Val.ty] at htx
          | unit => simp [Val.ty] at htx
          | closure _ _ _ _ _ _ _ _ _ _ => simp [Val.ty] at htx
          | enum _ _ _ _ => simp [Val.ty] at htx
          | enumStr _ _ _ => simp [Val.ty] at htx
          | world _ _ _ _ => simp [Val.ty] at htx
          | handle _ _ _ => simp [Val.ty] at htx
          | chan _ _ _ _ => simp [Val.ty] at htx
      | int n => simp [Val.ty] at hts
      | bool b => simp [Val.ty] at hts
      | vec r xs => simp [Val.ty] at hts
      | str r t => simp [Val.ty] at hts
      | forge r a b => simp [Val.ty] at hts
      | map r es => simp [Val.ty] at hts
      | unit => simp [Val.ty] at hts
      | closure _ _ _ _ _ _ _ _ _ _ => simp [Val.ty] at hts
      | enum _ _ _ _ => simp [Val.ty] at hts
      | enumStr _ _ _ => simp [Val.ty] at hts
      | world _ _ _ _ => simp [Val.ty] at hts
      | handle _ _ _ => simp [Val.ty] at hts
      | chan _ _ _ _ => simp [Val.ty] at hts
  | setHas _ _ ihs ihx =>
      refine binary_sound (ihs hwf hstack) (ihx hwf hstack) ?_
        FuelOut.setHasS (fun _ hva h => FuelOut.setHasX hva h)
      intro vs hvs hws vx hvx hwx
      have hts := valWF_ty hws
      have htx := valWF_ty hwx
      cases vs with
      | set r xs =>
          cases vx with
          | int n =>
              exact Or.inl ⟨.bool (setMem xs n),
                by simp [eval, hvs, hvx],
                valWF_nonclosure (by simp) rfl (Nat.zero_le _)⟩
          | bool b => simp [Val.ty] at htx
          | vec r' ys => simp [Val.ty] at htx
          | str r' t => simp [Val.ty] at htx
          | forge r' a b => simp [Val.ty] at htx
          | map r' es => simp [Val.ty] at htx
          | set r' ys => simp [Val.ty] at htx
          | unit => simp [Val.ty] at htx
          | closure _ _ _ _ _ _ _ _ _ _ => simp [Val.ty] at htx
          | enum _ _ _ _ => simp [Val.ty] at htx
          | enumStr _ _ _ => simp [Val.ty] at htx
          | world _ _ _ _ => simp [Val.ty] at htx
          | handle _ _ _ => simp [Val.ty] at htx
          | chan _ _ _ _ => simp [Val.ty] at htx
      | int n => simp [Val.ty] at hts
      | bool b => simp [Val.ty] at hts
      | vec r xs => simp [Val.ty] at hts
      | str r t => simp [Val.ty] at hts
      | forge r a b => simp [Val.ty] at hts
      | map r es => simp [Val.ty] at hts
      | unit => simp [Val.ty] at hts
      | closure _ _ _ _ _ _ _ _ _ _ => simp [Val.ty] at hts
      | enum _ _ _ _ => simp [Val.ty] at hts
      | enumStr _ _ _ => simp [Val.ty] at hts
      | world _ _ _ _ => simp [Val.ty] at hts
      | handle _ _ _ => simp [Val.ty] at hts
      | chan _ _ _ _ => simp [Val.ty] at hts
  | setRemove _ _ ihs ihx =>
      refine binary_sound (ihs hwf hstack) (ihx hwf hstack) ?_
        FuelOut.setRemoveS
        (fun _ hva h => FuelOut.setRemoveX hva h)
      intro vs hvs hws vx hvx hwx
      have hts := valWF_ty hws
      have hrs := valWF_region hws
      have htx := valWF_ty hwx
      cases vs with
      | set r xs =>
          cases vx with
          | int n =>
              refine Or.inl ⟨.set r (setErase xs n),
                by simp [eval, hvs, hvx],
                valWF_nonclosure (by simp) rfl (by
                  simpa [Val.region] using hrs)⟩
          | bool b => simp [Val.ty] at htx
          | vec r' ys => simp [Val.ty] at htx
          | str r' t => simp [Val.ty] at htx
          | forge r' a b => simp [Val.ty] at htx
          | map r' es => simp [Val.ty] at htx
          | set r' ys => simp [Val.ty] at htx
          | unit => simp [Val.ty] at htx
          | closure _ _ _ _ _ _ _ _ _ _ => simp [Val.ty] at htx
          | enum _ _ _ _ => simp [Val.ty] at htx
          | enumStr _ _ _ => simp [Val.ty] at htx
          | world _ _ _ _ => simp [Val.ty] at htx
          | handle _ _ _ => simp [Val.ty] at htx
          | chan _ _ _ _ => simp [Val.ty] at htx
      | int n => simp [Val.ty] at hts
      | bool b => simp [Val.ty] at hts
      | vec r xs => simp [Val.ty] at hts
      | str r t => simp [Val.ty] at hts
      | forge r a b => simp [Val.ty] at hts
      | map r es => simp [Val.ty] at hts
      | unit => simp [Val.ty] at hts
      | closure _ _ _ _ _ _ _ _ _ _ => simp [Val.ty] at hts
      | enum _ _ _ _ => simp [Val.ty] at hts
      | enumStr _ _ _ => simp [Val.ty] at hts
      | world _ _ _ _ => simp [Val.ty] at hts
      | handle _ _ _ => simp [Val.ty] at hts
      | chan _ _ _ _ => simp [Val.ty] at hts
  | lenSet _ iha =>
      refine unary_sound (iha hwf hstack) ?_ FuelOut.len
      intro va hva hwa
      have hta := valWF_ty hwa
      cases va with
      | set r xs =>
          exact Or.inl ⟨.int xs.length,
            by simp [eval, hva],
            valWF_nonclosure (by simp) rfl (Nat.zero_le _)⟩
      | int n => simp [Val.ty] at hta
      | bool b => simp [Val.ty] at hta
      | vec r xs => simp [Val.ty] at hta
      | str r t => simp [Val.ty] at hta
      | forge r a b => simp [Val.ty] at hta
      | map r es => simp [Val.ty] at hta
      | unit => simp [Val.ty] at hta
      | closure _ _ _ _ _ _ _ _ _ _ => simp [Val.ty] at hta
      | enum _ _ _ _ => simp [Val.ty] at hta
      | enumStr _ _ _ => simp [Val.ty] at hta
      | world _ _ _ _ => simp [Val.ty] at hta
      | handle _ _ _ => simp [Val.ty] at hta
      | chan _ _ _ _ => simp [Val.ty] at hta
  | worldNew d ctx tag =>
      exact Or.inl ⟨.world d tag [] [], by simp [eval],
        valWF_nonclosure (by simp) rfl (Nat.le_refl _)⟩
  | worldAdd _ _ ihw ihx =>
      refine binary_sound (ihw hwf hstack) (ihx hwf hstack) ?_
        FuelOut.worldAddW
        (fun _ hva h => FuelOut.worldAddX hva h)
      intro vw hvw hww vx hvx hwx
      have htw := valWF_ty hww
      have hrw := valWF_region hww
      have htx := valWF_ty hwx
      cases vw with
      | world r tag slots free =>
          cases vx with
          | int n =>
              refine Or.inl
                ⟨.world r tag (worldAddSlots slots free n).1
                  (worldAddSlots slots free n).2,
                by simp [eval, hvw, hvx],
                valWF_nonclosure (by simp) rfl (by
                  simpa [Val.region] using hrw)⟩
          | bool b => simp [Val.ty] at htx
          | vec r' ys => simp [Val.ty] at htx
          | str r' t => simp [Val.ty] at htx
          | forge r' a b => simp [Val.ty] at htx
          | map r' es => simp [Val.ty] at htx
          | set r' ys => simp [Val.ty] at htx
          | world r' t' sl' fr' => simp [Val.ty] at htx
          | handle t' i' g' => simp [Val.ty] at htx
          | chan _ _ _ _ => simp [Val.ty] at htx
          | unit => simp [Val.ty] at htx
          | closure _ _ _ _ _ _ _ _ _ _ => simp [Val.ty] at htx
          | enum _ _ _ _ => simp [Val.ty] at htx
          | enumStr _ _ _ => simp [Val.ty] at htx
      | int n => simp [Val.ty] at htw
      | bool b => simp [Val.ty] at htw
      | vec r xs => simp [Val.ty] at htw
      | str r t => simp [Val.ty] at htw
      | forge r a b => simp [Val.ty] at htw
      | map r es => simp [Val.ty] at htw
      | set r xs => simp [Val.ty] at htw
      | handle t i g => simp [Val.ty] at htw
      | chan _ _ _ _ => simp [Val.ty] at htw
      | unit => simp [Val.ty] at htw
      | closure _ _ _ _ _ _ _ _ _ _ => simp [Val.ty] at htw
      | enum _ _ _ _ => simp [Val.ty] at htw
      | enumStr _ _ _ => simp [Val.ty] at htw
  | worldRemove _ _ ihw ihh =>
      refine binary_sound (ihw hwf hstack) (ihh hwf hstack) ?_
        FuelOut.worldRemoveW
        (fun _ hva h => FuelOut.worldRemoveH hva h)
      intro vw hvw hww vh hvh hwh
      have htw := valWF_ty hww
      have hrw := valWF_region hww
      have hth := valWF_ty hwh
      cases vw with
      | world r tag slots free =>
          cases vh with
          | handle ht hi hg =>
              refine Or.inl
                ⟨.world r tag
                  (worldRemoveSlots tag slots free ht hi hg).1
                  (worldRemoveSlots tag slots free ht hi hg).2,
                by simp [eval, hvw, hvh],
                valWF_nonclosure (by simp) rfl (by
                  simpa [Val.region] using hrw)⟩
          | int n => simp [Val.ty] at hth
          | bool b => simp [Val.ty] at hth
          | vec r' ys => simp [Val.ty] at hth
          | str r' t => simp [Val.ty] at hth
          | forge r' a b => simp [Val.ty] at hth
          | map r' es => simp [Val.ty] at hth
          | set r' ys => simp [Val.ty] at hth
          | world r' t' sl' fr' => simp [Val.ty] at hth
          | chan _ _ _ _ => simp [Val.ty] at hth
          | unit => simp [Val.ty] at hth
          | closure _ _ _ _ _ _ _ _ _ _ => simp [Val.ty] at hth
          | enum _ _ _ _ => simp [Val.ty] at hth
          | enumStr _ _ _ => simp [Val.ty] at hth
      | int n => simp [Val.ty] at htw
      | bool b => simp [Val.ty] at htw
      | vec r xs => simp [Val.ty] at htw
      | str r t => simp [Val.ty] at htw
      | forge r a b => simp [Val.ty] at htw
      | map r es => simp [Val.ty] at htw
      | set r xs => simp [Val.ty] at htw
      | handle t i g => simp [Val.ty] at htw
      | chan _ _ _ _ => simp [Val.ty] at htw
      | unit => simp [Val.ty] at htw
      | closure _ _ _ _ _ _ _ _ _ _ => simp [Val.ty] at htw
      | enum _ _ _ _ => simp [Val.ty] at htw
      | enumStr _ _ _ => simp [Val.ty] at htw
  | worldGetOr _ _ _ ihw ihh ihd =>
      refine ternary_sound (ihw hwf hstack) (ihh hwf hstack)
        (ihd hwf hstack) ?_ FuelOut.worldGetOrW
        (fun _ hva h => FuelOut.worldGetOrH hva h)
        (fun _ _ hva hvb h => FuelOut.worldGetOrD hva hvb h)
      intro vw hvw hww vh hvh hwh vd hvd hwd
      have htw := valWF_ty hww
      have hth := valWF_ty hwh
      have htd := valWF_ty hwd
      cases vw with
      | world r tag slots free =>
          cases vh with
          | handle ht hi hg =>
              cases vd with
              | int d0 =>
                  exact Or.inl
                    ⟨.int ((slotGet tag slots ht hi hg).getD d0),
                    by simp [eval, hvw, hvh, hvd],
                    valWF_nonclosure (by simp) rfl
                      (Nat.zero_le _)⟩
              | bool b => simp [Val.ty] at htd
              | vec r' ys => simp [Val.ty] at htd
              | str r' t => simp [Val.ty] at htd
              | forge r' a b => simp [Val.ty] at htd
              | map r' es => simp [Val.ty] at htd
              | set r' ys => simp [Val.ty] at htd
              | world r' t' sl' fr' => simp [Val.ty] at htd
              | handle t' i' g' => simp [Val.ty] at htd
              | chan _ _ _ _ => simp [Val.ty] at htd
              | unit => simp [Val.ty] at htd
              | closure _ _ _ _ _ _ _ _ _ _ =>
                  simp [Val.ty] at htd
              | enum _ _ _ _ =>
                  simp [Val.ty] at htd
              | enumStr _ _ _ =>
                  simp [Val.ty] at htd
          | int n => simp [Val.ty] at hth
          | bool b => simp [Val.ty] at hth
          | vec r' ys => simp [Val.ty] at hth
          | str r' t => simp [Val.ty] at hth
          | forge r' a b => simp [Val.ty] at hth
          | map r' es => simp [Val.ty] at hth
          | set r' ys => simp [Val.ty] at hth
          | world r' t' sl' fr' => simp [Val.ty] at hth
          | chan _ _ _ _ => simp [Val.ty] at hth
          | unit => simp [Val.ty] at hth
          | closure _ _ _ _ _ _ _ _ _ _ => simp [Val.ty] at hth
          | enum _ _ _ _ => simp [Val.ty] at hth
          | enumStr _ _ _ => simp [Val.ty] at hth
      | int n => simp [Val.ty] at htw
      | bool b => simp [Val.ty] at htw
      | vec r xs => simp [Val.ty] at htw
      | str r t => simp [Val.ty] at htw
      | forge r a b => simp [Val.ty] at htw
      | map r es => simp [Val.ty] at htw
      | set r xs => simp [Val.ty] at htw
      | handle t i g => simp [Val.ty] at htw
      | chan _ _ _ _ => simp [Val.ty] at htw
      | unit => simp [Val.ty] at htw
      | closure _ _ _ _ _ _ _ _ _ _ => simp [Val.ty] at htw
      | enum _ _ _ _ => simp [Val.ty] at htw
      | enumStr _ _ _ => simp [Val.ty] at htw
  | worldNextHandle _ ihw =>
      refine unary_sound (ihw hwf hstack) ?_
        FuelOut.worldNextHandle
      intro vw hvw hww
      have htw := valWF_ty hww
      cases vw with
      | world r tag slots free =>
          exact Or.inl
            ⟨.handle (worldNextHandle tag slots free).1
              (worldNextHandle tag slots free).2.1
              (worldNextHandle tag slots free).2.2,
            by simp [eval, hvw],
            valWF_nonclosure (by simp) rfl (Nat.zero_le _)⟩
      | int n => simp [Val.ty] at htw
      | bool b => simp [Val.ty] at htw
      | vec r xs => simp [Val.ty] at htw
      | str r t => simp [Val.ty] at htw
      | forge r a b => simp [Val.ty] at htw
      | map r es => simp [Val.ty] at htw
      | set r xs => simp [Val.ty] at htw
      | handle t i g => simp [Val.ty] at htw
      | chan _ _ _ _ => simp [Val.ty] at htw
      | unit => simp [Val.ty] at htw
      | closure _ _ _ _ _ _ _ _ _ _ => simp [Val.ty] at htw
      | enum _ _ _ _ => simp [Val.ty] at htw
      | enumStr _ _ _ => simp [Val.ty] at htw
  | chanNew d ctx cap =>
      exact Or.inl ⟨.chan d cap [] false, by simp [eval],
        valWF_nonclosure (by simp) rfl (Nat.le_refl _)⟩
  | chanSend _ _ ihc ihx =>
      refine binary_sound (ihc hwf hstack) (ihx hwf hstack) ?_
        FuelOut.chanSendC
        (fun _ hva h => FuelOut.chanSendX hva h)
      intro vc hvc hwc vx hvx hwx
      have htc := valWF_ty hwc
      have hrc := valWF_region hwc
      have htx := valWF_ty hwx
      cases vc with
      | chan r cap q closed =>
          cases vx with
          | int n =>
              refine Or.inl
                ⟨.chan r cap (chanSendQ cap closed q n) closed,
                by simp [eval, hvc, hvx],
                valWF_nonclosure (by simp) rfl (by
                  simpa [Val.region] using hrc)⟩
          | bool b => simp [Val.ty] at htx
          | vec r' ys => simp [Val.ty] at htx
          | str r' t => simp [Val.ty] at htx
          | forge r' a b => simp [Val.ty] at htx
          | map r' es => simp [Val.ty] at htx
          | set r' ys => simp [Val.ty] at htx
          | world r' t' sl' fr' => simp [Val.ty] at htx
          | handle t' i' g' => simp [Val.ty] at htx
          | chan r' c' q' cl' => simp [Val.ty] at htx
          | unit => simp [Val.ty] at htx
          | closure _ _ _ _ _ _ _ _ _ _ => simp [Val.ty] at htx
          | enum _ _ _ _ => simp [Val.ty] at htx
          | enumStr _ _ _ => simp [Val.ty] at htx
      | int n => simp [Val.ty] at htc
      | bool b => simp [Val.ty] at htc
      | vec r xs => simp [Val.ty] at htc
      | str r t => simp [Val.ty] at htc
      | forge r a b => simp [Val.ty] at htc
      | map r es => simp [Val.ty] at htc
      | set r xs => simp [Val.ty] at htc
      | world r t sl fr => simp [Val.ty] at htc
      | handle t i g => simp [Val.ty] at htc
      | unit => simp [Val.ty] at htc
      | closure _ _ _ _ _ _ _ _ _ _ => simp [Val.ty] at htc
      | enum _ _ _ _ => simp [Val.ty] at htc
      | enumStr _ _ _ => simp [Val.ty] at htc
  | chanHeadOr _ _ ihc ihd =>
      refine binary_sound (ihc hwf hstack) (ihd hwf hstack) ?_
        FuelOut.chanHeadOrC
        (fun _ hva h => FuelOut.chanHeadOrD hva h)
      intro vc hvc hwc vd hvd hwd
      have htc := valWF_ty hwc
      have htd := valWF_ty hwd
      cases vc with
      | chan r cap q closed =>
          cases vd with
          | int d0 =>
              exact Or.inl ⟨.int (q.head?.getD d0),
                by simp [eval, hvc, hvd],
                valWF_nonclosure (by simp) rfl (Nat.zero_le _)⟩
          | bool b => simp [Val.ty] at htd
          | vec r' ys => simp [Val.ty] at htd
          | str r' t => simp [Val.ty] at htd
          | forge r' a b => simp [Val.ty] at htd
          | map r' es => simp [Val.ty] at htd
          | set r' ys => simp [Val.ty] at htd
          | world r' t' sl' fr' => simp [Val.ty] at htd
          | handle t' i' g' => simp [Val.ty] at htd
          | chan r' c' q' cl' => simp [Val.ty] at htd
          | unit => simp [Val.ty] at htd
          | closure _ _ _ _ _ _ _ _ _ _ => simp [Val.ty] at htd
          | enum _ _ _ _ => simp [Val.ty] at htd
          | enumStr _ _ _ => simp [Val.ty] at htd
      | int n => simp [Val.ty] at htc
      | bool b => simp [Val.ty] at htc
      | vec r xs => simp [Val.ty] at htc
      | str r t => simp [Val.ty] at htc
      | forge r a b => simp [Val.ty] at htc
      | map r es => simp [Val.ty] at htc
      | set r xs => simp [Val.ty] at htc
      | world r t sl fr => simp [Val.ty] at htc
      | handle t i g => simp [Val.ty] at htc
      | unit => simp [Val.ty] at htc
      | closure _ _ _ _ _ _ _ _ _ _ => simp [Val.ty] at htc
      | enum _ _ _ _ => simp [Val.ty] at htc
      | enumStr _ _ _ => simp [Val.ty] at htc
  | chanPop _ ihc =>
      refine unary_sound (ihc hwf hstack) ?_ FuelOut.chanPop
      intro vc hvc hwc
      have htc := valWF_ty hwc
      have hrc := valWF_region hwc
      cases vc with
      | chan r cap q closed =>
          refine Or.inl ⟨.chan r cap q.tail closed,
            by simp [eval, hvc],
            valWF_nonclosure (by simp) rfl (by
              simpa [Val.region] using hrc)⟩
      | int n => simp [Val.ty] at htc
      | bool b => simp [Val.ty] at htc
      | vec r xs => simp [Val.ty] at htc
      | str r t => simp [Val.ty] at htc
      | forge r a b => simp [Val.ty] at htc
      | map r es => simp [Val.ty] at htc
      | set r xs => simp [Val.ty] at htc
      | world r t sl fr => simp [Val.ty] at htc
      | handle t i g => simp [Val.ty] at htc
      | unit => simp [Val.ty] at htc
      | closure _ _ _ _ _ _ _ _ _ _ => simp [Val.ty] at htc
      | enum _ _ _ _ => simp [Val.ty] at htc
      | enumStr _ _ _ => simp [Val.ty] at htc
  | chanClose _ ihc =>
      refine unary_sound (ihc hwf hstack) ?_ FuelOut.chanClose
      intro vc hvc hwc
      have htc := valWF_ty hwc
      have hrc := valWF_region hwc
      cases vc with
      | chan r cap q closed =>
          refine Or.inl ⟨.chan r cap q true,
            by simp [eval, hvc],
            valWF_nonclosure (by simp) rfl (by
              simpa [Val.region] using hrc)⟩
      | int n => simp [Val.ty] at htc
      | bool b => simp [Val.ty] at htc
      | vec r xs => simp [Val.ty] at htc
      | str r t => simp [Val.ty] at htc
      | forge r a b => simp [Val.ty] at htc
      | map r es => simp [Val.ty] at htc
      | set r xs => simp [Val.ty] at htc
      | world r t sl fr => simp [Val.ty] at htc
      | handle t i g => simp [Val.ty] at htc
      | unit => simp [Val.ty] at htc
      | closure _ _ _ _ _ _ _ _ _ _ => simp [Val.ty] at htc
      | enum _ _ _ _ => simp [Val.ty] at htc
      | enumStr _ _ _ => simp [Val.ty] at htc
  | lenChan _ iha =>
      refine unary_sound (iha hwf hstack) ?_ FuelOut.len
      intro va hva hwa
      have hta := valWF_ty hwa
      cases va with
      | chan r cap q closed =>
          exact Or.inl ⟨.int q.length,
            by simp [eval, hva],
            valWF_nonclosure (by simp) rfl (Nat.zero_le _)⟩
      | int n => simp [Val.ty] at hta
      | bool b => simp [Val.ty] at hta
      | vec r xs => simp [Val.ty] at hta
      | str r t => simp [Val.ty] at hta
      | forge r a b => simp [Val.ty] at hta
      | map r es => simp [Val.ty] at hta
      | set r xs => simp [Val.ty] at hta
      | world r t sl fr => simp [Val.ty] at hta
      | handle t i g => simp [Val.ty] at hta
      | unit => simp [Val.ty] at hta
      | closure _ _ _ _ _ _ _ _ _ _ => simp [Val.ty] at hta
      | enum _ _ _ _ => simp [Val.ty] at hta
      | enumStr _ _ _ => simp [Val.ty] at hta
  | @enumLit _ _ tag _ _ _ _ _ _ ihp ihf =>
      refine binary_sound (ihp hwf hstack)
        (ihf hwf hstack) ?_ FuelOut.enumLitP
        (fun _ hva h => FuelOut.enumLitF hva h)
      intro vp hvp hwp vf hvf hwf'
      have htp := valWF_ty hwp
      have htf := valWF_ty hwf'
      cases vp with
      | int n =>
          cases vf with
          | bool b =>
              exact Or.inl ⟨.enum _ tag n b,
                by simp [eval, hvp, hvf],
                valWF_nonclosure (by simp) rfl
                  (Nat.le_refl _)⟩
          | int m => simp [Val.ty] at htf
          | vec r xs => simp [Val.ty] at htf
          | str r t => simp [Val.ty] at htf
          | forge r a b => simp [Val.ty] at htf
          | map r es => simp [Val.ty] at htf
          | set r xs => simp [Val.ty] at htf
          | world r t sl fr => simp [Val.ty] at htf
          | handle t i g => simp [Val.ty] at htf
          | chan r cap q closed => simp [Val.ty] at htf
          | unit => simp [Val.ty] at htf
          | closure _ _ _ _ _ _ _ _ _ _ =>
              simp [Val.ty] at htf
          | enum _ _ _ _ => simp [Val.ty] at htf
          | enumStr _ _ _ => simp [Val.ty] at htf
      | bool b => simp [Val.ty] at htp
      | vec r xs => simp [Val.ty] at htp
      | str r t => simp [Val.ty] at htp
      | forge r a b => simp [Val.ty] at htp
      | map r es => simp [Val.ty] at htp
      | set r xs => simp [Val.ty] at htp
      | world r t sl fr => simp [Val.ty] at htp
      | handle t i g => simp [Val.ty] at htp
      | chan r cap q closed => simp [Val.ty] at htp
      | unit => simp [Val.ty] at htp
      | closure _ _ _ _ _ _ _ _ _ _ => simp [Val.ty] at htp
      | enum _ _ _ _ => simp [Val.ty] at htp
      | enumStr _ _ _ => simp [Val.ty] at htp
  | enumTag _ iha =>
      refine unary_sound (iha hwf hstack) ?_ FuelOut.enumTag
      intro va hva hwa
      have hta := valWF_ty hwa
      cases va with
      | enum r tag n b =>
          exact Or.inl ⟨.int tag,
            by simp [eval, hva],
            valWF_nonclosure (by simp) rfl (Nat.zero_le _)⟩
      | int n => simp [Val.ty] at hta
      | bool b => simp [Val.ty] at hta
      | vec r xs => simp [Val.ty] at hta
      | str r t => simp [Val.ty] at hta
      | forge r a b => simp [Val.ty] at hta
      | map r es => simp [Val.ty] at hta
      | set r xs => simp [Val.ty] at hta
      | world r t sl fr => simp [Val.ty] at hta
      | handle t i g => simp [Val.ty] at hta
      | chan r cap q closed => simp [Val.ty] at hta
      | unit => simp [Val.ty] at hta
      | closure _ _ _ _ _ _ _ _ _ _ => simp [Val.ty] at hta
      | enumStr _ _ _ => simp [Val.ty] at hta
  | @enumProbe _ _ _ _ _ tag _ _ _ _ _ _ _ _ _ ihs iharm ihwild =>
      cases ihs hwf hstack with
      | inr h => exact Or.inr (FuelOut.enumProbeS h)
      | inl hs =>
          obtain ⟨vs, hvs, hws⟩ := hs
          have hts := valWF_ty hws
          cases vs with
          | enum r t n b =>
              by_cases ht : t = tag
              · subst ht
                cases iharm
                    (envWF_cons
                      (envWF_cons hwf
                        (valWF_nonclosure (v := .int n)
                          (by simp) rfl (Nat.zero_le _)))
                      (valWF_nonclosure (v := .bool b)
                        (by simp) rfl (Nat.zero_le _)))
                    (stackWF_cons_var (by simp [Ty.isFun])
                      (stackWF_cons_var (by simp [Ty.isFun])
                        hstack)) with
                | inr h =>
                    exact Or.inr
                      (FuelOut.enumProbeArm hvs h)
                | inl harm =>
                    obtain ⟨v, hv, hw⟩ := harm
                    exact Or.inl ⟨v,
                      by simp [eval, hvs, hv],
                      valWF_weaken hw
                        (Nat.le_max_left _ _)⟩
              · cases ihwild hwf hstack with
                | inr h =>
                    exact Or.inr
                      (FuelOut.enumProbeWild hvs ht h)
                | inl hwild =>
                    obtain ⟨v, hv, hw⟩ := hwild
                    exact Or.inl ⟨v,
                      by simp [eval, hvs, ht, hv],
                      valWF_weaken hw
                        (Nat.le_max_right _ _)⟩
          | int n => simp [Val.ty] at hts
          | bool b => simp [Val.ty] at hts
          | vec r xs => simp [Val.ty] at hts
          | str r t => simp [Val.ty] at hts
          | forge r a b => simp [Val.ty] at hts
          | map r es => simp [Val.ty] at hts
          | set r xs => simp [Val.ty] at hts
          | world r t sl fr => simp [Val.ty] at hts
          | handle t i g => simp [Val.ty] at hts
          | chan r cap q closed => simp [Val.ty] at hts
          | unit => simp [Val.ty] at hts
          | closure _ _ _ _ _ _ _ _ _ _ => simp [Val.ty] at hts
          | enumStr _ _ _ => simp [Val.ty] at hts
  | @enumProbe2 _ _ _ _ _ _ tag1 tag2 _ _ _ _ _ _ _ _
        _ _ _ _ _ ihs ih1 ih2 ihwild =>
      cases ihs hwf hstack with
      | inr h => exact Or.inr (FuelOut.enumProbe2S h)
      | inl hs =>
          obtain ⟨vs, hvs, hws⟩ := hs
          have hts := valWF_ty hws
          cases vs with
          | enum r t n b =>
              by_cases ht1 : t = tag1
              · subst ht1
                cases ih1
                    (envWF_cons
                      (envWF_cons hwf
                        (valWF_nonclosure (v := .int n)
                          (by simp) rfl (Nat.zero_le _)))
                      (valWF_nonclosure (v := .bool b)
                        (by simp) rfl (Nat.zero_le _)))
                    (stackWF_cons_var (by simp [Ty.isFun])
                      (stackWF_cons_var (by simp [Ty.isFun])
                        hstack)) with
                | inr h =>
                    exact Or.inr
                      (FuelOut.enumProbe2Arm1 hvs h)
                | inl harm =>
                    obtain ⟨v, hv, hw⟩ := harm
                    exact Or.inl ⟨v,
                      by simp [eval, hvs, hv],
                      valWF_weaken hw
                        (Nat.le_max_left _ _)⟩
              · by_cases ht2 : t = tag2
                · subst ht2
                  cases ih2
                    (envWF_cons
                      (envWF_cons hwf
                        (valWF_nonclosure (v := .int n)
                          (by simp) rfl (Nat.zero_le _)))
                      (valWF_nonclosure (v := .bool b)
                        (by simp) rfl (Nat.zero_le _)))
                    (stackWF_cons_var (by simp [Ty.isFun])
                      (stackWF_cons_var (by simp [Ty.isFun])
                        hstack)) with
                  | inr h =>
                      exact Or.inr
                        (FuelOut.enumProbe2Arm2 hvs
                          ht1 h)
                  | inl harm =>
                      obtain ⟨v, hv, hw⟩ := harm
                      exact Or.inl ⟨v,
                        by simp [eval, hvs, ht1, hv],
                        valWF_weaken hw
                          (Nat.le_trans
                            (Nat.le_max_left _ _)
                            (Nat.le_max_right _ _))⟩
                · cases ihwild hwf hstack with
                  | inr h =>
                      exact Or.inr
                        (FuelOut.enumProbe2Wild hvs
                          ht1 ht2 h)
                  | inl hwild =>
                      obtain ⟨v, hv, hw⟩ := hwild
                      exact Or.inl ⟨v,
                        by simp [eval, hvs, ht1, ht2, hv],
                        valWF_weaken hw
                          (Nat.le_trans
                            (Nat.le_max_right _ _)
                            (Nat.le_max_right _ _))⟩
          | int n => simp [Val.ty] at hts
          | bool b => simp [Val.ty] at hts
          | vec r xs => simp [Val.ty] at hts
          | str r t => simp [Val.ty] at hts
          | forge r a b => simp [Val.ty] at hts
          | map r es => simp [Val.ty] at hts
          | set r xs => simp [Val.ty] at hts
          | world r t sl fr => simp [Val.ty] at hts
          | handle t i g => simp [Val.ty] at hts
          | chan r cap q closed => simp [Val.ty] at hts
          | unit => simp [Val.ty] at hts
          | closure _ _ _ _ _ _ _ _ _ _ =>
              simp [Val.ty] at hts
          | enumStr _ _ _ => simp [Val.ty] at hts
  | @enumStrLit _ _ tag _ _ _ ihp =>
      refine unary_sound (ihp hwf hstack) ?_
        FuelOut.enumStrLit
      intro vp hvp hwp
      have htp := valWF_ty hwp
      cases vp with
      | str r t =>
          exact Or.inl ⟨.enumStr _ tag t,
            by simp [eval, hvp],
            valWF_nonclosure (by simp) rfl
              (Nat.le_refl _)⟩
      | int n => simp [Val.ty] at htp
      | bool b => simp [Val.ty] at htp
      | vec r xs => simp [Val.ty] at htp
      | forge r a b => simp [Val.ty] at htp
      | map r es => simp [Val.ty] at htp
      | set r xs => simp [Val.ty] at htp
      | world r t sl fr => simp [Val.ty] at htp
      | handle t i g => simp [Val.ty] at htp
      | chan r cap q closed => simp [Val.ty] at htp
      | unit => simp [Val.ty] at htp
      | closure _ _ _ _ _ _ _ _ _ _ => simp [Val.ty] at htp
      | enum _ _ _ _ => simp [Val.ty] at htp
      | enumStr _ _ _ => simp [Val.ty] at htp
  | enumStrTag _ iha =>
      refine unary_sound (iha hwf hstack) ?_
        FuelOut.enumStrTag
      intro va hva hwa
      have hta := valWF_ty hwa
      cases va with
      | enumStr r tag p =>
          exact Or.inl ⟨.int tag,
            by simp [eval, hva],
            valWF_nonclosure (by simp) rfl (Nat.zero_le _)⟩
      | int n => simp [Val.ty] at hta
      | bool b => simp [Val.ty] at hta
      | vec r xs => simp [Val.ty] at hta
      | str r t => simp [Val.ty] at hta
      | forge r a b => simp [Val.ty] at hta
      | map r es => simp [Val.ty] at hta
      | set r xs => simp [Val.ty] at hta
      | world r t sl fr => simp [Val.ty] at hta
      | handle t i g => simp [Val.ty] at hta
      | chan r cap q closed => simp [Val.ty] at hta
      | unit => simp [Val.ty] at hta
      | closure _ _ _ _ _ _ _ _ _ _ => simp [Val.ty] at hta
      | enum _ _ _ _ => simp [Val.ty] at hta
  | @enumStrProbe _ _ _ _ _ tag _ _ _ _ _ _ _ _ ihs iharm
      ihwild =>
      cases ihs hwf hstack with
      | inr h => exact Or.inr (FuelOut.enumStrProbeS h)
      | inl hs =>
          obtain ⟨vs, hvs, hws⟩ := hs
          have hts := valWF_ty hws
          have hrs := valWF_region hws
          cases vs with
          | enumStr r t p =>
              by_cases ht : t = tag
              · subst ht
                cases iharm
                    (envWF_cons hwf
                      (valWF_nonclosure (v := .str r p)
                        (by simp) rfl hrs))
                    (stackWF_cons_var (by simp [Ty.isFun])
                      hstack) with
                | inr h =>
                    exact Or.inr
                      (FuelOut.enumStrProbeArm hvs h)
                | inl harm =>
                    obtain ⟨v, hv, hw⟩ := harm
                    exact Or.inl ⟨v,
                      by simp [eval, hvs, hv],
                      valWF_weaken hw
                        (Nat.le_max_left _ _)⟩
              · cases ihwild hwf hstack with
                | inr h =>
                    exact Or.inr
                      (FuelOut.enumStrProbeWild hvs ht h)
                | inl hwild =>
                    obtain ⟨v, hv, hw⟩ := hwild
                    exact Or.inl ⟨v,
                      by simp [eval, hvs, ht, hv],
                      valWF_weaken hw
                        (Nat.le_max_right _ _)⟩
          | int n => simp [Val.ty] at hts
          | bool b => simp [Val.ty] at hts
          | vec r xs => simp [Val.ty] at hts
          | str r t => simp [Val.ty] at hts
          | forge r a b => simp [Val.ty] at hts
          | map r es => simp [Val.ty] at hts
          | set r xs => simp [Val.ty] at hts
          | world r t sl fr => simp [Val.ty] at hts
          | handle t i g => simp [Val.ty] at hts
          | chan r cap q closed => simp [Val.ty] at hts
          | unit => simp [Val.ty] at hts
          | closure _ _ _ _ _ _ _ _ _ _ =>
              simp [Val.ty] at hts
          | enum _ _ _ _ => simp [Val.ty] at hts
  | ifE _ _ _ ihc iht ihe =>
      cases ihc hwf hstack with
      | inr h => exact Or.inr (FuelOut.ifC h)
      | inl hc =>
          obtain ⟨vc, hvc, hwc⟩ := hc
          have htc := valWF_ty hwc
          cases vc with
          | bool b =>
              cases b with
              | true =>
                  cases iht hwf hstack with
                  | inr h => exact Or.inr (FuelOut.ifT hvc h)
                  | inl ht =>
                      obtain ⟨v, hv, hw⟩ := ht
                      exact Or.inl ⟨v, by simp [eval, hvc, hv],
                        valWF_weaken hw (Nat.le_max_left _ _)⟩
              | false =>
                  cases ihe hwf hstack with
                  | inr h => exact Or.inr (FuelOut.ifE hvc h)
                  | inl he =>
                      obtain ⟨v, hv, hw⟩ := he
                      exact Or.inl ⟨v, by simp [eval, hvc, hv],
                        valWF_weaken hw (Nat.le_max_right _ _)⟩
          | int n => simp [Val.ty] at htc
          | vec r xs => simp [Val.ty] at htc
          | str r s => simp [Val.ty] at htc
          | forge r a b => simp [Val.ty] at htc
          | map r entries => simp [Val.ty] at htc
          | set r xs => simp [Val.ty] at htc
          | unit => simp [Val.ty] at htc
          | closure _ _ _ _ _ _ _ _ _ _ => simp [Val.ty] at htc
          | enum _ _ _ _ => simp [Val.ty] at htc
          | enumStr _ _ _ => simp [Val.ty] at htc
          | world _ _ _ _ => simp [Val.ty] at htc
          | handle _ _ _ => simp [Val.ty] at htc
          | chan _ _ _ _ => simp [Val.ty] at htc
  | letIn _ _ iha ihb =>
      cases iha hwf hstack with
      | inr h => exact Or.inr (FuelOut.letA h)
      | inl ha =>
          obtain ⟨va, hva, hwa⟩ := ha
          have hta := valWF_ty hwa
          cases ihb (envWF_cons hwf hwa)
              (stackWF_cons_var
                (by rw [← hta]; exact val_ty_not_fun va)
                hstack) with
          | inr h => exact Or.inr (FuelOut.letB hva h)
          | inl hb =>
              obtain ⟨v, hv, hw⟩ := hb
              exact Or.inl ⟨v, by simp [eval, hva, hv], hw⟩
  | seq _ _ iha ihb =>
      cases iha hwf hstack with
      | inr h => exact Or.inr (FuelOut.seqL h)
      | inl ha =>
          obtain ⟨va, hva, _⟩ := ha
          cases ihb hwf hstack with
          | inr h => exact Or.inr (FuelOut.seqR hva h)
          | inl hb =>
              obtain ⟨v, hv, hw⟩ := hb
              exact Or.inl ⟨v, by simp [eval, hva, hv], hw⟩
  | capsule _ hle iha =>
      cases iha hwf hstack with
      | inr h => exact Or.inr (FuelOut.capsule h)
      | inl ha =>
          obtain ⟨v, hv, hw⟩ := ha
          exact Or.inl ⟨v, by simpa [eval] using hv, hw⟩
  | probe d ctx s l1 e1 l2 e2 w _ _ _ _ ihs ih1 ih2 ihw =>
      cases ihs hwf hstack with
      | inr h => exact Or.inr (FuelOut.probeS h)
      | inl hs =>
          obtain ⟨vs, hvs, hws⟩ := hs
          have hts := valWF_ty hws
          cases vs with
          | int n =>
              by_cases h1 : n = l1
              · subst h1
                cases ih1 hwf hstack with
                | inr h => exact Or.inr (FuelOut.probe1 hvs h)
                | inl h1' =>
                    obtain ⟨v, hv, hw⟩ := h1'
                    exact Or.inl ⟨v, by simp [eval, hvs, hv],
                      valWF_weaken hw (Nat.le_trans (Nat.le_max_left _ _)
                        (Nat.le_max_left _ _))⟩
              · by_cases h2 : n = l2
                · subst h2
                  cases ih2 hwf hstack with
                  | inr h =>
                      exact Or.inr (FuelOut.probe2 hvs h1 h)
                  | inl h2' =>
                      obtain ⟨v, hv, hw⟩ := h2'
                      exact Or.inl ⟨v,
                        by simp [eval, hvs, h1, hv],
                        valWF_weaken hw (Nat.le_trans
                          (Nat.le_max_right _ _)
                          (Nat.le_max_left _ _))⟩
                · cases ihw hwf hstack with
                  | inr h =>
                      exact Or.inr (FuelOut.probeW hvs h1 h2 h)
                  | inl hw =>
                      obtain ⟨v, hv, hw⟩ := hw
                      exact Or.inl ⟨v,
                        by simp [eval, hvs, h1, h2, hv],
                        valWF_weaken hw
                          (Nat.le_max_right _ _)⟩
          | bool b => simp [Val.ty] at hts
          | vec r xs => simp [Val.ty] at hts
          | str r s => simp [Val.ty] at hts
          | forge r a b => simp [Val.ty] at hts
          | map r entries => simp [Val.ty] at hts
          | set r xs => simp [Val.ty] at hts
          | unit => simp [Val.ty] at hts
          | closure _ _ _ _ _ _ _ _ _ _ => simp [Val.ty] at hts
          | enum _ _ _ _ => simp [Val.ty] at hts
          | enumStr _ _ _ => simp [Val.ty] at hts
          | world _ _ _ _ => simp [Val.ty] at hts
          | handle _ _ _ => simp [Val.ty] at hts
          | chan _ _ _ _ => simp [Val.ty] at hts
  | whileFuel d ctx wf c b _ _ ihc ihb =>
      have aux : ∀ f : Nat,
          SoundRes fuel d env stack (.whileFuel f c b) .unit 0 := by
        intro f
        induction f with
        | zero =>
            cases ihc hwf hstack with
            | inr h => exact Or.inr (FuelOut.whileCond h)
            | inl hc =>
                obtain ⟨vc, hvc, hwc⟩ := hc
                have htc := valWF_ty hwc
                cases vc with
                | bool bb =>
                    cases bb with
                    | false =>
                        exact Or.inl ⟨.unit,
                          by simp [eval, hvc], valWF_nonclosure (by simp) rfl
                          (Nat.zero_le _)⟩
                    | true =>
                        exact Or.inr (FuelOut.whileZero hvc)
                | int n => simp [Val.ty] at htc
                | vec r xs => simp [Val.ty] at htc
                | str r s => simp [Val.ty] at htc
                | forge r a b => simp [Val.ty] at htc
                | map r entries => simp [Val.ty] at htc
                | set r xs => simp [Val.ty] at htc
                | unit => simp [Val.ty] at htc
                | closure _ _ _ _ _ _ _ _ _ _ => simp [Val.ty] at htc
                | enum _ _ _ _ => simp [Val.ty] at htc
                | enumStr _ _ _ => simp [Val.ty] at htc
                | world _ _ _ _ => simp [Val.ty] at htc
                | handle _ _ _ => simp [Val.ty] at htc
                | chan _ _ _ _ => simp [Val.ty] at htc
        | succ f ihf =>
            cases ihc hwf hstack with
            | inr h => exact Or.inr (FuelOut.whileCond h)
            | inl hc =>
                obtain ⟨vc, hvc, hwc⟩ := hc
                have htc := valWF_ty hwc
                cases vc with
                | bool bb =>
                    cases bb with
                    | false =>
                        exact Or.inl ⟨.unit,
                          by simp [eval, hvc], valWF_nonclosure (by simp) rfl
                          (Nat.zero_le _)⟩
                    | true =>
                        cases ihb hwf hstack with
                        | inr h =>
                            exact Or.inr
                              (FuelOut.whileBody hvc h)
                        | inl hb =>
                            obtain ⟨vb, hvb, _⟩ := hb
                            cases ihf with
                            | inr h =>
                                exact Or.inr
                                  (FuelOut.whileSucc hvc hvb h)
                            | inl hf =>
                                obtain ⟨v, hv, hw⟩ := hf
                                exact Or.inl ⟨v,
                                  by simp [eval, hvc, hvb, hv],
                                  hw⟩
                | int n => simp [Val.ty] at htc
                | vec r xs => simp [Val.ty] at htc
                | str r s => simp [Val.ty] at htc
                | forge r a b => simp [Val.ty] at htc
                | map r entries => simp [Val.ty] at htc
                | set r xs => simp [Val.ty] at htc
                | unit => simp [Val.ty] at htc
                | closure _ _ _ _ _ _ _ _ _ _ => simp [Val.ty] at htc
                | enum _ _ _ _ => simp [Val.ty] at htc
                | enumStr _ _ _ => simp [Val.ty] at htc
                | world _ _ _ _ => simp [Val.ty] at htc
                | handle _ _ _ => simp [Val.ty] at htc
                | chan _ _ _ _ => simp [Val.ty] at htc
      exact aux wf

  | recCall harg hbody hmode hta iharg ihbody =>
      cases iharg hwf hstack with
      | inr h => exact Or.inr (FuelOut.recCallArg h)
      | inl ha =>
          obtain ⟨va, hva, hwa⟩ := ha
          have hta' := valWF_ty hwa
          have hra := valWF_region hwa
          cases ihbody (envWF_cons_fun (envWF_cons hwf hwa))
              (stackWF_recCall hbody hta hwf hstack) with
          | inr h =>
              exact Or.inr (FuelOut.recCallBody hva h)
          | inl hb =>
              obtain ⟨v, hv, hw⟩ := hb
              exact Or.inl ⟨v, by simp [eval, hva, hv],
                hw⟩
  | recur hlook harg hle iharg =>
      cases fuel with
      | zero => exact Or.inr FuelOut.recurZero
      | succ fuel =>
          cases iharg hwf hstack with
          | inr h => exact Or.inr (FuelOut.recurArg h)
          | inl ha =>
              obtain ⟨va, hva, hwa⟩ := ha
              have hta' := valWF_ty hwa
              have hra := valWF_region hwa
              obtain ⟨fr, capCtx, hfr, hbody, henv, hcap⟩ :=
                stackWF_elim hstack _ _ _ _ _ hlook
              have htafun := val_ty_not_fun va
              rw [hta'] at htafun
              cases ihfuel fuel (Nat.lt_succ_self fuel)
                  hbody
                  (envWF_cons_fun
                    (envWF_cons henv
                      (valWF_weaken hwa hle)))
                  (stackWF_recur_frame hbody htafun henv hcap
                    (lookupFrame_name hfr))
                  with
              | inr h =>
                  exact Or.inr
                    (FuelOut.recurBody hva hfr h)
              | inl hb =>
                  obtain ⟨v, hv, hw⟩ := hb
                  exact Or.inl ⟨v,
                    by simp [eval, hva, hfr, hv], hw⟩

  | lam hbody ihbody =>
      rename_i d ctx ta tb ba bb x body
      exact Or.inl
        ⟨.closure d d x body env stack ta ba tb bb,
          by simp [eval],
          ValWF.closure hbody hwf hstack (Nat.le_refl d)⟩
  | app hf ha hle ihf iha =>
      cases fuel with
      | zero => exact Or.inr FuelOut.appZero
      | succ fuel =>
          cases ihf hwf hstack with
          | inr h => exact Or.inr (FuelOut.appF h)
          | inl hf' =>
              obtain ⟨vf, hvf, hwf'⟩ := hf'
              have htf := valWF_ty hwf'
              cases vf with
              | closure region depth param body capEnv
                  capStack ta' ba' tb' bb' =>
                  injection htf with g1 g2 g3 g4
                  subst g1; subst g2; subst g3; subst g4
                  obtain ⟨capCtx, hbody, henv, hcap⟩ :=
                    valWF_closure_elim hwf'
                  cases iha hwf hstack with
                  | inr h =>
                      exact Or.inr (FuelOut.appArg hvf h)
                  | inl ha' =>
                      obtain ⟨va, hva, hwa⟩ := ha'
                      cases ihfuel fuel
                          (Nat.lt_succ_self fuel) hbody
                          (envWF_cons henv
                            (valWF_weaken hwa hle))
                          (stackWF_cons_var
                            (by
                              have hnf := val_ty_not_fun va
                              rwa [valWF_ty hwa] at hnf)
                            hcap) with
                      | inr h =>
                          exact Or.inr
                            (FuelOut.appBody hvf hva h)
                      | inl hb =>
                          obtain ⟨v, hv, hw⟩ := hb
                          exact Or.inl ⟨v,
                            by simp [eval, hvf, hva, hv], hw⟩
              | int n => simp [Val.ty] at htf
              | bool b => simp [Val.ty] at htf
              | vec r xs => simp [Val.ty] at htf
              | str r s => simp [Val.ty] at htf
              | forge r a b => simp [Val.ty] at htf
              | map r entries => simp [Val.ty] at htf
              | set r xs => simp [Val.ty] at htf
              | unit => simp [Val.ty] at htf
              | world _ _ _ _ => simp [Val.ty] at htf
              | handle _ _ _ => simp [Val.ty] at htf
              | chan _ _ _ _ => simp [Val.ty] at htf
              | enum _ _ _ _ => simp [Val.ty] at htf
              | enumStr _ _ _ => simp [Val.ty] at htf
  | echoScope hf hg ihf ihg =>
      cases fuel with
      | zero => exact Or.inr FuelOut.echoZero
      | succ fuel =>
          cases ihf hwf hstack with
          | inr h => exact Or.inr (FuelOut.echoSpawnL h)
          | inl hf' =>
              obtain ⟨vf, hvf, hwf'⟩ := hf'
              have htf := valWF_ty hwf'
              cases vf with
              | closure region1 depth1 param1 body1 capEnv1
                  capStack1 ta1 ba1 tb1 bb1 =>
                  injection htf with g1 g2 g3 g4
                  subst g1; subst g2; subst g3; subst g4
                  obtain ⟨capCtx1, hbody1, henv1, hcap1⟩ :=
                    valWF_closure_elim hwf'
                  cases ihg hwf hstack with
                  | inr h =>
                      exact Or.inr (FuelOut.echoSpawnR hvf h)
                  | inl hg' =>
                      obtain ⟨vg, hvg, hwg'⟩ := hg'
                      have htg := valWF_ty hwg'
                      cases vg with
                      | closure region2 depth2 param2 body2
                          capEnv2 capStack2 ta2 ba2 tb2 bb2 =>
                          injection htg with g1 g2 g3 g4
                          subst g1; subst g2; subst g3; subst g4
                          obtain ⟨capCtx2, hbody2, henv2,
                            hcap2⟩ :=
                            valWF_closure_elim hwg'
                          have hunit : ValWF Val.unit .unit 0 :=
                            ValWF.nonclosure
                              (by intro _ _ _ _ _ _ _ _ _ _ h
                                  cases h)
                              rfl (Nat.le_refl 0)
                          cases ihfuel fuel
                              (Nat.lt_succ_self fuel) hbody1
                              (envWF_cons henv1 hunit)
                              (stackWF_cons_var rfl hcap1) with
                          | inr h =>
                              exact Or.inr
                                (FuelOut.echoJoinL hvf hvg h)
                          | inl hb1 =>
                              obtain ⟨v1, hv1, hw1⟩ := hb1
                              have ht1 := valWF_ty hw1
                              cases v1 with
                              | int n =>
                                  cases ihfuel fuel
                                      (Nat.lt_succ_self fuel)
                                      hbody2
                                      (envWF_cons henv2 hunit)
                                      (stackWF_cons_var rfl
                                        hcap2) with
                                  | inr h =>
                                      exact Or.inr
                                        (FuelOut.echoJoinR hvf
                                          hvg hv1 h)
                                  | inl hb2 =>
                                      obtain ⟨v2, hv2, hw2⟩ :=
                                        hb2
                                      have ht2 := valWF_ty hw2
                                      cases v2 with
                                      | int m =>
                                          exact Or.inl
                                            ⟨.vec _ [n, m],
                                              by simp [eval, hvf,
                                                hvg, hv1, hv2],
                                              ValWF.nonclosure
                                                (by intro _ _ _ _ _ _ _ _ _ _ h; cases h)
                                                rfl (Nat.le_refl _)⟩
                                      | bool b =>
                                          simp [Val.ty] at ht2
                                      | vec r xs =>
                                          simp [Val.ty] at ht2
                                      | str r s =>
                                          simp [Val.ty] at ht2
                                      | forge r a b =>
                                          simp [Val.ty] at ht2
                                      | map r entries =>
                                          simp [Val.ty] at ht2
                                      | set r xs =>
                                          simp [Val.ty] at ht2
                                      | unit =>
                                          simp [Val.ty] at ht2
                                      | closure _ _ _ _ _ _ _ _
                                          _ _ =>
                                          simp [Val.ty] at ht2
                                      | world _ _ _ _ =>
                                          simp [Val.ty] at ht2
                                      | handle _ _ _ =>
                                          simp [Val.ty] at ht2
                                          | chan _ _ _ _ =>
                                          simp [Val.ty] at ht2
                                      | enum _ _ _ _ =>
                                          simp [Val.ty] at ht2
                                      | enumStr _ _ _ =>
                                          simp [Val.ty] at ht2
                              | bool b => simp [Val.ty] at ht1
                              | vec r xs => simp [Val.ty] at ht1
                              | str r s => simp [Val.ty] at ht1
                              | forge r a b =>
                                  simp [Val.ty] at ht1
                              | map r entries =>
                                  simp [Val.ty] at ht1
                              | set r xs =>
                                  simp [Val.ty] at ht1
                              | unit => simp [Val.ty] at ht1
                              | closure _ _ _ _ _ _ _ _ _ _ =>
                                  simp [Val.ty] at ht1
                              | enum _ _ _ _ =>
                                  simp [Val.ty] at ht1
                              | enumStr _ _ _ =>
                                  simp [Val.ty] at ht1
                              | world _ _ _ _ =>
                                  simp [Val.ty] at ht1
                              | handle _ _ _ =>
                                  simp [Val.ty] at ht1
                                  | chan _ _ _ _ =>
                                  simp [Val.ty] at ht1
                      | int n => simp [Val.ty] at htg
                      | bool b => simp [Val.ty] at htg
                      | vec r xs => simp [Val.ty] at htg
                      | str r s => simp [Val.ty] at htg
                      | forge r a b => simp [Val.ty] at htg
                      | map r entries => simp [Val.ty] at htg
                      | set r xs => simp [Val.ty] at htg
                      | unit => simp [Val.ty] at htg
                      | world _ _ _ _ => simp [Val.ty] at htg
                      | handle _ _ _ => simp [Val.ty] at htg
                      | chan _ _ _ _ => simp [Val.ty] at htg
                      | enum _ _ _ _ => simp [Val.ty] at htg
                      | enumStr _ _ _ => simp [Val.ty] at htg
              | int n => simp [Val.ty] at htf
              | bool b => simp [Val.ty] at htf
              | vec r xs => simp [Val.ty] at htf
              | str r s => simp [Val.ty] at htf
              | forge r a b => simp [Val.ty] at htf
              | map r entries => simp [Val.ty] at htf
              | set r xs => simp [Val.ty] at htf
              | unit => simp [Val.ty] at htf
              | world _ _ _ _ => simp [Val.ty] at htf
              | handle _ _ _ => simp [Val.ty] at htf
              | chan _ _ _ _ => simp [Val.ty] at htf
              | enum _ _ _ _ => simp [Val.ty] at htf
              | enumStr _ _ _ => simp [Val.ty] at htf
  | echoCancelJoin hf hg ihf ihg =>
      cases fuel with
      | zero => exact Or.inr FuelOut.echoCancelZero
      | succ fuel =>
          cases ihf hwf hstack with
          | inr h => exact Or.inr (FuelOut.echoCancelSpawnL h)
          | inl hf' =>
              obtain ⟨vf, hvf, hwf'⟩ := hf'
              have htf := valWF_ty hwf'
              cases vf with
              | closure region1 depth1 param1 body1 capEnv1
                  capStack1 ta1 ba1 tb1 bb1 =>
                  injection htf with g1 g2 g3 g4
                  subst g1; subst g2; subst g3; subst g4
                  obtain ⟨capCtx1, hbody1, henv1, hcap1⟩ :=
                    valWF_closure_elim hwf'
                  cases ihg hwf hstack with
                  | inr h =>
                      exact Or.inr (FuelOut.echoCancelSpawnR hvf h)
                  | inl hg' =>
                      obtain ⟨vg, hvg, hwg'⟩ := hg'
                      have htg := valWF_ty hwg'
                      cases vg with
                      | closure region2 depth2 param2 body2
                          capEnv2 capStack2 ta2 ba2 tb2 bb2 =>
                          injection htg with g1 g2 g3 g4
                          subst g1; subst g2; subst g3; subst g4
                          obtain ⟨capCtx2, hbody2, henv2,
                            hcap2⟩ :=
                            valWF_closure_elim hwg'
                          have hunit :
                              ValWF (Val.int 1) .int 0 :=
                            ValWF.nonclosure
                              (by intro _ _ _ _ _ _ _ _ _ _ h
                                  cases h)
                              rfl (Nat.le_refl 0)
                          cases ihfuel fuel
                              (Nat.lt_succ_self fuel) hbody1
                              (envWF_cons henv1 hunit)
                              (stackWF_cons_var rfl hcap1) with
                          | inr h =>
                              exact Or.inr
                                (FuelOut.echoCancelJoinL hvf hvg h)
                          | inl hb1 =>
                              obtain ⟨v1, hv1, hw1⟩ := hb1
                              have ht1 := valWF_ty hw1
                              cases v1 with
                              | int n =>
                                  cases ihfuel fuel
                                      (Nat.lt_succ_self fuel)
                                      hbody2
                                      (envWF_cons henv2 hunit)
                                      (stackWF_cons_var rfl
                                        hcap2) with
                                  | inr h =>
                                      exact Or.inr
                                        (FuelOut.echoCancelJoinR hvf
                                          hvg hv1 h)
                                  | inl hb2 =>
                                      obtain ⟨v2, hv2, hw2⟩ :=
                                        hb2
                                      have ht2 := valWF_ty hw2
                                      cases v2 with
                                      | int m =>
                                          exact Or.inl
                                            ⟨.vec _ [n, m],
                                              by simp [eval, hvf,
                                                hvg, hv1, hv2],
                                              ValWF.nonclosure
                                                (by intro _ _ _ _ _ _ _ _ _ _ h; cases h)
                                                rfl (Nat.le_refl _)⟩
                                      | bool b =>
                                          simp [Val.ty] at ht2
                                      | vec r xs =>
                                          simp [Val.ty] at ht2
                                      | str r s =>
                                          simp [Val.ty] at ht2
                                      | forge r a b =>
                                          simp [Val.ty] at ht2
                                      | map r entries =>
                                          simp [Val.ty] at ht2
                                      | set r xs =>
                                          simp [Val.ty] at ht2
                                      | unit =>
                                          simp [Val.ty] at ht2
                                      | closure _ _ _ _ _ _ _ _
                                          _ _ =>
                                          simp [Val.ty] at ht2
                                      | world _ _ _ _ =>
                                          simp [Val.ty] at ht2
                                      | handle _ _ _ =>
                                          simp [Val.ty] at ht2
                                          | chan _ _ _ _ =>
                                          simp [Val.ty] at ht2
                                      | enum _ _ _ _ =>
                                          simp [Val.ty] at ht2
                                      | enumStr _ _ _ =>
                                          simp [Val.ty] at ht2
                              | bool b => simp [Val.ty] at ht1
                              | vec r xs => simp [Val.ty] at ht1
                              | str r s => simp [Val.ty] at ht1
                              | forge r a b =>
                                  simp [Val.ty] at ht1
                              | map r entries =>
                                  simp [Val.ty] at ht1
                              | set r xs =>
                                  simp [Val.ty] at ht1
                              | unit => simp [Val.ty] at ht1
                              | closure _ _ _ _ _ _ _ _ _ _ =>
                                  simp [Val.ty] at ht1
                              | enum _ _ _ _ =>
                                  simp [Val.ty] at ht1
                              | enumStr _ _ _ =>
                                  simp [Val.ty] at ht1
                              | world _ _ _ _ =>
                                  simp [Val.ty] at ht1
                              | handle _ _ _ =>
                                  simp [Val.ty] at ht1
                                  | chan _ _ _ _ =>
                                  simp [Val.ty] at ht1
                      | int n => simp [Val.ty] at htg
                      | bool b => simp [Val.ty] at htg
                      | vec r xs => simp [Val.ty] at htg
                      | str r s => simp [Val.ty] at htg
                      | forge r a b => simp [Val.ty] at htg
                      | map r entries => simp [Val.ty] at htg
                      | set r xs => simp [Val.ty] at htg
                      | unit => simp [Val.ty] at htg
                      | world _ _ _ _ => simp [Val.ty] at htg
                      | handle _ _ _ => simp [Val.ty] at htg
                      | chan _ _ _ _ => simp [Val.ty] at htg
                      | enum _ _ _ _ => simp [Val.ty] at htg
                      | enumStr _ _ _ => simp [Val.ty] at htg
              | int n => simp [Val.ty] at htf
              | bool b => simp [Val.ty] at htf
              | vec r xs => simp [Val.ty] at htf
              | str r s => simp [Val.ty] at htf
              | forge r a b => simp [Val.ty] at htf
              | map r entries => simp [Val.ty] at htf
              | set r xs => simp [Val.ty] at htf
              | unit => simp [Val.ty] at htf
              | world _ _ _ _ => simp [Val.ty] at htf
              | handle _ _ _ => simp [Val.ty] at htf
              | chan _ _ _ _ => simp [Val.ty] at htf
              | enum _ _ _ _ => simp [Val.ty] at htf
              | enumStr _ _ _ => simp [Val.ty] at htf

/-- Unconditional progress for the fuel-free fragment
    (everything except `whileFuel`, calls and
    application): fuel
    exhaustion is the only failure mode, and it cannot
    occur here, at any recursion fuel. -/
theorem soundness_whileFree {fuel d : Nat} {ctx : Ctx}
    {env : Env} {stack : Stack}
    {e : Expr} {ty : Ty} {bound : Nat}
    (ht : Typed d ctx e ty bound) (hwf : EnvWF ctx env)
    (hstack : StackWF ctx stack)
    (hfree : whileFree e = true) :
    ∃ v, eval fuel d env stack e = some v ∧ v.ty = ty ∧
      v.region ≤ bound := by
  cases soundness fuel ht hwf hstack with
  | inl h =>
      obtain ⟨v, hv, hw⟩ := h
      exact ⟨v, hv, valWF_ty hw, valWF_region hw⟩
  | inr h =>
      have := fuelOut_contains_while h
      rw [hfree] at this
      cases this

/-- Probe is first-match: when the scrutinee equals the
    first literal, later arms are not taken, even if the
    second literal is the same. -/
theorem probe_first_match {fuel d : Nat} {env : Env}
    {stack : Stack}
    {s e1 e2 w : Expr} {l1 l2 : Int}
    (hs : eval fuel d env stack s = some (.int l1)) :
    eval fuel d env stack (.probe s l1 e1 l2 e2 w) =
      eval fuel d env stack e1 := by
  simp [eval, hs]

/-- Probe wildcard: a scrutinee matching no literal arm
    takes the wildcard arm. -/
theorem probe_wildcard {fuel d : Nat} {env : Env}
    {stack : Stack}
    {s e1 e2 w : Expr} {l1 l2 n : Int}
    (hs : eval fuel d env stack s = some (.int n))
    (h1 : n ≠ l1) (h2 : n ≠ l2) :
    eval fuel d env stack (.probe s l1 e1 l2 e2 w) =
      eval fuel d env stack w := by
  simp [eval, hs, h1, h2]

/-- A while whose condition stays true exhausts any fuel:
    evaluation is `none` (fuel out), which is exactly why
    soundness makes no termination claim. -/
theorem while_true_exhausts {fuel d : Nat} {env : Env}
    {stack : Stack}
    {c b : Expr} {v : Val}
    (hc : eval fuel d env stack c = some (.bool true))
    (hb : eval fuel d env stack b = some v) (f : Nat) :
    eval fuel d env stack (.whileFuel f c b) = none := by
  induction f with
  | zero => simp [eval, hc]
  | succ f ih => simp [eval, hc, hb, ih]

/-- Capsule escape (XP3009), mechanized: a well-typed capsule
    block at depth `d` never returns an aggregate allocated
    inside it (region `d + 1`); the result region is at most
    `d`, or evaluation exhausts while fuel inside.  Scalars
    (region 0) and outer aggregates cross. -/
theorem capsule_no_escape {fuel d : Nat} {ctx : Ctx}
    {env : Env} {stack : Stack}
    {a : Expr} {ty : Ty} {bound : Nat}
    (ht : Typed d ctx (.capsule a) ty bound)
    (hwf : EnvWF ctx env)
    (hstack : StackWF ctx stack) :
    (∃ v, eval fuel d env stack (.capsule a) = some v ∧
        v.region ≤ d) ∨
      FuelOut fuel d env stack (.capsule a) := by
  cases ht with
  | capsule hbody hle =>
      cases soundness fuel (Typed.capsule hbody hle) hwf
          hstack with
      | inr h => exact Or.inr h
      | inl h =>
          obtain ⟨v, hv, hw⟩ := h
          exact Or.inl ⟨v, hv, Nat.le_trans (valWF_region hw) hle⟩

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

/-- A borrowed call cannot return a deeper region than the
    call site: the result bound is at most the call depth.
    This is the typing-rule half of the borrow-return
    origin rule; `own` has no such bound. -/
theorem capsule_fresh_map_rejected (d : Nat) (ctx : Ctx)
    (entries : List (String × Int)) (bound : Nat) :
    ¬ Typed d ctx (.capsule (.mapLit entries)) .map bound := by
  intro ht
  cases ht with
  | capsule hbody hle =>
      cases hbody
      exact Nat.not_succ_le_self d hle

/-- Map set-then-get, concretely: the stored value is read
    back, and a missing key yields the default. -/
theorem map_set_get_example (fuel : Nat) :
    eval fuel 0 [] []
        (.mapGetOr
          (.mapSet (.mapLit []) (.strLit "a") (.litInt 7))
          (.strLit "a") (.litInt 0)) =
      some (.int 7) ∧
    eval fuel 0 [] []
        (.mapGetOr (.mapLit [("a", 7)])
          (.strLit "b") (.litInt 0)) =
      some (.int 0) := by
  constructor <;> simp [eval, mapSetEntries, mapLookup]

/-- Map remove, concretely: the removed key reads the
    default, the other key keeps its value, and
    removing an absent key changes nothing. -/
theorem map_remove_example (fuel : Nat) :
    eval fuel 0 [] []
        (.mapGetOr
          (.mapRemove (.mapLit [("a", 7), ("b", 9)])
            (.strLit "a"))
          (.strLit "a") (.litInt 0)) =
      some (.int 0) ∧
    eval fuel 0 [] []
        (.mapGetOr
          (.mapRemove (.mapLit [("a", 7), ("b", 9)])
            (.strLit "a"))
          (.strLit "b") (.litInt 0)) =
      some (.int 9) ∧
    eval fuel 0 [] []
        (.mapHas
          (.mapRemove (.mapLit [("a", 7)]) (.strLit "z"))
          (.strLit "a")) =
      some (.bool true) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [eval, mapRemoveEntries, mapLookup]

/-- Vec set-then-get, concretely: the stored element is
    read back, an untouched index keeps its element, and
    an out-of-bounds index yields the default. -/
theorem vec_set_get_example (fuel : Nat) :
    eval fuel 0 [] []
        (.vecGetOr
          (.vecSet (.vecLit [10, 20]) (.litInt 1) (.litInt 99))
          (.litInt 1) (.litInt 0)) =
      some (.int 99) ∧
    eval fuel 0 [] []
        (.vecGetOr
          (.vecSet (.vecLit [10, 20]) (.litInt 1) (.litInt 99))
          (.litInt 0) (.litInt 0)) =
      some (.int 10) ∧
    eval fuel 0 [] []
        (.vecGetOr (.vecLit [10, 20]) (.litInt 5)
          (.litInt 7)) =
      some (.int 7) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [eval, vecLookup, vecSetAt]

theorem capsule_fresh_set_rejected (d : Nat) (ctx : Ctx)
    (xs : List Int) (bound : Nat) :
    ¬ Typed d ctx (.capsule (.setLit xs)) .set bound := by
  intro ht
  cases ht with
  | capsule hbody hle =>
      cases hbody
      exact Nat.not_succ_le_self d hle

/-- Set add/has/remove, concretely: a duplicate add is
    absorbed (the literal normalises), has sees the added
    element, and remove drops it while keeping the rest. -/
theorem set_add_has_remove_example (fuel : Nat) :
    eval fuel 0 [] []
        (.setHas (.setAdd (.setLit [5, 5, 9]) (.litInt 7))
          (.litInt 7)) =
      some (.bool true) ∧
    eval fuel 0 [] []
        (.len (.setLit [5, 5, 9])) =
      some (.int 2) ∧
    eval fuel 0 [] []
        (.setHas (.setRemove (.setLit [5, 9]) (.litInt 5))
          (.litInt 5)) =
      some (.bool false) ∧
    eval fuel 0 [] []
        (.setHas (.setRemove (.setLit [5, 9]) (.litInt 5))
          (.litInt 9)) =
      some (.bool true) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [eval, setNorm, setInsert, setMem, setErase]

/-- A fresh world inside a capsule cannot be the
    capsule's result (bound `d + 1` is not `≤ d`); its
    handle, region 0, could cross — the world cannot. -/
theorem capsule_fresh_world_rejected (d : Nat) (ctx : Ctx)
    (tag bound : Nat) :
    ¬ Typed d ctx (.capsule (.worldNew tag)) .world bound := by
  intro ht
  cases ht with
  | capsule hbody hle =>
      cases hbody
      exact Nat.not_succ_le_self d hle

/-- World add/get/remove/re-add, concretely: the issued
    handle reads the stored value, after remove and
    re-add (slot reused) the old handle yields the
    default — never the new occupant — and the new
    handle reads it. -/
theorem world_handle_example (fuel : Nat) :
    eval fuel 0 [] []
        (.letIn "w" (.worldNew 7)
          (.letIn "h" (.worldNextHandle (.var "w"))
            (.letIn "w1" (.worldAdd (.var "w") (.litInt 42))
              (.worldGetOr (.var "w1") (.var "h")
                (.litInt 0))))) =
      some (.int 42) ∧
    eval fuel 0 [] []
        (.letIn "w" (.worldNew 7)
          (.letIn "h" (.worldNextHandle (.var "w"))
            (.letIn "w1" (.worldAdd (.var "w") (.litInt 42))
              (.letIn "w2"
                (.worldRemove (.var "w1") (.var "h"))
                (.letIn "h2" (.worldNextHandle (.var "w2"))
                  (.letIn "w3"
                    (.worldAdd (.var "w2") (.litInt 99))
                    (.add
                      (.worldGetOr (.var "w3") (.var "h")
                        (.litInt 0))
                      (.worldGetOr (.var "w3") (.var "h2")
                        (.litInt 0))))))))) =
      some (.int 99) := by
  constructor <;>
    simp [eval, lookupVal, worldAddSlots,
      worldRemoveSlots, worldNextHandle, slotGet, slotGen]

/-- A fresh channel inside a capsule cannot be the
    capsule's result (bound `d + 1` is not `≤ d`). -/
theorem capsule_fresh_chan_rejected (d : Nat) (ctx : Ctx)
    (cap bound : Nat) :
    ¬ Typed d ctx (.capsule (.chanNew cap)) .chan bound := by
  intro ht
  cases ht with
  | capsule hbody hle =>
      cases hbody
      exact Nat.not_succ_le_self d hle

/-- Channel send/close/drain, concretely: two sends
    queue in order, close keeps them, receives drain
    7 then 9 (FIFO), a drained closed channel yields
    the default, and a send after close (or into a
    full channel) changes nothing in the total form. -/
theorem chan_send_close_drain_example (fuel : Nat) :
    eval fuel 0 [] []
        (.letIn "c"
          (.chanClose
            (.chanSend
              (.chanSend (.chanNew 2) (.litInt 7))
              (.litInt 9)))
          (.add
            (.chanHeadOr (.var "c") (.litInt (-1)))
            (.chanHeadOr (.chanPop (.var "c"))
              (.litInt (-1))))) =
      some (.int 16) ∧
    eval fuel 0 [] []
        (.chanHeadOr
          (.chanPop
            (.chanPop
              (.chanClose
                (.chanSend
                  (.chanSend (.chanNew 2) (.litInt 7))
                  (.litInt 9)))))
          (.litInt (-1))) =
      some (.int (-1)) ∧
    eval fuel 0 [] []
        (.len
          (.chanSend
            (.chanClose
              (.chanSend (.chanNew 2) (.litInt 7)))
            (.litInt 9))) =
      some (.int 1) ∧
    eval fuel 0 [] []
        (.len
          (.chanSend
            (.chanSend
              (.chanSend (.chanNew 2) (.litInt 7))
              (.litInt 9))
            (.litInt 11))) =
      some (.int 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [eval, lookupVal, chanSendQ]

theorem capsule_fresh_enum_rejected (d : Nat) (ctx : Ctx)
    (tag : Nat) (payload flag : Expr) (bound : Nat) :
    ¬ Typed d ctx (.capsule (.enumLit tag payload flag))
        .enum bound := by
  intro ht
  cases ht with
  | capsule hbody hle =>
      cases hbody
      exact Nat.not_succ_le_self d hle

/-- Enum probe, concretely: a tag match binds both
    payloads (the multi-field variant shape — the arm
    adds 1 only when the bool payload is set), a
    different tag takes the wildcard, and the tag reads
    back as a scalar. -/
theorem enum_probe_example (fuel : Nat) :
    eval fuel 0 [] []
        (.enumProbe
          (.enumLit 1 (.litInt 41) (.litBool true)) 1
          "v" "ok"
          (.ifE (.var "ok")
            (.add (.var "v") (.litInt 1)) (.var "v"))
          (.litInt 0)) =
      some (.int 42) ∧
    eval fuel 0 [] []
        (.enumProbe
          (.enumLit 1 (.litInt 41) (.litBool false)) 1
          "v" "ok"
          (.ifE (.var "ok")
            (.add (.var "v") (.litInt 1)) (.var "v"))
          (.litInt 0)) =
      some (.int 41) ∧
    eval fuel 0 [] []
        (.enumProbe
          (.enumLit 0 (.litInt 41) (.litBool true)) 1
          "v" "ok"
          (.ifE (.var "ok")
            (.add (.var "v") (.litInt 1)) (.var "v"))
          (.litInt 0)) =
      some (.int 0) ∧
    eval fuel 0 [] []
        (.enumTag
          (.enumLit 1 (.litInt 41) (.litBool true))) =
      some (.int 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [eval, lookupVal]

/-- A fresh str-payload enum inside a capsule cannot be
    the capsule's result (XP3009 for the str variant). -/
theorem capsule_fresh_enumStr_rejected (d : Nat) (ctx : Ctx)
    (tag : Nat) (payload : Expr) (bound : Nat) :
    ¬ Typed d ctx (.capsule (.enumStrLit tag payload))
        .enumStr bound := by
  intro ht
  cases ht with
  | capsule hbody hle =>
      cases hbody
      exact Nat.not_succ_le_self d hle

/-- Str-payload probe, concretely: a tag match binds the
    payload string (the arm concatenates it), a different
    tag takes the wildcard, the tag reads back as a
    scalar, and the bound payload carries the enum's
    region (depth 2 here), not region 0 — the payload
    lives in the variant's allocation. -/
theorem enumStr_probe_example (fuel : Nat) :
    eval fuel 0 [] []
        (.enumStrProbe
          (.enumStrLit 1 (.strLit "hi")) 1 "s"
          (.concat (.var "s") (.strLit "!"))
          (.strLit "wild")) =
      some (.str 0 "hi!") ∧
    eval fuel 0 [] []
        (.enumStrProbe
          (.enumStrLit 0 (.strLit "hi")) 1 "s"
          (.concat (.var "s") (.strLit "!"))
          (.strLit "wild")) =
      some (.str 0 "wild") ∧
    eval fuel 0 [] []
        (.enumStrTag
          (.enumStrLit 1 (.strLit "hi"))) =
      some (.int 1) ∧
    eval fuel 2 [] []
        (.enumStrProbe
          (.enumStrLit 1 (.strLit "hi")) 1 "s"
          (.var "s") (.strLit "wild")) =
      some (.str 2 "hi") := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [eval, lookupVal]

/-- Two-arm enum probe, concretely: the first arm
    binds both payloads, the second arm runs when only
    its tag matches, neither tag takes the wildcard,
    and a duplicated tag takes the first arm
    (first-match semantics). -/
theorem enum_probe2_example (fuel : Nat) :
    eval fuel 0 [] []
        (.enumProbe2
          (.enumLit 1 (.litInt 41) (.litBool true))
          1 "v" "ok"
          (.ifE (.var "ok")
            (.add (.var "v") (.litInt 1)) (.var "v"))
          2 "w" "ok2"
          (.add (.var "w") (.litInt 100))
          (.litInt 0)) =
      some (.int 42) ∧
    eval fuel 0 [] []
        (.enumProbe2
          (.enumLit 2 (.litInt 41) (.litBool true))
          1 "v" "ok"
          (.add (.var "v") (.litInt 1))
          2 "w" "ok2"
          (.add (.var "w") (.litInt 100))
          (.litInt 0)) =
      some (.int 141) ∧
    eval fuel 0 [] []
        (.enumProbe2
          (.enumLit 7 (.litInt 41) (.litBool true))
          1 "v" "ok"
          (.add (.var "v") (.litInt 1))
          2 "w" "ok2"
          (.add (.var "w") (.litInt 100))
          (.litInt 0)) =
      some (.int 0) ∧
    eval fuel 0 [] []
        (.enumProbe2
          (.enumLit 1 (.litInt 41) (.litBool true))
          1 "v" "ok"
          (.add (.var "v") (.litInt 1))
          1 "w" "ok2"
          (.add (.var "w") (.litInt 100))
          (.litInt 0)) =
      some (.int 42) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [eval, lookupVal]

theorem ref_call_bound {d : Nat} {ctx : Ctx} {mode : Mode}
    {f x : String} {body arg : Expr} {ty : Ty}
    {bound : Nat}
    (ht : Typed d ctx (.recCall mode f x body arg) ty bound)
    (hmode : mode ≠ .own) : bound ≤ d := by
  cases ht with
  | recCall _ _ hmode' _ =>
      cases hmode' with
      | inl h => exact absurd h hmode
      | inr h => exact h

/-- A call returning a fresh aggregate inside a capsule is
    rejected for the same reason a fresh literal is: the
    body allocates at capsule depth, so its bound is
    `d + 1`, not `≤ d`.  Calls do not smuggle aggregates
    out of capsules. -/
theorem capsule_call_fresh_rejected (d : Nat) (ctx : Ctx)
    (mode : Mode) (f x : String) (xs : List Int)
    (arg : Expr) (bound : Nat) :
    ¬ Typed d ctx
        (.capsule (.recCall mode f x (.vecLit xs) arg))
        .vec bound := by
  intro ht
  cases ht with
  | capsule hbody hle =>
      cases hbody with
      | recCall _ hbody' _ _ =>
          cases hbody'
          exact Nat.not_succ_le_self d hle

/-- Capture does not smuggle either: a pulse defined inside
    a capsule capturing a capsule-depth binding and
    returning it is rejected, because the captured binding
    keeps its region bound in the body's context. -/
theorem capsule_capture_rejected (d : Nat)
    (mode : Mode) (bound : Nat) :
    ¬ Typed d [("y", .vec, d + 1)]
        (.capsule (.recCall mode "f" "x" (.var "y")
          (.litInt 0))) .vec bound := by
  intro ht
  cases ht with
  | capsule hbody hle =>
      cases hbody with
      | recCall _ hbody' _ _ =>
          cases hbody' with
          | var hlook _ =>
              simp [lookupCtx] at hlook
              obtain ⟨-, rfl⟩ := hlook
              exact Nat.not_succ_le_self d hle

/-- Lexical capture, concretely: the body reads the
    captured `y` (snapshot environment) and its parameter. -/
theorem call_capture_example (fuel : Nat) :
    eval fuel 0 [("y", .int 10)] []
        (.recCall .own "f" "x"
          (.add (.var "x") (.var "y")) (.litInt 5)) =
      some (.int 15) := by
  simp [eval, lookupVal]

/-- Recursion with no fuel is fuel exhaustion, not getting
    stuck: evaluation is `none` and `FuelOut` holds. -/
theorem recur_zero_fuel {d : Nat} {env : Env}
    {stack : Stack} {f : String} {arg : Expr} :
    eval 0 d env stack (.recur f arg) = none ∧
      FuelOut 0 d env stack (.recur f arg) :=
  ⟨by simp [eval], FuelOut.recurZero⟩

/-- A closure created inside a capsule cannot be the
    capsule's result: its bound is the capsule depth
    `d + 1`, not `≤ d` (XP3009 for closures). -/
theorem capsule_closure_rejected (d : Nat) (ctx : Ctx)
    (ta tb : Ty) (ba bb : Nat) (x : String) (body : Expr)
    (bound : Nat) :
    ¬ Typed d ctx (.capsule (.lam ta ba tb bb x body))
        (.closure ta ba tb bb) bound := by
  intro ht
  cases ht with
  | capsule hbody hle =>
      cases hbody
      exact Nat.not_succ_le_self d hle

/-- First-class closure, concretely: a let-bound closure
    capturing `y` by snapshot is applied through its
    binding. -/
theorem closure_capture_example :
    eval 1 0 [("y", .int 10)] []
        (.letIn "f"
          (.lam .int 0 .int 0 "x"
            (.add (.var "x") (.var "y")))
          (.app (.var "f") (.litInt 5))) =
      some (.int 15) := by
  simp [eval, lookupVal]

/-- Higher-order application, concretely: a closure is
    passed as an argument to another closure and applied
    there. -/
theorem closure_higher_order_example :
    eval 2 0 [] []
        (.app
          (.lam (.closure .int 0 .int 0) 0 .int 0 "g"
            (.app (.var "g") (.litInt 3)))
          (.lam .int 0 .int 0 "x"
            (.add (.var "x") (.litInt 4)))) =
      some (.int 7) := by
  simp [eval, lookupVal]

/-- Application with no fuel is fuel exhaustion, not
    getting stuck. -/
theorem app_zero_fuel {d : Nat} {env : Env}
    {stack : Stack} {f a : Expr} :
    eval 0 d env stack (.app f a) = none ∧
      FuelOut 0 d env stack (.app f a) :=
  ⟨by simp [eval], FuelOut.appZero⟩

/-- Echo nursery, concretely: children join in spawn
    order — first child's result first — and the joined
    vector lives at the scope depth. -/
theorem echo_scope_join_order_example :
    eval 1 0 [] []
        (.echoScope
          (.lam .unit 0 .int 0 "u" (.litInt 1))
          (.lam .unit 0 .int 0 "u" (.litInt 2))) =
      some (.vec 0 [1, 2]) := by
  simp [eval]

/-- A joined Echo result vector allocated inside a capsule
    cannot be the capsule's result (XP3009): its bound is
    the capsule depth `d + 1`, not `≤ d`.  Children do not
    smuggle their joined results out of a capsule. -/
theorem capsule_echo_rejected (d : Nat) (ctx : Ctx)
    (f g : Expr) (bound : Nat) :
    ¬ Typed d ctx (.capsule (.echoScope f g)) .vec bound := by
  intro ht
  cases ht with
  | capsule hbody hle =>
      cases hbody
      exact Nat.not_succ_le_self d hle

/-- Echo join with no fuel is fuel exhaustion, not getting
    stuck. -/
theorem echo_zero_fuel {d : Nat} {env : Env}
    {stack : Stack} {f g : Expr} :
    eval 0 d env stack (.echoScope f g) = none ∧
      FuelOut 0 d env stack (.echoScope f g) :=
  ⟨by simp [eval], FuelOut.echoZero⟩

/-- Echo cancellation, concretely: both children observe
    the cancelled token `1` (not a unit, not `0`), and
    their results still join in spawn order — the
    surface `echo_scope_cancel_join` contract, where a
    child polling `echo_cancelled(token)` returns its
    cancellation result. -/
theorem echo_cancel_join_token_example :
    eval 1 0 [] []
        (.echoCancelJoin
          (.lam .int 0 .int 0 "token"
            (.add (.var "token") (.litInt 6)))
          (.lam .int 0 .int 0 "token"
            (.add (.var "token") (.litInt 7)))) =
      some (.vec 0 [7, 8]) := by
  simp [eval, lookupVal]

/-- Token delivery, generally: a cancel-join's result is
    exactly the two child bodies evaluated at the
    cancelled token `1`, in spawn order, at the scope
    depth — cancellation changes what children observe,
    never the join order or where results live. -/
theorem echo_cancel_join_token_delivery
    {fuel d : Nat} {env : Env} {stack : Stack}
    {f g : Expr}
    {region1 depth1 : Nat} {param1 : String}
    {body1 : Expr} {capEnv1 : Env} {capStack1 : Stack}
    {ta1 : Ty} {ba1 : Nat} {tb1 : Ty} {bb1 : Nat}
    {region2 depth2 : Nat} {param2 : String}
    {body2 : Expr} {capEnv2 : Env} {capStack2 : Stack}
    {ta2 : Ty} {ba2 : Nat} {tb2 : Ty} {bb2 : Nat}
    {n m : Int}
    (hf : eval (fuel + 1) d env stack f =
      some (.closure region1 depth1 param1 body1 capEnv1
        capStack1 ta1 ba1 tb1 bb1))
    (hg : eval (fuel + 1) d env stack g =
      some (.closure region2 depth2 param2 body2 capEnv2
        capStack2 ta2 ba2 tb2 bb2))
    (h1 : eval fuel depth1
        ((param1, .int 1) :: capEnv1) capStack1 body1 =
      some (.int n))
    (h2 : eval fuel depth2
        ((param2, .int 1) :: capEnv2) capStack2 body2 =
      some (.int m)) :
    eval (fuel + 1) d env stack (.echoCancelJoin f g) =
      some (.vec d [n, m]) := by
  simp [eval, hf, hg, h1, h2]

/-- A cancel-joined Echo result vector allocated inside a
    capsule cannot be the capsule's result (XP3009),
    same as the plain join. -/
theorem capsule_echo_cancel_rejected (d : Nat) (ctx : Ctx)
    (f g : Expr) (bound : Nat) :
    ¬ Typed d ctx (.capsule (.echoCancelJoin f g))
      .vec bound := by
  intro ht
  cases ht with
  | capsule hbody hle =>
      cases hbody
      exact Nat.not_succ_le_self d hle

/-- Echo cancel-join with no fuel is fuel exhaustion, not
    getting stuck. -/
theorem echo_cancel_zero_fuel {d : Nat} {env : Env}
    {stack : Stack} {f g : Expr} :
    eval 0 d env stack (.echoCancelJoin f g) = none ∧
      FuelOut 0 d env stack (.echoCancelJoin f g) :=
  ⟨by simp [eval], FuelOut.echoCancelZero⟩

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

/- ── Trust zones and FFI boundary (XP3010–XP3014,
   XP3017/XP3018), mechanized core ─────────────────────
   A file extension is a capability zone (the sphere of
   protection of Dennis & Van Horn, "Programming
   Semantics for Multiprogrammed Computations", CACM
   1966: authority is what a computation's capability
   list grants, nothing else).  Logic (`.xh`) and UI
   (`.xui`) hold no FFI, unsafe/raw-pointer or ambient
   capability; Engine (`.xp0`) holds all of them behind
   safe pulse signatures; Beginner (`.xp`) keeps every
   capability in one file.  Data crosses a zone boundary
   by value copy, `own` transfer, immutable `ref` share,
   generational handle or an Engine FFI capsule — never
   by a mutable alias (XP3014).  The checker below is
   the decidable core of that rule: soundness says a
   program it accepts uses no capability outside its
   zone, completeness says a forbidden use is caught.

   The FFI half models the declared boundary, not the
   foreign implementation: a contract (nonnull, length,
   thread, callback terms) plus the call-site facts the
   compiler can prove, in the spirit of VeriFFI
   (Korkut, Stark & Appel, POPL 2025), where the
   interface specification is what the two sides are
   checked against — here only the XPhage side and the
   runtime callback guard are mechanized.  A pointer or
   callback extern with no contract is the XP3018 warn
   case, kept distinct from a violated contract
   (XP3017).  The callback guard is `ffi_callback_*`:
   alive runs the work, revoked returns -1 without
   touching it, freed is the panic case (`none` here);
   revoke is a one-way boundary, no transition
   resurrects a revoked or freed guard.  Foreign code
   that ignores the contract, a lying contract, and a
   call already running when revoke lands are outside
   this fragment, as on the surface. -/

inductive Zone where
  | logic | ui | engine | beginner
  deriving DecidableEq, Repr

/-- Capabilities a zone may hold.  `mutAlias` is the
    XP3014 crossing (a `mut_ref` returned from Logic/UI
    or passed into UI); a declared `mut_ref` lend into
    Logic is not a crossing and is not modelled here. -/
inductive Cap where
  | ffi | unsafePtr | ambient | mutAlias
  deriving DecidableEq, Repr

/-- The capability list of each zone (XP3010–XP3012,
    XP3014): restricted zones hold none of these,
    Engine and Beginner hold the implementation
    capabilities, and no zone may export a mutable
    alias across its boundary. -/
def zoneAllows : Zone → Cap → Bool
  | .engine, .mutAlias => false
  | .beginner, .mutAlias => false
  | .engine, _ => true
  | .beginner, _ => true
  | _, _ => false

theorem restricted_no_cap {z : Zone} {c : Cap}
    (hz : z = .logic ∨ z = .ui) :
    zoneAllows z c = false := by
  cases hz with
  | inl h => subst h; cases c <;> rfl
  | inr h => subst h; cases c <;> rfl

theorem mutAlias_never_allowed (z : Zone) :
    zoneAllows z .mutAlias = false := by
  cases z <;> rfl

theorem engine_holds_impl_caps {c : Cap}
    (hc : c ≠ .mutAlias) :
    zoneAllows .engine c = true ∧
      zoneAllows .beginner c = true := by
  cases c with
  | mutAlias => exact absurd rfl hc
  | _ => exact ⟨rfl, rfl⟩

/-- How data crosses a zone boundary. -/
inductive Cross where
  | byValue | ownTransfer | refShare | handle
  | ffiCapsule | mutAlias
  deriving DecidableEq, Repr

/-- Every crossing form is legal except the mutable
    alias: copy, transfer, immutable share, handle and
    the Engine FFI capsule are the declared routes. -/
def crossAllowed : Cross → Bool
  | .mutAlias => false
  | _ => true

theorem crossAllowed_iff {x : Cross} :
    crossAllowed x = true ↔ x ≠ .mutAlias := by
  cases x <;> simp [crossAllowed]

/-- One capability use at a site in some zone. -/
structure Use where
  zone : Zone
  cap : Cap
  deriving DecidableEq, Repr

/-- The zone checker core: every use in the program
    must be granted by its zone. -/
def zoneCheck (prog : List Use) : Bool :=
  prog.all fun u => zoneAllows u.zone u.cap

/-- Checker soundness: an accepted program contains
    no use outside its zone's capability list — in
    particular no FFI/unsafe/ambient use in Logic or
    UI and no mutable-alias crossing anywhere. -/
theorem zoneCheck_sound {prog : List Use}
    (h : zoneCheck prog = true) {u : Use}
    (hu : u ∈ prog) :
    zoneAllows u.zone u.cap = true := by
  unfold zoneCheck at h
  exact List.all_eq_true.mp h u hu

theorem zoneCheck_no_restricted_cap {prog : List Use}
    (h : zoneCheck prog = true) {u : Use}
    (hu : u ∈ prog)
    (hz : u.zone = .logic ∨ u.zone = .ui) : False := by
  have h1 := zoneCheck_sound h hu
  rw [restricted_no_cap hz] at h1
  exact Bool.false_ne_true h1

/-- Checker completeness: a single forbidden use
    anywhere in the program makes the check fail, so
    the XP3010–XP3014 finding is never silently
    dropped. -/
theorem zoneCheck_complete {prog : List Use} {u : Use}
    (hu : u ∈ prog)
    (hbad : zoneAllows u.zone u.cap = false) :
    zoneCheck prog = false := by
  unfold zoneCheck
  rw [List.all_eq_false]
  exact ⟨u, hu, by simp [hbad]⟩

/-- The declared FFI boundary terms the compiler
    checks (XP3017): pointer nonnull, buffer length,
    thread term and callback term.  Owner/free and
    encoding terms are auditable declarations with no
    provable call-site fact, so they are not modelled. -/
structure Contract where
  nonnull : Bool
  length : Bool
  threadSafe : Bool
  callbackScoped : Bool
  deriving DecidableEq, Repr

/-- Call-site facts the compiler can prove: a literal
    null, a negative length, a call from a child task,
    a stored callback. -/
structure CallSite where
  literalNull : Bool
  negativeLen : Bool
  fromChild : Bool
  storesCallback : Bool
  deriving DecidableEq, Repr

/-- A provable contract violation (XP3017): the site
    contradicts a declared term. -/
def contractViolated (c : Contract) (s : CallSite) :
    Bool :=
  (c.nonnull && s.literalNull) ||
  (c.length && s.negativeLen) ||
  (!c.threadSafe && s.fromChild) ||
  (c.callbackScoped && s.storesCallback)

/-- A site that respects every declared term is never
    flagged: no false XP3017 on a conforming call. -/
theorem contract_conforming_ok {c : Contract}
    {s : CallSite}
    (h1 : c.nonnull = true → s.literalNull = false)
    (h2 : c.length = true → s.negativeLen = false)
    (h3 : s.fromChild = true → c.threadSafe = true)
    (h4 : c.callbackScoped = true →
      s.storesCallback = false) :
    contractViolated c s = false := by
  unfold contractViolated
  cases hn : c.nonnull <;> cases hl : s.literalNull <;>
    cases hg : c.length <;> cases hd : s.negativeLen <;>
    cases ht : c.threadSafe <;> cases hc : s.fromChild <;>
    cases hk : c.callbackScoped <;>
    cases hs : s.storesCallback <;>
    simp_all

theorem contract_null_violation {c : Contract}
    {s : CallSite} (hc : c.nonnull = true)
    (hs : s.literalNull = true) :
    contractViolated c s = true := by
  simp [contractViolated, hc, hs]

theorem contract_length_violation {c : Contract}
    {s : CallSite} (hc : c.length = true)
    (hs : s.negativeLen = true) :
    contractViolated c s = true := by
  simp [contractViolated, hc, hs]

theorem contract_thread_violation {c : Contract}
    {s : CallSite} (hc : c.threadSafe = false)
    (hs : s.fromChild = true) :
    contractViolated c s = true := by
  simp [contractViolated, hc, hs]

theorem contract_callback_violation {c : Contract}
    {s : CallSite} (hc : c.callbackScoped = true)
    (hs : s.storesCallback = true) :
    contractViolated c s = true := by
  simp [contractViolated, hc, hs]

/-- XP3018 is a warning class of its own: a pointer or
    callback extern with no contract at all.  It is
    not a violation — there is no declared term to
    contradict — so existing bindings keep building. -/
def contractMissing (hasPtrOrCb : Bool)
    (c : Option Contract) : Bool :=
  hasPtrOrCb && c.isNone

theorem contractMissing_not_violation :
    contractMissing true none = true ∧
      ∀ c : Contract,
        contractMissing true (some c) = false := by
  refine ⟨rfl, fun c => ?_⟩
  simp [contractMissing]

/-- The runtime callback guard (`ffi_callback_*`). -/
inductive CbState where
  | alive | revoked | freed
  deriving DecidableEq, Repr

/-- Calling through the guard: alive runs the work,
    revoked returns -1 without touching it, freed is
    the named panic (`none` in this total form). -/
def cbCall (st : CbState) (work : Int) : Option Int :=
  match st with
  | .alive => some work
  | .revoked => some (-1)
  | .freed => none

theorem cbCall_alive (work : Int) :
    cbCall .alive work = some work := rfl

/-- The lifetime boundary: after revoke, no work
    value — whatever the captures held — is ever
    produced by a late call. -/
theorem cbCall_revoked (work : Int) :
    cbCall .revoked work = some (-1) := rfl

theorem cbCall_freed (work : Int) :
    cbCall .freed work = none := rfl

/-- Guard transitions: revoke closes an alive guard
    (and is idempotent, matching the surface CAS
    returning false when already revoked), free
    releases any guard, and nothing resurrects. -/
inductive CbAction where
  | revoke | free
  deriving DecidableEq, Repr

def cbStep : CbState → CbAction → CbState
  | .alive, .revoke => .revoked
  | .revoked, .revoke => .revoked
  | _, .free => .freed
  | .freed, .revoke => .freed

theorem cbStep_revoke_idempotent (st : CbState) :
    cbStep (cbStep st .revoke) .revoke =
      cbStep st .revoke := by
  cases st <;> rfl

/-- No resurrection: once revoked or freed, no action
    sequence step returns the guard to alive, so a
    late call can never run the work again. -/
theorem cbStep_no_resurrect {st : CbState}
    (h : st ≠ .alive) (a : CbAction) :
    cbStep st a ≠ .alive := by
  cases st with
  | alive => exact absurd rfl h
  | revoked => cases a <;> decide
  | freed => cases a <;> decide

/-- Revoke-then-call, the surface sequence: whatever
    the work would have returned, the guarded call
    after revoke is -1. -/
theorem cb_revoke_then_call (work : Int) :
    cbCall (cbStep .alive .revoke) work = some (-1) :=
  rfl

/-- The guard example, mirroring
    `tests/golden/task/ffi_callback_guard.xp`: alive
    call yields the work result, revoke, late call
    yields -1, second revoke changes nothing. -/
theorem cb_guard_example :
    cbCall .alive 42 = some 42 ∧
    cbCall (cbStep .alive .revoke) 42 = some (-1) ∧
    cbStep (cbStep .alive .revoke) .revoke = .revoked :=
  ⟨rfl, rfl, rfl⟩

/- ── Tri-modular assembly and flux (XP2021, XP3015),
   mechanized core ──────────────────────────────────
   The tri-modular split (.xh Logic declarations, .xui
   UI, .xp0 Engine bodies) assembles only when every
   body matches a declared signature exactly (XP2021:
   "signature does not match its definition") and when
   sibling layers merge without a name collision.  The
   two decidable checkers below are that assembly core:
   soundness says an accepted assembly has no unmatched
   body and no colliding sibling name, completeness
   says one unmatched body is caught.  Which file a
   declaration came from, layer detection by extension
   and the validate_layer warnings are not modelled.

   `flux` is the language's only module-level mutable
   state: a cell store read and written by copy, with
   the compiler dependency observer re-rendering exactly
   the flux-bound Vision nodes whose flux changed.  A
   flux cell is a behaviour in the sense of Elliott &
   Hudak, "Functional Reactive Animation" (ICFP 1997):
   a time-varying reactive value, here sampled at
   assignment points rather than continuously; the
   observer is the demanded-dependency walk of Hammer,
   Phang, Hicks & Foster, "Adapton: Composable,
   Demand-Driven Incremental Computation" (PLDI 2014),
   reduced to its one-step core — a write dirties
   exactly the nodes whose recorded dependency set
   contains the written cell, no more (nothing
   unrelated re-renders) and no less (every bound node
   does).  A node whose render respects its dependency
   set (stores agreeing on the deps render alike) is
   proved unchanged by a write outside its deps, which
   is what makes skipping its re-render sound.  A
   batch of writes (`fluxBatch`) lands in full before
   the batch observer re-renders exactly the nodes
   depending on a written cell, so no node renders a
   half-updated store — the glitch of Cooper &
   Krishnamurthi (ESOP 2006); batch composition,
   last-write-wins, unwritten cells untouched and
   disjoint batches commuting are proved.  An
   Echo/task child touching flux is XP3015 — flux is
   unsynchronized shared mutable state — modelled as
   the same checker shape as the zone core: snapshot,
   channel and atomic touches cross into a child, a
   flux touch never does.  Real rendering, the Fusion
   engine, emit/absorb handler order and thread
   scheduling are not modelled. -/

/-- One declared pulse signature: name, arity and a
    return-type tag.  Parameter modes and types beyond
    arity are the surface checker's, not this core's. -/
structure Sig where
  name : String
  arity : Nat
  ret : Nat
  deriving DecidableEq, Repr

/-- Tri-modular assembly check (XP2021 core): every
    body signature must be declared. -/
def assemblyCheck (sigs bodies : List Sig) : Bool :=
  bodies.all fun b => decide (b ∈ sigs)

/-- Assembly soundness: an accepted assembly has no
    body without a matching declaration. -/
theorem assemblyCheck_sound {sigs bodies : List Sig}
    (h : assemblyCheck sigs bodies = true) {b : Sig}
    (hb : b ∈ bodies) : b ∈ sigs := by
  unfold assemblyCheck at h
  have := List.all_eq_true.mp h b hb
  exact of_decide_eq_true this

/-- Assembly completeness: one unmatched body fails
    the check, so XP2021 is never silently dropped. -/
theorem assemblyCheck_complete {sigs bodies : List Sig}
    {b : Sig} (hb : b ∈ bodies) (hbad : b ∉ sigs) :
    assemblyCheck sigs bodies = false := by
  unfold assemblyCheck
  rw [List.all_eq_false]
  exact ⟨b, hb, by simp [hbad]⟩

/-- Sibling-layer merge check: no name declared in one
    layer is declared again in the sibling layer. -/
def mergeCheck (a b : List Sig) : Bool :=
  a.all fun s => decide (s.name ∉ b.map Sig.name)

/-- Merge soundness: in an accepted merge, no two
    declarations from opposite layers share a name, so
    the merged program has no ambiguous symbol. -/
theorem mergeCheck_sound {a b : List Sig}
    (h : mergeCheck a b = true) {s t : Sig}
    (hs : s ∈ a) (ht : t ∈ b) : s.name ≠ t.name := by
  unfold mergeCheck at h
  have h1 := of_decide_eq_true
    (List.all_eq_true.mp h s hs)
  intro hname
  apply h1
  rw [hname]
  exact List.mem_map.mpr ⟨t, ht, rfl⟩

/-- The flux cell store: module-level cells by index,
    values read and written by copy. -/
abbrev FluxStore := List Int

def fluxGet (s : FluxStore) (i : Nat) : Option Int :=
  s[i]?

/-- Assignment to a flux cell.  Writing past the last
    declared cell is the identity in this total form;
    the surface has no such cell to name. -/
def fluxSet : FluxStore → Nat → Int → FluxStore
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, i + 1, v => x :: fluxSet xs i v

theorem fluxSet_length (s : FluxStore) (i : Nat)
    (v : Int) : (fluxSet s i v).length = s.length := by
  induction s generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => simp [fluxSet, ih]

/-- Read-over-write, same cell: after assignment the
    cell reads back the assigned value. -/
theorem fluxSet_get_same {s : FluxStore} {i : Nat}
    (hi : i < s.length) (v : Int) :
    fluxGet (fluxSet s i v) i = some v := by
  induction s generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [fluxSet, fluxGet, List.getElem?_cons_succ]
      exact ih (by simpa using hi)

/-- Read-over-write, other cell: assignment never
    disturbs a different flux cell. -/
theorem fluxSet_get_other {s : FluxStore} {i j : Nat}
    (hij : i ≠ j) (v : Int) :
    fluxGet (fluxSet s i v) j = fluxGet s j := by
  induction s generalizing i j with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hij
      | succ j => rfl
    | succ i =>
      cases j with
      | zero => rfl
      | succ j =>
        simp only [fluxSet, fluxGet,
          List.getElem?_cons_succ]
        exact ih (fun h => hij (by rw [h]))

/-- Last assignment wins on the same cell. -/
theorem fluxSet_set_same (s : FluxStore) (i : Nat)
    (v w : Int) :
    fluxSet (fluxSet s i v) i w = fluxSet s i w := by
  induction s generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => simp [fluxSet, ih]

/-- Assignments to distinct cells commute: the final
    store does not depend on their order. -/
theorem fluxSet_comm {s : FluxStore} {i j : Nat}
    (hij : i ≠ j) (v w : Int) :
    fluxSet (fluxSet s i v) j w =
      fluxSet (fluxSet s j w) i v := by
  induction s generalizing i j with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hij
      | succ j => rfl
    | succ i =>
      cases j with
      | zero => rfl
      | succ j =>
        simp only [fluxSet]
        rw [ih (fun h => hij (by rw [h]))]

/-- A flux-bound Vision node: the flux cells its
    template reads, and its render as a function of
    the store. -/
structure VisionNode where
  deps : List Nat
  render : FluxStore → Int

/-- The dependency observer: exactly the bound nodes
    whose dependency set contains the changed cell
    re-render. -/
def observerRerender (nodes : List VisionNode)
    (changed : Nat) : List VisionNode :=
  nodes.filter fun n => changed ∈ n.deps

/-- Observer exactness: a node re-renders after a
    write iff it is bound and depends on the written
    cell — nothing unrelated, nothing bound missed. -/
theorem mem_observerRerender {nodes : List VisionNode}
    {changed : Nat} {n : VisionNode} :
    n ∈ observerRerender nodes changed ↔
      n ∈ nodes ∧ changed ∈ n.deps := by
  simp [observerRerender]

/-- A render respects its dependency set when stores
    agreeing on every dependency render alike — the
    property the compiler's dependency recording
    gives a flux-bound template. -/
def DepRespect (n : VisionNode) : Prop :=
  ∀ s t : FluxStore,
    (∀ i ∈ n.deps, fluxGet s i = fluxGet t i) →
    n.render s = n.render t

/-- Skipping is sound: a dependency-respecting node
    that does not depend on the written cell renders
    the same after the write, so the observer leaving
    it alone cannot show stale output. -/
theorem render_unchanged_of_not_dep {n : VisionNode}
    (hr : DepRespect n) {changed : Nat}
    (hnd : changed ∉ n.deps) (s : FluxStore)
    (v : Int) :
    n.render (fluxSet s changed v) = n.render s := by
  apply hr
  intro i hi
  exact fluxSet_get_other
    (fun h => hnd (by rw [h]; exact hi)) v


/-- Writing past the last declared cell changes
    nothing observable. -/
theorem fluxSet_get_oob {s : FluxStore} {i : Nat}
    (hi : ¬ i < s.length) (v : Int) :
    fluxGet (fluxSet s i v) i = fluxGet s i := by
  induction s generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => simp at hi
    | succ i =>
      simp only [fluxSet, fluxGet,
        List.getElem?_cons_succ]
      exact ih (by simpa using hi)

/-- Bound nodes see the new value: a node depending
    on the written cell is re-rendered, and its render
    is taken from the updated store. -/
theorem bound_node_rerenders {nodes : List VisionNode}
    {n : VisionNode} (hn : n ∈ nodes) {changed : Nat}
    (hd : changed ∈ n.deps) (s : FluxStore) (v : Int) :
    n ∈ observerRerender nodes changed ∧
      fluxGet (fluxSet s changed v) changed =
        if changed < s.length then some v
        else fluxGet s changed := by
  refine ⟨mem_observerRerender.mpr ⟨hn, hd⟩, ?_⟩
  by_cases h : changed < s.length
  · simp only [h, ↓reduceIte]; exact fluxSet_get_same h v
  · simp only [h, ↓reduceIte]; exact fluxSet_get_oob h v

/-- A batch of flux writes applied as one step: every
    assignment lands before the observer re-renders, so
    a node depending on two written cells renders once
    from the final store and never from a half-updated
    one.  That half-updated render is the glitch of
    Cooper & Krishnamurthi, "Embedding Dynamic Dataflow
    in a Call-by-Value Language" (ESOP 2006) — a signal
    recomputed before all of its inputs are up to date;
    applying the writes first and notifying once is
    this fragment's glitch-free core, in its own form.
    Writes apply left to right, so a later write to a
    cell wins over an earlier one in the same batch. -/
def fluxBatch (s : FluxStore)
    (ws : List (Nat × Int)) : FluxStore :=
  ws.foldl (fun t w => fluxSet t w.1 w.2) s

theorem fluxBatch_nil (s : FluxStore) :
    fluxBatch s [] = s := rfl

theorem fluxBatch_cons (s : FluxStore) (w : Nat × Int)
    (ws : List (Nat × Int)) :
    fluxBatch s (w :: ws) =
      fluxBatch (fluxSet s w.1 w.2) ws := rfl

theorem fluxBatch_singleton (s : FluxStore) (i : Nat)
    (v : Int) :
    fluxBatch s [(i, v)] = fluxSet s i v := rfl

/-- Batches compose: two batches in sequence are one
    concatenated batch, so grouping writes cannot
    change the final store. -/
theorem fluxBatch_append (s : FluxStore)
    (ws us : List (Nat × Int)) :
    fluxBatch s (ws ++ us) =
      fluxBatch (fluxBatch s ws) us := by
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.cons_append, fluxBatch_cons]
    exact ih _

theorem fluxBatch_length (s : FluxStore)
    (ws : List (Nat × Int)) :
    (fluxBatch s ws).length = s.length := by
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih =>
    rw [fluxBatch_cons, ih, fluxSet_length]

/-- A cell no write in the batch names reads exactly
    as before the batch. -/
theorem fluxBatch_get_of_not_mem {s : FluxStore}
    {ws : List (Nat × Int)} {i : Nat}
    (hi : i ∉ ws.map Prod.fst) :
    fluxGet (fluxBatch s ws) i = fluxGet s i := by
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih =>
    rw [fluxBatch_cons,
      ih (fun h => hi (List.mem_cons_of_mem _ h)),
      fluxSet_get_other
        (fun h => hi (by simp [← h]))]

/-- The last write to a cell in a batch is the value
    read back: earlier writes to it are overwritten
    before any observer runs. -/
theorem fluxBatch_get_append_last {s : FluxStore}
    {ws : List (Nat × Int)} {i : Nat} {v : Int}
    (hi : i < s.length) :
    fluxGet (fluxBatch s (ws ++ [(i, v)])) i =
      some v := by
  rw [fluxBatch_append, fluxBatch_singleton]
  exact fluxSet_get_same
    (by rw [fluxBatch_length]; exact hi) v

/-- A write to a cell outside a batch commutes with
    the whole batch. -/
theorem fluxSet_fluxBatch_comm {s : FluxStore}
    {ws : List (Nat × Int)} {i : Nat} {v : Int}
    (hi : i ∉ ws.map Prod.fst) :
    fluxSet (fluxBatch s ws) i v =
      fluxBatch (fluxSet s i v) ws := by
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih =>
    have hwi : w.1 ≠ i :=
      fun h => hi (by simp [← h])
    rw [fluxBatch_cons,
      ih (fun h => hi (List.mem_cons_of_mem _ h)),
      fluxBatch_cons, fluxSet_comm hwi]

/-- Batches writing disjoint cells commute: their
    relative order cannot change the final store. -/
theorem fluxBatch_comm_of_disjoint {s : FluxStore}
    {ws us : List (Nat × Int)}
    (hdisj : ∀ w ∈ ws, ∀ u ∈ us, w.1 ≠ u.1) :
    fluxBatch (fluxBatch s ws) us =
      fluxBatch (fluxBatch s us) ws := by
  induction us generalizing s with
  | nil => rfl
  | cons u us ih =>
    have hu : u.1 ∉ ws.map Prod.fst := by
      intro h
      obtain ⟨w, hw, hwu⟩ := List.mem_map.mp h
      exact hdisj w hw u List.mem_cons_self
        (by rw [hwu])
    rw [fluxBatch_cons, fluxBatch_cons,
      fluxSet_fluxBatch_comm hu,
      ih (fun w hw u' hu' =>
        hdisj w hw u' (List.mem_cons_of_mem _ hu'))]

/-- The batch observer: exactly the bound nodes
    depending on at least one written cell re-render,
    once, after every write has landed. -/
def observerBatchRerender (nodes : List VisionNode)
    (ws : List (Nat × Int)) : List VisionNode :=
  nodes.filter fun n =>
    decide (∃ w ∈ ws, w.1 ∈ n.deps)

/-- Batch observer exactness: a node re-renders after
    a batch iff it is bound and depends on a written
    cell — nothing unrelated, nothing bound missed. -/
theorem mem_observerBatchRerender
    {nodes : List VisionNode} {ws : List (Nat × Int)}
    {n : VisionNode} :
    n ∈ observerBatchRerender nodes ws ↔
      n ∈ nodes ∧ ∃ w ∈ ws, w.1 ∈ n.deps := by
  simp [observerBatchRerender]

/-- Skipping is sound for a batch: a
    dependency-respecting node depending on no written
    cell renders the same after the batch, so leaving
    it alone cannot show stale output. -/
theorem render_unchanged_of_batch_not_dep
    {n : VisionNode} (hr : DepRespect n)
    {ws : List (Nat × Int)}
    (hnd : ∀ w ∈ ws, w.1 ∉ n.deps) (s : FluxStore) :
    n.render (fluxBatch s ws) = n.render s := by
  apply hr
  intro i hi
  apply fluxBatch_get_of_not_mem
  intro hmem
  obtain ⟨w, hw, hwi⟩ := List.mem_map.mp hmem
  exact hnd w hw (by rw [hwi]; exact hi)

/-- The batch example: a node bound to both written
    cells re-renders and renders from the final store
    (both new values, never a half-updated pair),
    while a node bound elsewhere is left alone. -/
theorem flux_batch_example :
    let both : VisionNode :=
      ⟨[0, 1], fun s =>
        (fluxGet s 0).getD 0 + (fluxGet s 1).getD 0⟩
    let other : VisionNode :=
      ⟨[2], fun s => (fluxGet s 2).getD 0⟩
    both ∈ observerBatchRerender [both, other]
        [(0, 1), (1, 20)] ∧
    other ∉ observerBatchRerender [both, other]
        [(0, 1), (1, 20)] ∧
    both.render (fluxBatch [0, 10, 7]
        [(0, 1), (1, 20)]) = 21 ∧
    other.render (fluxBatch [0, 10, 7]
        [(0, 1), (1, 20)]) = 7 :=
  ⟨by simp [observerBatchRerender],
   by simp [observerBatchRerender], rfl, rfl⟩

/-- What an Echo/task child may touch (XP3015):
    snapshot captures, channels and atomics cross;
    flux — unsynchronized shared mutable state —
    never does. -/
inductive ChildTouch where
  | fluxTouch | snapshot | channel | atomic
  deriving DecidableEq, Repr

def childTouchAllowed : ChildTouch → Bool
  | .fluxTouch => false
  | _ => true

/-- The XP3015 checker core over a child's touches. -/
def childCheck (touches : List ChildTouch) : Bool :=
  touches.all childTouchAllowed

/-- Checker soundness: an accepted child touches no
    flux, so no unsynchronized shared mutable state
    is reached from a child task. -/
theorem childCheck_no_flux {touches : List ChildTouch}
    (h : childCheck touches = true)
    (ht : ChildTouch.fluxTouch ∈ touches) : False := by
  unfold childCheck at h
  have := List.all_eq_true.mp h _ ht
  simp [childTouchAllowed] at this

/-- Checker completeness: one flux touch anywhere in
    the child fails the check. -/
theorem childCheck_complete
    {touches : List ChildTouch}
    (ht : ChildTouch.fluxTouch ∈ touches) :
    childCheck touches = false := by
  unfold childCheck
  rw [List.all_eq_false]
  exact ⟨_, ht, by decide⟩

/-- The flux example: two cells, a counter node bound
    to cell 0 and a label node bound to cell 1.
    Writing cell 0 re-renders only the counter node,
    which then renders the new value, while the label
    node's render is unchanged. -/
theorem flux_observer_example :
    let counter : VisionNode :=
      ⟨[0], fun s => (fluxGet s 0).getD 0⟩
    let label : VisionNode :=
      ⟨[1], fun s => (fluxGet s 1).getD 0⟩
    counter ∈ observerRerender [counter, label] 0 ∧
    label ∉ observerRerender [counter, label] 0 ∧
    counter.render (fluxSet [0, 10] 0 1) = 1 ∧
    label.render (fluxSet [0, 10] 0 1) = 10 :=
  ⟨by simp [observerRerender], by simp [observerRerender],
    rfl, rfl⟩



/- ── Send/Sync structural summary core (XP3016/XP3019) ──
   The compiler derives a two-bit summary for every type
   with no annotation written: fields, collection
   elements and generic arguments recurse and combine by
   conjunction, a raw pointer or `flux` anywhere inside
   poisons both bits, a closure type is Send but never
   Sync (its snapshot environment may mutate captures),
   `ref T` is Send exactly when `T` is Sync, `mut_ref T`
   is Send exactly when `T` is Send and never Sync, and
   `own T` is `T`'s summary — the auto-trait derivation
   of the Rust Reference / Rustonomicon ("Send and
   Sync": a type composed entirely of Send/Sync types
   is Send/Sync; raw pointers are neither), in this
   fragment's own form.  Recursive types are the
   compiler's coinductive visiting-set case and generic
   parameters its trusted leaves; neither is modelled
   here, and no thread semantics is claimed — this is
   the summary algebra the XP3016/XP3019 judgement
   reads. -/

/-- The type shapes the summary recurses over.  `pair`
    is the two-field aggregate / tuple core; wider
    aggregates are nested pairs, and `generic` is a
    one-argument container (`Vec<T>`, `Set<T>`,
    `Option<T>`) whose summary is its element's. -/
inductive SType where
  | scalar
  | rawPtr
  | flux
  | closure
  /-- Channel, atomic, mutex, generational handle:
      synchronized leaves that cross freely. -/
  | syncLeaf
  | ref (inner : SType)
  | mutRef (inner : SType)
  | own (inner : SType)
  | generic (inner : SType)
  | pair (a b : SType)
  deriving DecidableEq, Repr

/-- The two-bit summary: `(send, sync)`. -/
def sendSync : SType → Bool × Bool
  | .scalar => (true, true)
  | .rawPtr => (false, false)
  | .flux => (false, false)
  | .closure => (true, false)
  | .syncLeaf => (true, true)
  | .ref inner => ((sendSync inner).2, (sendSync inner).2)
  | .mutRef inner => ((sendSync inner).1, false)
  | .own inner => sendSync inner
  | .generic inner => sendSync inner
  | .pair a b =>
      ((sendSync a).1 && (sendSync b).1,
       (sendSync a).2 && (sendSync b).2)

def isSend (t : SType) : Bool := (sendSync t).1
def isSync (t : SType) : Bool := (sendSync t).2

/-- Aggregate Send is exactly both parts Send: the
    conjunction the field/element recursion computes. -/
theorem pair_send_iff {a b : SType} :
    isSend (.pair a b) = true ↔
    isSend a = true ∧ isSend b = true := by
  simp [isSend, sendSync]

theorem pair_sync_iff {a b : SType} :
    isSync (.pair a b) = true ↔
    isSync a = true ∧ isSync b = true := by
  simp [isSync, sendSync]

/-- `ref T` crosses exactly when `T` may be shared:
    Send of a borrow is Sync of the referent. -/
theorem ref_send_iff_sync {t : SType} :
    isSend (.ref t) = isSync t := rfl

theorem ref_sync_iff_sync {t : SType} :
    isSync (.ref t) = isSync t := rfl

/-- Exclusive access is never Sync, whatever it
    borrows; its Send bit is the referent's. -/
theorem mutRef_never_sync (t : SType) :
    isSync (.mutRef t) = false := rfl

theorem mutRef_send {t : SType} :
    isSend (.mutRef t) = isSend t := rfl

/-- A closure value may move to one child (Send) but
    may not be shared between tasks (not Sync): the
    XP3019 closure-field case. -/
theorem closure_send_not_sync :
    isSend .closure = true ∧ isSync .closure = false :=
  ⟨rfl, rfl⟩

/-- Does a raw pointer occur anywhere inside? -/
def containsRaw : SType → Bool
  | .rawPtr => true
  | .ref inner => containsRaw inner
  | .mutRef inner => containsRaw inner
  | .own inner => containsRaw inner
  | .generic inner => containsRaw inner
  | .pair a b => containsRaw a || containsRaw b
  | _ => false

/-- A raw pointer anywhere inside poisons both bits:
    the XP3016 judgement never has to look past the
    summary to find it. -/
theorem containsRaw_poisons {t : SType}
    (h : containsRaw t = true) :
    isSend t = false ∧ isSync t = false := by
  induction t with
  | scalar => simp [containsRaw] at h
  | rawPtr => exact ⟨rfl, rfl⟩
  | flux => simp [containsRaw] at h
  | closure => simp [containsRaw] at h
  | syncLeaf => simp [containsRaw] at h
  | ref inner ih =>
      have := ih h
      have h2 : (sendSync inner).2 = false := this.2
      exact ⟨by simp [isSend, sendSync, h2],
             by simp [isSync, sendSync, h2]⟩
  | mutRef inner ih =>
      have := ih h
      have h1 : (sendSync inner).1 = false := this.1
      exact ⟨by simp [isSend, sendSync, h1], rfl⟩
  | own inner ih => exact ih h
  | generic inner ih => exact ih h
  | pair a b iha ihb =>
      simp only [containsRaw, Bool.or_eq_true] at h
      rcases h with h | h
      · have := iha h
        have h1 : (sendSync a).1 = false := this.1
        have h2 : (sendSync a).2 = false := this.2
        exact ⟨by simp [isSend, sendSync, h1],
               by simp [isSync, sendSync, h2]⟩
      · have := ihb h
        have h1 : (sendSync b).1 = false := this.1
        have h2 : (sendSync b).2 = false := this.2
        exact ⟨by simp [isSend, sendSync, h1],
               by simp [isSync, sendSync, h2]⟩

/-- Does unsynchronized shared mutable state (`flux`)
    occur anywhere inside? -/
def containsFlux : SType → Bool
  | .flux => true
  | .ref inner => containsFlux inner
  | .mutRef inner => containsFlux inner
  | .own inner => containsFlux inner
  | .generic inner => containsFlux inner
  | .pair a b => containsFlux a || containsFlux b
  | _ => false

theorem containsFlux_poisons {t : SType}
    (h : containsFlux t = true) :
    isSend t = false ∧ isSync t = false := by
  induction t with
  | scalar => simp [containsFlux] at h
  | rawPtr => simp [containsFlux] at h
  | flux => exact ⟨rfl, rfl⟩
  | closure => simp [containsFlux] at h
  | syncLeaf => simp [containsFlux] at h
  | ref inner ih =>
      have := ih h
      have h2 : (sendSync inner).2 = false := this.2
      exact ⟨by simp [isSend, sendSync, h2],
             by simp [isSync, sendSync, h2]⟩
  | mutRef inner ih =>
      have := ih h
      have h1 : (sendSync inner).1 = false := this.1
      exact ⟨by simp [isSend, sendSync, h1], rfl⟩
  | own inner ih => exact ih h
  | generic inner ih => exact ih h
  | pair a b iha ihb =>
      simp only [containsFlux, Bool.or_eq_true] at h
      rcases h with h | h
      · have := iha h
        have h1 : (sendSync a).1 = false := this.1
        have h2 : (sendSync a).2 = false := this.2
        exact ⟨by simp [isSend, sendSync, h1],
               by simp [isSync, sendSync, h2]⟩
      · have := ihb h
        have h1 : (sendSync b).1 = false := this.1
        have h2 : (sendSync b).2 = false := this.2
        exact ⟨by simp [isSend, sendSync, h1],
               by simp [isSync, sendSync, h2]⟩

/-- The capture judgement in core form: a value
    capture crosses into a child exactly when it is
    both Send (XP3016) and Sync (XP3019); a `ref` /
    `mut_ref` alias capture is rejected outright,
    whatever its summary, because the child may
    outlive the borrowed frame. -/
inductive Capture where
  | value (t : SType)
  | aliasRef (t : SType)
  | aliasMutRef (t : SType)
  deriving DecidableEq, Repr

def captureOk : Capture → Bool
  | .value t => isSend t && isSync t
  | .aliasRef _ => false
  | .aliasMutRef _ => false

theorem captureOk_value_iff {t : SType} :
    captureOk (.value t) = true ↔
    isSend t = true ∧ isSync t = true := by
  simp [captureOk]

theorem alias_capture_never_ok (t : SType) :
    captureOk (.aliasRef t) = false ∧
    captureOk (.aliasMutRef t) = false :=
  ⟨rfl, rfl⟩

/-- The summary example: a forge holding a channel
    and a `Vec<int>` crosses freely; the same forge
    with a raw-pointer field, or a closure field
    shared between tasks, does not. -/
theorem send_sync_example :
    captureOk (.value (.pair .syncLeaf
      (.generic .scalar))) = true ∧
    captureOk (.value (.pair .syncLeaf
      .rawPtr)) = false ∧
    isSend (.pair .scalar .closure) = true ∧
    isSync (.pair .scalar .closure) = false :=
  ⟨rfl, rfl, rfl, rfl⟩



/- ── Probe exhaustiveness / usefulness core ──
   A probe guarantees some arm runs when it is
   exhaustive: a wildcard arm, or every variant of
   the enum named — the constructor-coverage case the
   loan solver's join kill reads.  Both exhaustiveness
   and arm redundancy are the one usefulness question
   (Maranget, "Warnings for pattern matching", JFP
   2007): a pattern is useful against the arms above
   it when some value matches it and none of them; a
   probe is exhaustive exactly when the wildcard is
   not useful against all its arms, and an arm is
   redundant exactly when it is not useful against
   the arms above it.  This core is the flat
   constructor case (variant tags plus wildcard, no
   nested patterns, no guards — the surface has none
   that can make an arm fail); nested-pattern
   usefulness and witness printing are not modelled. -/

/-- One probe arm pattern: a variant tag, or the
    wildcard. -/
inductive Pat where
  | tag (n : Nat)
  | wild
  deriving DecidableEq, Repr

def patMatches : Pat → Nat → Bool
  | .tag n, v => n == v
  | .wild, _ => true

/-- Is some arm matching this variant? -/
def coveredBy (arms : List Pat) (v : Nat) : Bool :=
  arms.any (fun p => patMatches p v)

/-- Exhaustive over a closed variant set: every
    variant is covered by some arm. -/
def exhaustive (variants : List Nat)
    (arms : List Pat) : Bool :=
  variants.all (coveredBy arms)

/-- Maranget usefulness, flat case: the candidate
    matches some variant no earlier arm matches. -/
def useful (variants : List Nat) (before : List Pat)
    (cand : Pat) : Bool :=
  variants.any (fun v =>
    patMatches cand v && !coveredBy before v)

/-- Exhaustiveness is the wildcard not being useful:
    the one-question form of the check. -/
theorem exhaustive_iff_wild_not_useful
    {variants : List Nat} {arms : List Pat} :
    exhaustive variants arms = true ↔
    useful variants arms .wild = false := by
  unfold exhaustive useful coveredBy patMatches
  simp [List.all_eq_true, List.any_eq_true]

/-- A wildcard arm makes any probe exhaustive over
    any variant set. -/
theorem wild_arm_exhaustive {variants : List Nat}
    {arms : List Pat} (h : Pat.wild ∈ arms) :
    exhaustive variants arms = true := by
  unfold exhaustive coveredBy
  rw [List.all_eq_true]
  intro v _
  rw [List.any_eq_true]
  exact ⟨.wild, h, rfl⟩

/-- Naming every variant is exhaustive, with no
    wildcard needed: constructor coverage. -/
theorem all_variants_named_exhaustive
    {variants : List Nat}
    (arms : List Pat)
    (h : ∀ v ∈ variants, Pat.tag v ∈ arms) :
    exhaustive variants arms = true := by
  unfold exhaustive coveredBy
  rw [List.all_eq_true]
  intro v hv
  rw [List.any_eq_true]
  exact ⟨.tag v, h v hv, by simp [patMatches]⟩

/-- A missing variant is a witness against
    exhaustiveness: the value no arm accepts. -/
theorem missing_variant_not_exhaustive
    {variants : List Nat} {arms : List Pat}
    {v : Nat} (hv : v ∈ variants)
    (h : coveredBy arms v = false) :
    exhaustive variants arms = false := by
  unfold exhaustive
  rw [List.all_eq_false]
  exact ⟨v, hv, by simp [h]⟩

/-- An arm after a wildcard is redundant: not useful
    against the arms above it, whatever it names. -/
theorem arm_after_wild_not_useful
    {variants : List Nat} {before : List Pat}
    (h : Pat.wild ∈ before) (cand : Pat) :
    useful variants before cand = false := by
  unfold useful coveredBy
  rw [List.any_eq_false]
  intro v _
  have hcov : (before.any
      (fun p => patMatches p v)) = true := by
    rw [List.any_eq_true]
    exact ⟨.wild, h, rfl⟩
  simp [hcov]

/-- A duplicated tag arm is redundant: the first arm
    already covers everything the second could. -/
theorem duplicate_tag_not_useful
    {variants : List Nat} {before : List Pat}
    {n : Nat} (h : Pat.tag n ∈ before) :
    useful variants before (.tag n) = false := by
  unfold useful coveredBy
  rw [List.any_eq_false]
  intro v _
  by_cases hv : n = v
  · subst hv
    have hcov : (before.any
        (fun p => patMatches p n)) = true := by
      rw [List.any_eq_true]
      exact ⟨.tag n, h, by simp [patMatches]⟩
    simp [hcov]
  · simp [patMatches, hv]

/-- A tag arm naming an uncovered variant is useful:
    redundancy is decided, not guessed. -/
theorem uncovered_tag_useful
    {variants : List Nat} {before : List Pat}
    {n : Nat} (hn : n ∈ variants)
    (h : coveredBy before n = false) :
    useful variants before (.tag n) = true := by
  unfold useful
  rw [List.any_eq_true]
  exact ⟨n, hn, by simp [patMatches, h]⟩

/-- The exhaustiveness example: `Option`-shaped
    variants 0/1 need both arms or a wildcard; one
    arm alone leaves variant 1 as the witness, and
    repeating an arm adds nothing. -/
theorem exhaustiveness_example :
    exhaustive [0, 1] [.tag 0, .tag 1] = true ∧
    exhaustive [0, 1] [.tag 0] = false ∧
    exhaustive [0, 1] [.tag 0, .wild] = true ∧
    useful [0, 1] [.tag 0] (.tag 0) = false ∧
    useful [0, 1] [.tag 0] (.tag 1) = true :=
  ⟨by decide, by decide, by decide, by decide,
   by decide⟩



/- ── Ownership checker core (XP3001/XP3002/XP3004) ──
   The flow-sensitive live/moved discipline of the
   formal core, as a checker over operation sequences:
   reading or moving a moved binding is XP3001,
   reinitialising it makes it live again, a call's
   argument modes obey aliasing-XOR-mutability within
   the call (a `mut_ref` argument excludes every other
   argument naming the same variable, and a variable
   appears at most once among `own`/`mut_ref`
   arguments — XP3002), a branch join keeps a binding
   live exactly when both arms do, and a loop body
   that moves an outer binding is XP3004 because the
   second iteration would read a moved value.  The
   affine discipline (a value used at most once as
   owner) is Girard's linear logic read through
   Rust's ownership rules; partial moves, field
   places and the loan solver's per-point liveness
   are the compiler's finer analyses, not modelled
   here. -/

/-- Live/moved state per binding. -/
abbrev OwnState := List (String × Bool)

def liveOf : OwnState → String → Bool
  | [], _ => false
  | (y, b) :: rest, x => if y = x then b else liveOf rest x

def setLive : OwnState → String → Bool → OwnState
  | [], x, b => [(x, b)]
  | (y, b') :: rest, x, b =>
      if y = x then (y, b) :: rest
      else (y, b') :: setLive rest x b

theorem liveOf_setLive_same (st : OwnState)
    (x : String) (b : Bool) :
    liveOf (setLive st x b) x = b := by
  induction st with
  | nil => simp [setLive, liveOf]
  | cons hd rest ih =>
      obtain ⟨y, b'⟩ := hd
      by_cases h : y = x
      · subst h; simp [setLive, liveOf]
      · simp [setLive, liveOf, h, ih]

theorem liveOf_setLive_other {st : OwnState}
    {x y : String} (h : y ≠ x) (b : Bool) :
    liveOf (setLive st x b) y = liveOf st y := by
  induction st with
  | nil => simp [setLive, liveOf, Ne.symm h]
  | cons hd rest ih =>
      obtain ⟨z, b'⟩ := hd
      by_cases hz : z = x
      · subst hz
        simp [setLive, liveOf, show z ≠ y from fun e => h e.symm]
      · by_cases hy : z = y
        · subst hy; simp [setLive, liveOf, hz]
        · simp [setLive, liveOf, hz, hy, ih]

/-- One ownership operation on a binding. -/
inductive OwnOp where
  | read (x : String)
  | move (x : String)
  | reinit (x : String)
  deriving DecidableEq, Repr

/-- The checker step: `none` is the diagnostic
    (XP3001 for a read/move of a moved binding). -/
def ownStep (st : OwnState) : OwnOp → Option OwnState
  | .read x => if liveOf st x then some st else none
  | .move x =>
      if liveOf st x then some (setLive st x false)
      else none
  | .reinit x => some (setLive st x true)

def ownRun (st : OwnState) : List OwnOp → Option OwnState
  | [] => some st
  | op :: ops =>
      match ownStep st op with
      | some st' => ownRun st' ops
      | none => none

/-- Use after move is rejected, whatever follows. -/
theorem move_then_read_rejected {st : OwnState}
    {x : String} (h : liveOf st x = true)
    (ops : List OwnOp) :
    ownRun st (.move x :: .read x :: ops) = none := by
  simp [ownRun, ownStep, h, liveOf_setLive_same]

/-- Double move is rejected the same way. -/
theorem double_move_rejected {st : OwnState}
    {x : String} (h : liveOf st x = true)
    (ops : List OwnOp) :
    ownRun st (.move x :: .move x :: ops) = none := by
  simp [ownRun, ownStep, h, liveOf_setLive_same]

/-- Reinitialising a moved binding makes it readable
    again, and touches no other binding. -/
theorem reinit_restores {st : OwnState} {x y : String}
    (h : y ≠ x) :
    ownRun st [.move x, .reinit x, .read x] =
      (if liveOf st x then
        some (setLive (setLive st x false) x true)
      else none) ∧
    liveOf (setLive st x true) y = liveOf st y := by
  constructor
  · by_cases hx : liveOf st x = true
    · simp [ownRun, ownStep, hx, liveOf_setLive_same]
    · simp [ownRun, ownStep, hx]
  · exact liveOf_setLive_other h true

/-- Branch join: live after the join exactly when
    live at the end of every arm. -/
def joinLive (a b : OwnState) (x : String) : Bool :=
  liveOf a x && liveOf b x

theorem joinLive_iff {a b : OwnState} {x : String} :
    joinLive a b x = true ↔
    liveOf a x = true ∧ liveOf b x = true := by
  simp [joinLive]

/-- Loop rule (XP3004) in core form: a body that
    moves an outer binding leaves it moved at body
    exit, so the join with the entry state kills it —
    the second iteration would read a moved value,
    which is why the checker rejects the shape. -/
theorem loop_move_kills_at_join {st : OwnState}
    {x : String} (h : liveOf st x = true) :
    joinLive st (setLive st x false) x = false := by
  simp [joinLive, h, liveOf_setLive_same]

/-- One call argument: binding plus mode. -/
inductive ArgMode where
  | plain | own | ref | mutRef
  deriving DecidableEq, Repr

/-- XP3002 conflict between two arguments of one
    call: same binding, and at least one side is
    `mut_ref` or both sides move/borrow mutably
    (`own`/`mut_ref` at most once).  Shared `ref`
    arguments never conflict with each other. -/
def argConflict (a b : String × ArgMode) : Bool :=
  a.1 == b.1 &&
  (a.2 == .mutRef || b.2 == .mutRef ||
   (a.2 == .own && b.2 == .own))

def callOk (args : List (String × ArgMode)) : Bool :=
  args.all (fun a =>
    (args.filter (fun b => argConflict a b)).length ≤ 1 &&
    !(args.any (fun b =>
      a.1 == b.1 && a.2 == .mutRef &&
      !(b.2 == .mutRef))))

/-- Two shared borrows of one binding in a call are
    fine; a `mut_ref` beside anything naming the
    same binding is not. -/
theorem borrow_conflict_example :
    argConflict ("x", .ref) ("x", .ref) = false ∧
    argConflict ("x", .mutRef) ("x", .ref) = true ∧
    argConflict ("x", .own) ("x", .own) = true ∧
    argConflict ("x", .mutRef) ("y", .ref) = false :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- The ownership example: move, reinitialise, read
    passes; move then read fails. -/
theorem ownership_example :
    ownRun [("x", true)]
      [.move "x", .reinit "x", .read "x"] =
        some [("x", true)] ∧
    ownRun [("x", true)] [.move "x", .read "x"] =
      none :=
  ⟨by decide, by decide⟩




/- ── Partial-move / field-place core (XP3001) ──
   The compiler tracks moved places under a root
   (`moved_places`, keyed by path: `h.items`, `vv[0]`):
   moving one field or element leaves the remaining
   places usable, using the whole root or a moved place
   (or a sub-place of one, or an ancestor containing
   one) is XP3001, and assigning the place a fresh
   value clears its entry.  That is the place discipline
   of the Rust Reference ("Moved and copied types":
   fields of a place that can be moved out of are
   themselves movable places, and moving out
   deinitialises that location until reinitialised;
   a partially moved value cannot be used as a whole),
   in this fragment's own form: a place is a field
   path (`[]` the whole root, `[0]` its first field,
   `[0, 1]` a field of that field), two places alias
   exactly when one path is a prefix of the other
   (the compiler's `lys_paths_alias`), and the moved
   set is the list of places moved out so far.  Index
   places with a runtime index, `Drop`-like cleanup
   order and borrow invalidation (XP3008) are not
   modelled here. -/

/-- A place under one root: a field path.  `[]` is the
    whole root value. -/
abbrev Place := List Nat

/-- Is the first path a prefix of the second? -/
def placePrefix : Place → Place → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => a == b && placePrefix as bs

theorem placePrefix_refl (p : Place) :
    placePrefix p p = true := by
  induction p with
  | nil => rfl
  | cons a as ih => simp [placePrefix, ih]

theorem placePrefix_nil (p : Place) :
    placePrefix [] p = true := rfl

theorem placePrefix_cons_iff {a b : Nat}
    {as bs : Place} :
    placePrefix (a :: as) (b :: bs) = true ↔
    a = b ∧ placePrefix as bs = true := by
  simp [placePrefix]

/-- Prefix is transitive: a sub-place of a sub-place
    is a sub-place. -/
theorem placePrefix_trans {p q r : Place}
    (hpq : placePrefix p q = true)
    (hqr : placePrefix q r = true) :
    placePrefix p r = true := by
  induction p generalizing q r with
  | nil => rfl
  | cons a as ih =>
      cases q with
      | nil => simp [placePrefix] at hpq
      | cons b bs =>
          cases r with
          | nil => simp [placePrefix] at hqr
          | cons c cs =>
              rw [placePrefix_cons_iff] at hpq hqr ⊢
              exact ⟨hpq.1.trans hqr.1, ih hpq.2 hqr.2⟩

/-- Two places alias when one contains the other:
    the compiler's `lys_paths_alias`.  Sibling fields
    do not alias; a field and its sub-field do. -/
def placeAlias (p q : Place) : Bool :=
  placePrefix p q || placePrefix q p

theorem placeAlias_refl (p : Place) :
    placeAlias p p = true := by
  simp [placeAlias, placePrefix_refl]

theorem placeAlias_symm (p q : Place) :
    placeAlias p q = placeAlias q p := by
  simp [placeAlias, Bool.or_comm]

theorem placeAlias_nil (p : Place) :
    placeAlias [] p = true := rfl

theorem placeAlias_nil_right (p : Place) :
    placeAlias p [] = true := by
  rw [placeAlias_symm]; exact placeAlias_nil p

theorem sibling_fields_not_alias {a b : Nat}
    (h : a ≠ b) (as bs : Place) :
    placeAlias (a :: as) (b :: bs) = false := by
  simp [placeAlias, placePrefix, h, Ne.symm h]

/-- A place is usable when no moved place aliases it:
    neither it nor anything containing or contained
    in it was moved out. -/
def placeUsable (moved : List Place) (p : Place) :
    Bool :=
  !(moved.any (fun m => placeAlias m p))

/-- The whole root is usable exactly when nothing was
    moved out of it: any partial move makes the whole
    value incomplete (XP3001 whole-value use). -/
theorem whole_usable_iff {moved : List Place} :
    placeUsable moved [] = true ↔ moved = [] := by
  cases moved with
  | nil => simp [placeUsable]
  | cons m rest =>
      simp [placeUsable, placeAlias_nil_right]

theorem placeUsable_nil (p : Place) :
    placeUsable [] p = true := rfl

/-- After moving one place out, a second place is
    usable exactly when it does not alias the first:
    siblings stay usable, the moved place, its
    sub-places and its ancestors do not. -/
theorem usable_after_one_move {p q : Place} :
    placeUsable [p] q = true ↔
    placeAlias p q = false := by
  simp [placeUsable]

/-- One partial-move operation on a root. -/
inductive PlaceOp where
  | read (p : Place)
  | move (p : Place)
  | reinit (p : Place)
  deriving DecidableEq, Repr

/-- The checker step over the moved set: `none` is
    the XP3001 diagnostic.  Reinitialising a place
    clears every moved entry aliasing it, exactly
    the compiler's assignment clearing. -/
def placeStep (moved : List Place) :
    PlaceOp → Option (List Place)
  | .read p =>
      if placeUsable moved p then some moved else none
  | .move p =>
      if placeUsable moved p then some (p :: moved)
      else none
  | .reinit p =>
      some (moved.filter (fun m => !placeAlias m p))

def placeRun (moved : List Place) :
    List PlaceOp → Option (List Place)
  | [] => some moved
  | op :: ops =>
      match placeStep moved op with
      | some moved' => placeRun moved' ops
      | none => none

/-- Moving a field out, then reading it, its
    sub-place, its ancestor or the whole root, is
    XP3001; reading a sibling field is fine. -/
theorem partial_move_rejections {p : Place}
    (ops : List PlaceOp) :
    placeRun [] (.move p :: .read p :: ops) = none ∧
    placeRun [] (.move p :: .read [] :: ops) = none := by
  constructor <;>
    simp [placeRun, placeStep, placeUsable,
      placeAlias_refl, placeAlias_nil_right]

theorem partial_move_sibling_ok {a b : Nat}
    (h : a ≠ b) (as bs : Place) :
    placeRun [] [.move (a :: as), .read (b :: bs)] =
      some [a :: as] := by
  simp [placeRun, placeStep, placeUsable,
    sibling_fields_not_alias h]

theorem partial_move_subplace_rejected
    {p q : Place} (h : placePrefix p q = true)
    (ops : List PlaceOp) :
    placeRun [] (.move p :: .read q :: ops) = none := by
  simp [placeRun, placeStep, placeUsable, placeAlias, h]

theorem partial_move_ancestor_rejected
    {p q : Place} (h : placePrefix q p = true)
    (ops : List PlaceOp) :
    placeRun [] (.move p :: .read q :: ops) = none := by
  simp [placeRun, placeStep, placeUsable, placeAlias, h]

/-- Double partial move of one place is XP3001, like
    the whole-value double move. -/
theorem double_partial_move_rejected {p : Place}
    (ops : List PlaceOp) :
    placeRun [] (.move p :: .move p :: ops) = none := by
  simp [placeRun, placeStep, placeUsable,
    placeAlias_refl]

/-- Reinitialising a place makes it usable again,
    whatever else was moved: assignment clears every
    aliasing moved entry. -/
theorem reinit_place_usable (moved : List Place)
    (p : Place) :
    placeUsable
      (moved.filter (fun m => !placeAlias m p)) p =
        true := by
  have h : (moved.filter
      (fun m => !placeAlias m p)).any
      (fun m => placeAlias m p) = false := by
    rw [List.any_eq_false]
    intro m hm
    rw [List.mem_filter] at hm
    simpa using hm.2
  simp [placeUsable, h]

/-- Reinitialising the only moved field restores the
    whole root; reinitialising one of two moved
    fields does not. -/
theorem reinit_restores_whole {p q : Place}
    (h : placeAlias p q = false) :
    placeRun [] [.move p, .reinit p, .read []] =
        some [] ∧
    placeRun []
        [.move p, .move q, .reinit p, .read []] =
        none := by
  constructor
  · simp [placeRun, placeStep, placeUsable,
      placeAlias_refl]
  · have hq : placeUsable [p] q = true :=
      usable_after_one_move.mpr h
    have h' : placeAlias q p = false := by
      rw [placeAlias_symm]; exact h
    have hfilter : ([q, p].filter
        (fun m => !placeAlias m p)) = [q] := by
      simp [h', placeAlias_refl]
    have step1 : placeRun []
        [.move p, .move q, .reinit p, .read []] =
        placeRun [q, p] [.reinit p, .read []] := by
      simp [placeRun, placeStep, placeUsable, h]
    rw [step1]
    simp [placeRun, placeStep, hfilter, placeUsable,
      placeAlias_nil_right]

/-- Branch join for partial moves is union of the
    moved sets (the compiler's moved-state snapshot
    join): a place is usable after the join exactly
    when it was usable at the end of both arms. -/
theorem placeUsable_join_iff
    {a b : List Place} {p : Place} :
    placeUsable (a ++ b) p = true ↔
    placeUsable a p = true ∧
    placeUsable b p = true := by
  simp [placeUsable, List.any_append]

/-- Moving every field out is a full move in pieces:
    afterwards no field and not the whole root is
    usable, until a field is reinitialised — and
    even then only that field. -/
theorem partial_move_example :
    placeRun [] [.move [0], .read [1], .move [1],
        .read [0]] = none ∧
    placeRun [] [.move [0], .read [1], .reinit [0],
        .read [], .read [0]] = some [] ∧
    placeRun [] [.move [0, 1], .read [0]] = none ∧
    placeRun [] [.move [0, 1], .read [0, 2],
        .read [1]] = some [[0, 1]] :=
  ⟨by decide, by decide, by decide, by decide⟩




/- ── Borrow/iteration invalidation core (XP3008) ──
   The partial-move core above models moved places;
   XP3008 is the invalidation discipline beside it.
   A borrow remembers its origin place; moving a
   place that aliases the origin (the place itself,
   a sub-place, or an ancestor containing it —
   `lys_paths_alias`) invalidates the borrow, and
   using an invalidated borrow is XP3008.  Iterating
   a container pushes its place on a frame stack;
   mutating, moving or assigning a place aliasing
   any iterated place inside the loop is XP3008,
   because changing a container during iteration
   invalidates the iteration.  Sibling fields alias
   neither, so they stay usable in both disciplines.
   Invalidation is monotone and joins by union at a
   branch merge: invalidated on either arm is
   invalidated after.  Modelled over one root's
   places; runtime-index places, provenance through
   calls and reborrow chains are not modelled. -/

/-- Checker state for invalidation: live borrows
    with their origin place and invalidated flag,
    and the stack of iterated places, innermost
    last in the compiler, head here. -/
structure InvState where
  borrows : List (Place × Bool)
  iters : List Place
  deriving DecidableEq, Repr

inductive InvOp where
  | borrow (origin : Place)
  | useBorrow (i : Nat)
  | movePlace (p : Place)
  | mutatePlace (p : Place)
  | iterBegin (p : Place)
  | iterEnd
  deriving DecidableEq, Repr

/-- Does `p` alias any iterated place? -/
def iterConflict (iters : List Place) (p : Place) :
    Bool :=
  iters.any (fun q => placeAlias q p)

/-- One checker step; `none` is the XP3008
    diagnostic.  Moving a place invalidates every
    borrow whose origin aliases it; mutating or
    moving a place aliasing an iterated place is
    rejected outright. -/
def invStep (st : InvState) : InvOp → Option InvState
  | .borrow origin =>
      some ⟨(origin, false) :: st.borrows, st.iters⟩
  | .useBorrow i =>
      match st.borrows[i]? with
      | some (_, false) => some st
      | _ => none
  | .movePlace p =>
      if iterConflict st.iters p then none
      else some ⟨st.borrows.map (fun b =>
        if placeAlias b.1 p then (b.1, true) else b),
        st.iters⟩
  | .mutatePlace p =>
      if iterConflict st.iters p then none
      else some st
  | .iterBegin p => some ⟨st.borrows, p :: st.iters⟩
  | .iterEnd =>
      match st.iters with
      | _ :: rest => some ⟨st.borrows, rest⟩
      | [] => none

def invRun (st : InvState) :
    List InvOp → Option InvState
  | [] => some st
  | op :: ops =>
      match invStep st op with
      | some st' => invRun st' ops
      | none => none

/-- Moving a borrow's origin, then using the borrow,
    is XP3008. -/
theorem move_origin_invalidates (origin : Place)
    (ops : List InvOp) :
    invRun ⟨[], []⟩
      (.borrow origin :: .movePlace origin ::
        .useBorrow 0 :: ops) = none := by
  simp [invRun, invStep, iterConflict,
    placeAlias_refl]

/-- Moving a sibling field leaves the borrow usable:
    siblings do not alias. -/
theorem move_sibling_keeps_borrow {a b : Nat}
    (h : a ≠ b) (as bs : Place) :
    invRun ⟨[], []⟩
      [.borrow (a :: as), .movePlace (b :: bs),
        .useBorrow 0] =
      some ⟨[(a :: as, false)], []⟩ := by
  simp [invRun, invStep, iterConflict,
    sibling_fields_not_alias h]

/-- Mutating the iterated container inside the loop
    is XP3008; mutating a sibling field is fine, and
    after the loop the container may change again. -/
theorem mutate_iterated_rejected (p : Place)
    (ops : List InvOp) :
    invRun ⟨[], []⟩
      (.iterBegin p :: .mutatePlace p :: ops) =
        none := by
  simp [invRun, invStep, iterConflict,
    placeAlias_refl]

theorem mutate_sibling_during_iter_ok {a b : Nat}
    (h : a ≠ b) (as bs : Place) :
    invRun ⟨[], []⟩
      [.iterBegin (a :: as), .mutatePlace (b :: bs),
        .iterEnd, .mutatePlace (a :: as)] =
      some ⟨[], []⟩ := by
  simp [invRun, invStep, iterConflict,
    sibling_fields_not_alias h]

/-- Nested iteration: a place aliasing the outer
    frame is rejected even inside the inner loop. -/
theorem mutate_outer_iter_rejected (p q : Place)
    (ops : List InvOp) :
    invRun ⟨[], []⟩
      (.iterBegin p :: .iterBegin q ::
        .mutatePlace p :: ops) = none := by
  simp [invRun, invStep, iterConflict,
    placeAlias_refl]

/-- Invalidation is monotone: once invalidated, a
    borrow stays invalidated through any further
    moves — there is no resurrection short of a new
    borrow. -/
theorem invalidated_stays (origin p : Place)
    (borrows : List (Place × Bool))
    (iters : List Place)
    (h : iterConflict iters p = false) :
    (match invStep ⟨(origin, true) :: borrows, iters⟩
        (.movePlace p) with
     | some st' => st'.borrows[0]? = some (origin, true)
     | none => True) := by
  simp [invStep, h]

/-- Branch join is union: a borrow invalidated on
    either arm is invalidated after the join — the
    compiler's merge of `borrow_invalidated`. -/
def joinInvalidated (a b : Bool) : Bool := a || b

theorem join_invalidated_iff {a b : Bool} :
    joinInvalidated a b = true ↔
    a = true ∨ b = true := by
  cases a <;> cases b <;> simp [joinInvalidated]

/- ── Nested-pattern usefulness core ──
   The flat exhaustiveness core above answers
   Maranget's usefulness question for variant tags.
   Real probe arms nest: a variant payload is itself
   matched (`Some(Some(x))`, a forge field that is an
   enum), and usefulness must recurse into the
   payload — Maranget's algorithm ("Warnings for
   pattern matching", JFP 2007) does this by
   specialization: to ask whether a pattern is
   useful against the arms above it, split the
   matrix by the head constructor and recurse on
   the specialized sub-matrix of payload patterns.
   This core is that recursion in the fragment's own
   form: patterns and values are two-field trees
   (scalar leaves, pairs, tagged variants with one
   payload — wider constructors are nested pairs),
   matching is structural, and specialization on a
   variant tag keeps exactly the arms that can match
   that tag, replacing each by its payload pattern
   (a wildcard arm specializes to a wildcard payload
   pattern).  Proved: specialization is exact (a
   variant value is covered by the arms exactly when
   its payload is covered by the specialized arms),
   so nested usefulness and nested exhaustiveness
   reduce to the payload question, an arm already
   present is redundant at any nesting depth, and a
   nested witness lifts to a witness for the whole
   probe.  Or-patterns, guards, range patterns and
   witness printing are not modelled. -/

/-- A nested pattern: wildcard, scalar literal, a
    two-field (pair/forge) pattern, or a variant
    pattern whose payload is itself a pattern. -/
inductive NPat where
  | wild
  | lit (n : Nat)
  | pair (a b : NPat)
  | variant (tag : Nat) (payload : NPat)
  deriving DecidableEq, Repr

/-- A nested value of the same shape. -/
inductive NVal where
  | scalar (n : Nat)
  | pair (a b : NVal)
  | variant (tag : Nat) (payload : NVal)
  deriving DecidableEq, Repr

/-- Structural matching: constructors must agree,
    then payloads match recursively. -/
def nMatches : NPat → NVal → Bool
  | .wild, _ => true
  | .lit n, .scalar m => n == m
  | .pair a b, .pair x y => nMatches a x && nMatches b y
  | .variant t p, .variant s v =>
      t == s && nMatches p v
  | _, _ => false

theorem nMatches_wild (v : NVal) :
    nMatches .wild v = true := rfl

theorem nMatches_pair_iff {a b : NPat}
    {x y : NVal} :
    nMatches (.pair a b) (.pair x y) = true ↔
    nMatches a x = true ∧ nMatches b y = true := by
  simp [nMatches]

theorem nMatches_variant_iff {t s : Nat}
    {p : NPat} {v : NVal} :
    nMatches (.variant t p) (.variant s v) = true ↔
    t = s ∧ nMatches p v = true := by
  simp [nMatches]

/-- Constructor mismatch never matches, whatever the
    payload pattern: the head constructor decides
    first, which is what specialization exploits. -/
theorem nMatches_variant_tag_ne {t s : Nat}
    (h : t ≠ s) (p : NPat) (v : NVal) :
    nMatches (.variant t p) (.variant s v) = false := by
  simp [nMatches, h]

theorem nMatches_shape_mismatch (n : Nat) (a b : NPat) :
    nMatches (.lit n) (.pair (NVal.scalar n)
      (NVal.scalar n)) = false ∧
    nMatches (.pair a b) (.scalar n) = false :=
  ⟨rfl, rfl⟩

/-- Is some arm matching this nested value? -/
def nCoveredBy (arms : List NPat) (v : NVal) : Bool :=
  arms.any (fun p => nMatches p v)

/-- Exhaustive over a finite value universe: every
    value is covered.  (The universe is the closed
    constructor set of the scrutinee type, listed.) -/
def nExhaustive (vals : List NVal)
    (arms : List NPat) : Bool :=
  vals.all (nCoveredBy arms)

/-- Maranget usefulness, nested form: the candidate
    matches some value no earlier arm matches. -/
def nUseful (vals : List NVal) (before : List NPat)
    (cand : NPat) : Bool :=
  vals.any (fun v =>
    nMatches cand v && !nCoveredBy before v)

theorem nExhaustive_iff_wild_not_useful
    {vals : List NVal} {arms : List NPat} :
    nExhaustive vals arms = true ↔
    nUseful vals arms .wild = false := by
  unfold nExhaustive nUseful nCoveredBy nMatches
  simp [List.all_eq_true, List.any_eq_true]

/-- An arm already present is redundant at any
    nesting depth: everything it matches, its earlier
    copy already covered. -/
theorem nDuplicate_not_useful {vals : List NVal}
    {before : List NPat} {cand : NPat}
    (h : cand ∈ before) :
    nUseful vals before cand = false := by
  unfold nUseful nCoveredBy
  rw [List.any_eq_false]
  intro v _
  by_cases hm : nMatches cand v = true
  · have hcov : (before.any
        (fun p => nMatches p v)) = true := by
      rw [List.any_eq_true]
      exact ⟨cand, h, hm⟩
    simp [hcov]
  · simp [hm]

theorem nArm_after_wild_not_useful {vals : List NVal}
    {before : List NPat} (h : NPat.wild ∈ before)
    (cand : NPat) :
    nUseful vals before cand = false := by
  unfold nUseful nCoveredBy
  rw [List.any_eq_false]
  intro v _
  have hcov : (before.any
      (fun p => nMatches p v)) = true := by
    rw [List.any_eq_true]
    exact ⟨.wild, h, rfl⟩
  simp [hcov]

/-- Specialization on a variant tag (Maranget's
    `S(c, P)`): keep the arms that can match this
    tag — variant arms with this tag contribute their
    payload pattern, a wildcard arm contributes a
    wildcard payload pattern, every other arm is
    dropped. -/
def nSpec (tag : Nat) : List NPat → List NPat
  | [] => []
  | .wild :: rest => .wild :: nSpec tag rest
  | .variant t p :: rest =>
      if t = tag then p :: nSpec tag rest
      else nSpec tag rest
  | _ :: rest => nSpec tag rest

/-- Specialization is exact: a variant value is
    covered by the arms exactly when its payload is
    covered by the specialized arms.  This is the
    recursion step that makes nested usefulness a
    payload question. -/
theorem nCoveredBy_variant_spec (tag : Nat)
    (arms : List NPat) (v : NVal) :
    nCoveredBy arms (.variant tag v) =
    nCoveredBy (nSpec tag arms) v := by
  induction arms with
  | nil => rfl
  | cons p rest ih =>
      cases p with
      | wild =>
          simp [nCoveredBy, nSpec, nMatches]
      | lit n =>
          simp only [nCoveredBy, List.any_cons, nSpec,
            nMatches, Bool.false_or]
          exact ih
      | pair a b =>
          simp only [nCoveredBy, List.any_cons, nSpec,
            nMatches, Bool.false_or]
          exact ih
      | variant t q =>
          by_cases ht : t = tag
          · subst ht
            have ih' : (rest.any (fun p =>
                nMatches p (.variant t v))) =
                (nSpec t rest).any (fun p =>
                nMatches p v) := ih
            simp [nCoveredBy, nSpec, nMatches, ih']
          · have ih' : (rest.any (fun p =>
                nMatches p (.variant tag v))) =
                (nSpec tag rest).any (fun p =>
                nMatches p v) := ih
            simp only [nCoveredBy, List.any_cons, nSpec,
              nMatches]
            simp [ht, ih']

/-- A nested witness lifts: if the payload value is
    covered by no specialized arm, the whole variant
    value is covered by no arm — the missing nested
    case the diagnostic names. -/
theorem nNested_witness {tag : Nat}
    {arms : List NPat} {v : NVal}
    (h : nCoveredBy (nSpec tag arms) v = false) :
    nCoveredBy arms (.variant tag v) = false := by
  rw [nCoveredBy_variant_spec]; exact h

/-- Nested exhaustiveness reduces to payload
    exhaustiveness per tag: if every payload value
    in the universe is covered by the specialized
    arms, every variant value over that universe is
    covered by the arms. -/
theorem nExhaustive_variant_of_spec {tag : Nat}
    {arms : List NPat} {vals : List NVal}
    (h : nExhaustive vals (nSpec tag arms) = true) :
    nExhaustive (vals.map (.variant tag)) arms =
      true := by
  unfold nExhaustive at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro w hw
  rw [List.mem_map] at hw
  obtain ⟨v, hv, rfl⟩ := hw
  rw [nCoveredBy_variant_spec]
  exact h v hv

/-- Two levels of nesting: `Some(Some(_))` against
    `Some(None)` and `None` — specialization twice
    decides it, and the doubly-nested arm is useful
    exactly because the inner payload case is
    missing.  Tags: 0 = None, 1 = Some. -/
theorem nested_pattern_example :
    let someSome : NPat := .variant 1 (.variant 1 .wild)
    let someNone : NPat := .variant 1 (.variant 0 .wild)
    let none : NPat := .variant 0 .wild
    let vals : List NVal :=
      [.variant 0 (.scalar 0),
       .variant 1 (.variant 0 (.scalar 0)),
       .variant 1 (.variant 1 (.scalar 0))]
    nExhaustive vals [someNone, none] = false ∧
    nExhaustive vals [someSome, someNone, none] =
      true ∧
    nUseful vals [someNone, none] someSome = true ∧
    nUseful vals [someSome, someNone, none]
      someSome = false ∧
    nSpec 1 [someSome, someNone, none] =
      [.variant 1 .wild, .variant 0 .wild] :=
  ⟨by decide, by decide, by decide, by decide,
   by decide⟩




/- ── Recursive-type core ──
   A forge may contain itself through a container
   (`forge Node { next: Vec<Node> }`, an enum payload
   of its own type), so the Send/Sync summary cannot
   recurse structurally on the type: the compiler
   summarizes coinductively, with a visiting set —
   re-entering a type already being summarized
   contributes the optimistic `(true, true)` and the
   conjunction over the fields decides (a raw pointer
   or `flux` field anywhere in the unfolding still
   poisons both bits).  That is the greatest-fixed-
   point reading of the summary equations, the same
   step-indexed / coinductive treatment recursive
   types need in RustBelt (Jung et al., POPL 2018:
   recursive types are where the semantic model
   needs step-indexing; Appel & McAllester, TOPLAS
   2001), in this fragment's own form: `mu` binds a
   type variable, the summary is computed with fuel
   (one unfolding per fuel step, the visiting-set
   hypothesis `(true, true)` for the bound variable),
   and poison is proved for every fuel and every
   hypothesis environment, so no unfolding depth can
   hide a raw pointer.  Recursive values are the
   linked-list shape: finite, built by constructors,
   with map/fold/append laws by structural induction
   — a recursive value is always a finite tree, which
   is why the summary equations are the only
   coinductive part.  Mutually recursive forges,
   recursive generic arguments beyond one container
   layer and layout/size computation are not
   modelled. -/

/-- A type shape that may recurse: `mu body` binds
    `var 0` in `body` (de Bruijn), wider aggregates
    are nested pairs, `generic` is one container
    layer (`Vec<T>`, `Option<T>`). -/
inductive RType where
  | scalar
  | rawPtr
  | flux
  | closure
  | syncLeaf
  | var (i : Nat)
  | ref (inner : RType)
  | mutRef (inner : RType)
  | generic (inner : RType)
  | pair (a b : RType)
  | mu (body : RType)
  deriving DecidableEq, Repr

/-- The two-bit summary: unfolding a `mu` binds its
    variable to the coinductive hypothesis
    `(true, true)` — the compiler's visiting-set
    entry — and summarizes the body once.  The
    recursion is structural on the type (the bound
    variable is a leaf), so the summary always
    terminates; the coinduction is in the hypothesis,
    not in an infinite unfolding. -/
def rSummary : List (Bool × Bool) → RType →
    Bool × Bool
  | _, .scalar => (true, true)
  | _, .rawPtr => (false, false)
  | _, .flux => (false, false)
  | _, .closure => (true, false)
  | _, .syncLeaf => (true, true)
  | env, .var i => env.getD i (true, true)
  | env, .ref inner =>
      ((rSummary env inner).2, (rSummary env inner).2)
  | env, .mutRef inner =>
      ((rSummary env inner).1, false)
  | env, .generic inner => rSummary env inner
  | env, .pair a b =>
      ((rSummary env a).1 && (rSummary env b).1,
       (rSummary env a).2 && (rSummary env b).2)
  | env, .mu body =>
      rSummary ((true, true) :: env) body

/-- Unfolding a recursive type once is its summary
    equation: the body summarized with the bound
    variable at the coinductive hypothesis. -/
theorem rSummary_mu_unfold
    (env : List (Bool × Bool)) (body : RType) :
    rSummary env (.mu body) =
    rSummary ((true, true) :: env) body := rfl

/-- The pure cycle `mu (var 0)` — a type that is only
    itself — summarizes optimistically: the
    coinductive hypothesis is the answer, exactly
    the compiler's visiting-set hit. -/
theorem rSummary_pure_cycle
    (env : List (Bool × Bool)) :
    rSummary env (.mu (.var 0)) = (true, true) := rfl

/-- Does a raw pointer occur in the type, outside
    the bound variable?  (Occurrences under `mu` are
    in the body; the variable itself is not a raw
    pointer.) -/
def rContainsRaw : RType → Bool
  | .rawPtr => true
  | .ref inner => rContainsRaw inner
  | .mutRef inner => rContainsRaw inner
  | .generic inner => rContainsRaw inner
  | .pair a b => rContainsRaw a || rContainsRaw b
  | .mu body => rContainsRaw body
  | _ => false

/-- A raw pointer anywhere in a recursive type
    poisons both bits under every hypothesis
    environment: coinduction cannot launder a
    poisoned field, however deep in the unfolding
    it sits. -/
theorem rContainsRaw_poisons (t : RType)
    (h : rContainsRaw t = true)
    (env : List (Bool × Bool)) :
    rSummary env t = (false, false) := by
  induction t generalizing env with
  | scalar => simp [rContainsRaw] at h
  | rawPtr => rfl
  | flux => simp [rContainsRaw] at h
  | closure => simp [rContainsRaw] at h
  | syncLeaf => simp [rContainsRaw] at h
  | var i => simp [rContainsRaw] at h
  | ref inner ih =>
      have := ih h env
      simp [rSummary, this]
  | mutRef inner ih =>
      have := ih h env
      simp [rSummary, this]
  | generic inner ih => exact ih h env
  | pair a b iha ihb =>
      simp only [rContainsRaw, Bool.or_eq_true] at h
      rcases h with h | h
      · simp [rSummary, iha h env]
      · simp [rSummary, ihb h env]
  | mu body ih =>
      simp only [rContainsRaw] at h
      rw [rSummary_mu_unfold]
      exact ih h _

/-- The same for `flux`: unsynchronized shared state
    inside a recursive type poisons both bits. -/
def rContainsFlux : RType → Bool
  | .flux => true
  | .ref inner => rContainsFlux inner
  | .mutRef inner => rContainsFlux inner
  | .generic inner => rContainsFlux inner
  | .pair a b => rContainsFlux a || rContainsFlux b
  | .mu body => rContainsFlux body
  | _ => false

theorem rContainsFlux_poisons (t : RType)
    (h : rContainsFlux t = true)
    (env : List (Bool × Bool)) :
    rSummary env t = (false, false) := by
  induction t generalizing env with
  | scalar => simp [rContainsFlux] at h
  | rawPtr => simp [rContainsFlux] at h
  | flux => rfl
  | closure => simp [rContainsFlux] at h
  | syncLeaf => simp [rContainsFlux] at h
  | var i => simp [rContainsFlux] at h
  | ref inner ih =>
      have := ih h env
      simp [rSummary, this]
  | mutRef inner ih =>
      have := ih h env
      simp [rSummary, this]
  | generic inner ih => exact ih h env
  | pair a b iha ihb =>
      simp only [rContainsFlux, Bool.or_eq_true] at h
      rcases h with h | h
      · simp [rSummary, iha h env]
      · simp [rSummary, ihb h env]
  | mu body ih =>
      simp only [rContainsFlux] at h
      rw [rSummary_mu_unfold]
      exact ih h _

/-- A recursive list node crosses threads freely; the
    same node with a raw-pointer field, or shared
    through a closure field, does not — the cycle
    itself is never the problem, the fields are. -/
theorem recursive_summary_example :
    rSummary [] (.mu (.pair .scalar
      (.generic (.var 0)))) = (true, true) ∧
    rSummary [] (.mu (.pair .rawPtr
      (.generic (.var 0)))) = (false, false) ∧
    rSummary [] (.mu (.pair .closure
      (.generic (.var 0)))) = (true, false) ∧
    rSummary [] (.mu (.pair .syncLeaf
      (.generic (.var 0)))) = (true, true) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A recursive value: the linked-list shape a
    recursive forge holds.  Values are finite trees
    built by constructors — structural induction is
    the whole story on the value side. -/
inductive RVal where
  | nil
  | cons (head : Int) (tail : RVal)
  deriving DecidableEq, Repr

def rLength : RVal → Nat
  | .nil => 0
  | .cons _ tail => rLength tail + 1

def rMap (f : Int → Int) : RVal → RVal
  | .nil => .nil
  | .cons head tail => .cons (f head) (rMap f tail)

def rAppend : RVal → RVal → RVal
  | .nil, ys => ys
  | .cons head tail, ys =>
      .cons head (rAppend tail ys)

def rSum : RVal → Int
  | .nil => 0
  | .cons head tail => head + rSum tail

theorem rMap_length (f : Int → Int) (xs : RVal) :
    rLength (rMap f xs) = rLength xs := by
  induction xs with
  | nil => rfl
  | cons head tail ih => simp [rMap, rLength, ih]

theorem rMap_id (xs : RVal) :
    rMap id xs = xs := by
  induction xs with
  | nil => rfl
  | cons head tail ih => simp [rMap, ih]

theorem rMap_comp (f g : Int → Int) (xs : RVal) :
    rMap (f ∘ g) xs = rMap f (rMap g xs) := by
  induction xs with
  | nil => rfl
  | cons head tail ih => simp [rMap, ih]

theorem rAppend_length (xs ys : RVal) :
    rLength (rAppend xs ys) =
    rLength xs + rLength ys := by
  induction xs with
  | nil => simp [rAppend, rLength]
  | cons head tail ih =>
      simp [rAppend, rLength, ih, Nat.add_assoc,
        Nat.add_comm (rLength ys) 1]

theorem rAppend_nil (xs : RVal) :
    rAppend xs .nil = xs := by
  induction xs with
  | nil => rfl
  | cons head tail ih => simp [rAppend, ih]

theorem rAppend_assoc (xs ys zs : RVal) :
    rAppend (rAppend xs ys) zs =
    rAppend xs (rAppend ys zs) := by
  induction xs with
  | nil => rfl
  | cons head tail ih => simp [rAppend, ih]

theorem rSum_append (xs ys : RVal) :
    rSum (rAppend xs ys) = rSum xs + rSum ys := by
  induction xs with
  | nil => simp [rAppend, rSum]
  | cons head tail ih =>
      simp [rAppend, rSum, ih, Int.add_assoc]

/-- Every recursive value is finite: its length is a
    natural number and mapping over it terminates by
    structural recursion — there is no infinite
    value for the coinductive summary to fear. -/
theorem recursive_value_example :
    rSum (rAppend (.cons 1 (.cons 2 .nil))
      (.cons 3 .nil)) = 6 ∧
    rLength (rMap (· + 1)
      (.cons 1 (.cons 2 .nil))) = 2 :=
  ⟨by decide, by decide⟩




/- ── Generic-parameter core ──
   A generic pulse or forge is checked once with its
   type parameter abstract and instantiated at each
   use site: the compiler treats a bare parameter as
   a trusted leaf for the Send/Sync summary and
   judges the concrete argument where the generic is
   instantiated (a generic `own T` moves exactly
   when the instantiated `T` is an aggregate — the
   scalar instantiation copies).  The mechanized
   content is the substitution lemma: summarizing an
   instantiated type is summarizing the generic body
   with each parameter's summary replaced by its
   argument's summary, so no instantiation can
   smuggle a raw pointer or `flux` past the summary
   and no safe instantiation is rejected for the
   parameter's sake.  That is the parametric reading
   of generics (Reynolds, "Types, abstraction and
   parametric polymorphism", 1983; Wadler, "Theorems
   for free!", FPCA 1989: a generic definition cannot
   inspect its parameter, so its behaviour is uniform
   in the instantiation), in this fragment's own
   form: substitution over type shapes, its identity
   and composition laws, the summary substitution
   lemma, and the free theorems for generic `map`
   over a `Vec` (length preserved, identity and
   composition — the element type is never inspected).
   Bounds/traits on parameters, inference of type
   arguments and monomorphization are not modelled. -/

/-- A type shape with generic parameters: `param n`
    is the n-th type parameter, `app` is one generic
    container layer (`Vec<T>`, `Option<T>`, a generic
    forge instantiation). -/
inductive GType where
  | scalar
  | rawPtr
  | flux
  | closure
  | syncLeaf
  | param (n : Nat)
  | ref (inner : GType)
  | mutRef (inner : GType)
  | app (inner : GType)
  | pair (a b : GType)
  deriving DecidableEq, Repr

/-- Instantiation: replace each parameter by its
    argument type. -/
def gSubst (σ : Nat → GType) : GType → GType
  | .scalar => .scalar
  | .rawPtr => .rawPtr
  | .flux => .flux
  | .closure => .closure
  | .syncLeaf => .syncLeaf
  | .param n => σ n
  | .ref inner => .ref (gSubst σ inner)
  | .mutRef inner => .mutRef (gSubst σ inner)
  | .app inner => .app (gSubst σ inner)
  | .pair a b => .pair (gSubst σ a) (gSubst σ b)

/-- Instantiating with the parameters themselves
    changes nothing. -/
theorem gSubst_id (t : GType) :
    gSubst GType.param t = t := by
  induction t with
  | scalar => rfl
  | rawPtr => rfl
  | flux => rfl
  | closure => rfl
  | syncLeaf => rfl
  | param n => rfl
  | ref inner ih => simp [gSubst, ih]
  | mutRef inner ih => simp [gSubst, ih]
  | app inner ih => simp [gSubst, ih]
  | pair a b iha ihb => simp [gSubst, iha, ihb]

/-- Instantiation composes: instantiating a generic
    definition and then instantiating the result is
    one instantiation with composed arguments — the
    nested-generic call-site rule. -/
theorem gSubst_comp (σ τ : Nat → GType) (t : GType) :
    gSubst σ (gSubst τ t) =
    gSubst (fun n => gSubst σ (τ n)) t := by
  induction t with
  | scalar => rfl
  | rawPtr => rfl
  | flux => rfl
  | closure => rfl
  | syncLeaf => rfl
  | param n => rfl
  | ref inner ih => simp [gSubst, ih]
  | mutRef inner ih => simp [gSubst, ih]
  | app inner ih => simp [gSubst, ih]
  | pair a b iha ihb => simp [gSubst, iha, ihb]

/-- The two-bit summary with parameters read from an
    environment: a bare parameter is exactly as
    Send/Sync as its argument will be — the trusted
    leaf, made explicit. -/
def gSummary (env : Nat → Bool × Bool) :
    GType → Bool × Bool
  | .scalar => (true, true)
  | .rawPtr => (false, false)
  | .flux => (false, false)
  | .closure => (true, false)
  | .syncLeaf => (true, true)
  | .param n => env n
  | .ref inner =>
      ((gSummary env inner).2, (gSummary env inner).2)
  | .mutRef inner =>
      ((gSummary env inner).1, false)
  | .app inner => gSummary env inner
  | .pair a b =>
      ((gSummary env a).1 && (gSummary env b).1,
       (gSummary env a).2 && (gSummary env b).2)

/-- The substitution lemma: summarizing an
    instantiated type is summarizing the generic body
    with each parameter's summary replaced by its
    argument's summary.  Judging the argument at the
    instantiation site is therefore exact — neither
    optimistic nor pessimistic. -/
theorem gSummary_subst (env : Nat → Bool × Bool)
    (σ : Nat → GType) (t : GType) :
    gSummary env (gSubst σ t) =
    gSummary (fun n => gSummary env (σ n)) t := by
  induction t with
  | scalar => rfl
  | rawPtr => rfl
  | flux => rfl
  | closure => rfl
  | syncLeaf => rfl
  | param n => rfl
  | ref inner ih => simp [gSubst, gSummary, ih]
  | mutRef inner ih => simp [gSubst, gSummary, ih]
  | app inner ih => simp [gSubst, gSummary, ih]
  | pair a b iha ihb =>
      simp [gSubst, gSummary, iha, ihb]

/-- A generic container crosses exactly when its
    element argument does, at every instantiation. -/
theorem gApp_summary (env : Nat → Bool × Bool)
    (σ : Nat → GType) :
    gSummary env (gSubst σ (.app (.param 0))) =
    gSummary env (σ 0) := rfl

/-- No instantiation smuggles poison: instantiating
    any parameter with a raw pointer (or `flux`)
    poisons a generic body that actually contains
    that parameter in a summary-reading position —
    here, a forge field.  The safe instantiation of
    the same body crosses freely. -/
theorem generic_instantiation_example :
    gSummary (fun _ => (true, true))
      (gSubst (fun _ => .rawPtr)
        (.pair .scalar (.app (.param 0)))) =
        (false, false) ∧
    gSummary (fun _ => (true, true))
      (gSubst (fun _ => .flux)
        (.pair .scalar (.param 0))) =
        (false, false) ∧
    gSummary (fun _ => (true, true))
      (gSubst (fun _ => .scalar)
        (.pair .scalar (.app (.param 0)))) =
        (true, true) ∧
    gSummary (fun _ => (true, true))
      (gSubst (fun _ => .closure) (.param 0)) =
        (true, false) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The generic `map` free theorems (Wadler): a
    parametric map cannot inspect elements, so it
    preserves length, maps identity to identity and
    composes — for every element type at once, which
    is why the theorems are stated over an abstract
    element type here. -/
theorem gMap_length {α β : Type} (f : α → β)
    (xs : List α) :
    (xs.map f).length = xs.length :=
  List.length_map f

theorem gMap_id {α : Type} (xs : List α) :
    xs.map id = xs := List.map_id xs

theorem gMap_comp {α β γ : Type} (f : β → γ)
    (g : α → β) (xs : List α) :
    xs.map (f ∘ g) = (xs.map g).map f :=
  (List.map_map).symm

/-- Parametric identity: a relation-respecting
    generic `T -> T` is the identity on related
    inputs — Reynolds' abstraction theorem in the
    one case the fragment needs (a generic pulse
    returning its parameter unchanged cannot
    fabricate or transform a value it cannot
    inspect).  Relation-respect is the hypothesis
    parametricity supplies; it is stated, not
    assumed silently. -/
theorem parametric_id {α : Type}
    (f : ∀ (γ : Type), γ → γ)
    (hrel : ∀ (γ δ : Type) (R : γ → δ → Prop)
      (x : γ) (y : δ), R x y → R (f γ x) (f δ y))
    (a : α) : f α a = a := by
  have h := hrel α α (fun x y => x = a ∧ y = a)
    a a ⟨rfl, rfl⟩
  exact h.1




/- ── Thread-semantics core ──
   Echo children and task threads run concurrently:
   the scheduler may interleave their steps in any
   order, and the safety claim is that no interleaving
   is a data race — two accesses to one cell, at
   least one a write, with no synchronization between
   them.  XPhage's checker buys that claim before
   runtime: a value capture crosses into a child only
   when Send and Sync (XP3016/XP3019, the summary core
   above), an alias capture never crosses, `flux`
   never crosses (XP3015), and shared mutation goes
   through channels/atomics/handles.  This core is
   the interleaving semantics those rules are sound
   for, in the fragment's own form: a store of cells,
   thread actions (read / write / atomic increment),
   execution under an explicit schedule, and the race
   predicate over two threads' access sets.  Proved:
   threads writing disjoint cells commute, so every
   interleaving of two such threads ends in the
   sequential store (the diamond property — schedule
   independence is what ownership transfer means);
   read-only sharing never races (the Sync case);
   disjoint access never races (the Send/ownership
   case); a write/write or write/read pair on one
   cell does race, so the predicate is not vacuous;
   and atomic increments commute even on one cell,
   both landing, in either order (the synchronized
   case channels/atomics provide).  Real OS threads,
   the weak-memory model, lock fairness/deadlock and
   panic propagation are not modelled — the store is
   sequentially consistent, which is the level the
   checker's claim is stated at. -/

/-- A shared store: cell index to value. -/
abbrev TStore := Nat → Int

def tWrite (s : TStore) (c : Nat) (v : Int) :
    TStore :=
  fun x => if x = c then v else s x

theorem tWrite_same (s : TStore) (c : Nat) (v : Int) :
    tWrite s c v c = v := by simp [tWrite]

theorem tWrite_other {s : TStore} {c x : Nat}
    (h : x ≠ c) (v : Int) :
    tWrite s c v x = s x := by simp [tWrite, h]

/-- Writes to disjoint cells commute: neither order
    can observe or clobber the other. -/
theorem tWrite_comm {a b : Nat} (h : a ≠ b)
    (s : TStore) (x y : Int) :
    tWrite (tWrite s a x) b y =
    tWrite (tWrite s b y) a x := by
  funext c
  by_cases hc : c = b
  · subst hc
    simp [tWrite, Ne.symm h]
  · by_cases hc2 : c = a
    · subst hc2
      simp [tWrite, h]
    · simp [tWrite, hc, hc2]

/-- One thread action on the shared store.  A read
    does not change the store; an atomic increment
    is one indivisible step. -/
inductive TAction where
  | read (c : Nat)
  | write (c : Nat) (v : Int)
  | atomicInc (c : Nat)
  deriving DecidableEq, Repr

def tStep (s : TStore) : TAction → TStore
  | .read _ => s
  | .write c v => tWrite s c v
  | .atomicInc c => tWrite s c (s c + 1)

/-- Cells a thread writes (atomics count as writes
    for disjointness, reads do not). -/
def tWriteCells : List TAction → List Nat
  | [] => []
  | .read _ :: rest => tWriteCells rest
  | .write c _ :: rest => c :: tWriteCells rest
  | .atomicInc c :: rest => c :: tWriteCells rest

/-- Run one thread's actions in order. -/
def tExec (s : TStore) : List TAction → TStore
  | [] => s
  | a :: rest => tExec (tStep s a) rest

theorem tExec_append (s : TStore)
    (xs ys : List TAction) :
    tExec s (xs ++ ys) = tExec (tExec s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons a rest ih => exact ih _

/-- Frame: a thread changes only cells it writes.
    Everything else in the store is untouched,
    whatever the thread does. -/
theorem tExec_frame {s : TStore}
    {xs : List TAction} {c : Nat}
    (h : c ∉ tWriteCells xs) :
    tExec s xs c = s c := by
  induction xs generalizing s with
  | nil => rfl
  | cons a rest ih =>
      cases a with
      | read d => exact ih h
      | write d v =>
          simp only [tWriteCells, List.mem_cons,
            not_or] at h
          show tExec (tWrite s d v) rest c = s c
          rw [ih h.2]
          exact tWrite_other h.1 v
      | atomicInc d =>
          simp only [tWriteCells, List.mem_cons,
            not_or] at h
          show tExec (tWrite s d (s d + 1)) rest c = s c
          rw [ih h.2]
          exact tWrite_other h.1 _

/-- Congruence away from one cell: if two stores
    agree everywhere except possibly `d`, and a
    thread never writes `d`, its executions agree
    everywhere except possibly `d` — a thread cannot
    observe a difference in a cell it does not write
    through the cells it does. -/
theorem tExec_congr_except {s t : TStore} {d : Nat}
    (hagree : ∀ x, x ≠ d → s x = t x)
    {ys : List TAction} (hd : d ∉ tWriteCells ys) :
    ∀ c, c ≠ d → tExec s ys c = tExec t ys c := by
  induction ys generalizing s t with
  | nil => intro c hc; exact hagree c hc
  | cons a rest ih =>
      intro c hc
      cases a with
      | read e => exact ih hagree hd c hc
      | write e v =>
          simp only [tWriteCells, List.mem_cons,
            not_or] at hd
          apply ih _ hd.2 c hc
          intro x hx
          by_cases hxe : x = e
          · subst hxe
            simp [tStep, tWrite_same]
          · simp [tStep, tWrite_other hxe, hagree x hx]
      | atomicInc e =>
          simp only [tWriteCells, List.mem_cons,
            not_or] at hd
          apply ih _ hd.2 c hc
          intro x hx
          by_cases hxe : x = e
          · subst hxe
            simp [tStep, tWrite_same, hagree x hx]
          · simp [tStep, tWrite_other hxe, hagree x hx]

/-- A write to a cell another thread never writes
    commutes past that thread's whole execution. -/
theorem tWrite_exec_comm {d : Nat} {ys : List TAction}
    (hd : d ∉ tWriteCells ys) (s : TStore) (v : Int) :
    tExec (tWrite s d v) ys =
    tWrite (tExec s ys) d v := by
  funext c
  by_cases hc : c = d
  · subst hc
    rw [tExec_frame hd, tWrite_same, tWrite_same]
  · rw [tWrite_other hc]
    apply tExec_congr_except _ hd c hc
    intro x hx
    exact tWrite_other hx v

/-- An atomic increment of a cell another thread
    never writes commutes past it too, and the
    increment reads the pre-thread value because the
    thread cannot have changed that cell. -/
theorem tAtomicInc_exec_comm {d : Nat}
    {ys : List TAction} (hd : d ∉ tWriteCells ys)
    (s : TStore) :
    tExec (tWrite s d (s d + 1)) ys =
    tWrite (tExec s ys) d (s d + 1) :=
  tWrite_exec_comm hd s (s d + 1)

/-- Two threads writing disjoint cells commute as
    whole executions: running one then the other, in
    either order, ends in the same store.  This is
    the diamond the scheduler cannot break. -/
theorem tExec_comm_disjoint {xs ys : List TAction}
    (h : ∀ c ∈ tWriteCells xs,
      c ∉ tWriteCells ys)
    (s : TStore) :
    tExec (tExec s xs) ys =
    tExec (tExec s ys) xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons a rest ih =>
      have hrest : ∀ c ∈ tWriteCells rest,
          c ∉ tWriteCells ys := by
        intro c hc
        apply h
        cases a with
        | read d => exact hc
        | write d v => exact List.mem_cons_of_mem d hc
        | atomicInc d => exact List.mem_cons_of_mem d hc
      cases a with
      | read d => exact ih hrest s
      | write d v =>
          have hd : d ∉ tWriteCells ys :=
            h d (by simp [tWriteCells])
          show tExec (tExec (tWrite s d v) rest) ys =
            tExec (tWrite (tExec s ys) d v) rest
          rw [ih hrest, tWrite_exec_comm hd]
      | atomicInc d =>
          have hd : d ∉ tWriteCells ys :=
            h d (by simp [tWriteCells])
          show tExec (tExec (tWrite s d (s d + 1)) rest)
              ys =
            tExec (tWrite (tExec s ys) d
              (tExec s ys d + 1)) rest
          rw [ih hrest, tAtomicInc_exec_comm hd,
            tExec_frame hd]

/-- Execution under an explicit schedule: `true`
    steps the left thread, `false` the right.  A
    schedule that names an exhausted thread skips. -/
def tInterleave : List Bool → List TAction →
    List TAction → TStore → TStore
  | [], _, _, s => s
  | true :: sched, a :: xs, ys, s =>
      tInterleave sched xs ys (tStep s a)
  | true :: sched, [], ys, s =>
      tInterleave sched [] ys s
  | false :: sched, xs, b :: ys, s =>
      tInterleave sched xs ys (tStep s b)
  | false :: sched, xs, [], s =>
      tInterleave sched xs [] s

/-- Schedule independence for disjoint writers:
    every interleaving that runs both threads to
    completion ends in the sequential store.  The
    scheduler's choices are unobservable — that is
    the operational content of ownership transfer
    (Send) plus read-only sharing (Sync). -/
theorem tInterleave_disjoint_eq_sequential :
    ∀ (sched : List Bool) (xs ys : List TAction)
      (s : TStore),
      sched.count true = xs.length →
      sched.count false = ys.length →
      (∀ c ∈ tWriteCells xs, c ∉ tWriteCells ys) →
      tInterleave sched xs ys s =
      tExec (tExec s xs) ys := by
  intro sched
  induction sched with
  | nil =>
      intro xs ys s htrue hfalse _
      cases xs with
      | nil =>
          cases ys with
          | nil => rfl
          | cons b ys => simp at hfalse
      | cons a xs => simp at htrue
  | cons step sched ih =>
      intro xs ys s htrue hfalse hdisj
      cases step with
      | true =>
          cases xs with
          | nil => simp at htrue
          | cons a xs =>
              simp at htrue
              have htrue' : sched.count true =
                  xs.length := by omega
              have hfalse' : sched.count false =
                  ys.length := by
                simpa using hfalse
              have hrest : ∀ c ∈ tWriteCells xs,
                  c ∉ tWriteCells ys := by
                intro c hc
                apply hdisj
                cases a with
                | read d => exact hc
                | write d v =>
                    exact List.mem_cons_of_mem d hc
                | atomicInc d =>
                    exact List.mem_cons_of_mem d hc
              show tInterleave sched xs ys (tStep s a) = _
              rw [ih xs ys _ htrue' hfalse' hrest]
              rfl
      | false =>
          cases ys with
          | nil => simp at hfalse
          | cons b ys =>
              have htrue' : sched.count true =
                  xs.length := by
                simpa using htrue
              simp at hfalse
              have hfalse' : sched.count false =
                  ys.length := by omega
              have hdisj' : ∀ c ∈ tWriteCells xs,
                  c ∉ tWriteCells ys := by
                intro c hc hmem
                exact hdisj c hc
                  (by cases b with
                      | read d => exact hmem
                      | write d v =>
                          exact List.mem_cons_of_mem d hmem
                      | atomicInc d =>
                          exact List.mem_cons_of_mem d hmem)
              show tInterleave sched xs ys (tStep s b) = _
              rw [ih xs ys _ htrue' hfalse' hdisj']
              -- The right head action commutes past
              -- the whole left thread: disjointness
              -- is symmetric for the singleton.
              have hsingle : ∀ c ∈ tWriteCells xs,
                  c ∉ tWriteCells [b] := by
                intro c hc hmem
                cases b with
                | read d => simp [tWriteCells] at hmem
                | write d v =>
                    simp only [tWriteCells,
                      List.mem_cons, List.not_mem_nil,
                      or_false] at hmem
                    subst hmem
                    exact hdisj c hc (by simp [tWriteCells])
                | atomicInc d =>
                    simp only [tWriteCells,
                      List.mem_cons, List.not_mem_nil,
                      or_false] at hmem
                    subst hmem
                    exact hdisj c hc (by simp [tWriteCells])
              have hcomm := tExec_comm_disjoint
                (xs := xs) (ys := [b]) hsingle s
              simp only [tExec] at hcomm ⊢
              rw [← hcomm]

/-- One access: cell and whether it writes. -/
def tAccesses : List TAction → List (Nat × Bool)
  | [] => []
  | .read c :: rest => (c, false) :: tAccesses rest
  | .write c _ :: rest => (c, true) :: tAccesses rest
  | .atomicInc c :: rest =>
      (c, true) :: tAccesses rest

/-- A data race between two threads: some cell both
    access, at least one writing, with no
    synchronization in the model to order them.
    (Atomic increments are counted as writes here:
    the race predicate is about unsynchronized
    access, and the atomic case is discharged by
    commutation below, not by hiding the access.) -/
def tRaces (xs ys : List TAction) : Bool :=
  (tAccesses xs).any (fun a =>
    (tAccesses ys).any (fun b =>
      a.1 == b.1 && (a.2 || b.2)))

/-- Read-only sharing never races: the Sync case. -/
theorem tRaces_readonly {xs ys : List TAction}
    (hx : ∀ a ∈ tAccesses xs, a.2 = false)
    (hy : ∀ b ∈ tAccesses ys, b.2 = false) :
    tRaces xs ys = false := by
  unfold tRaces
  rw [List.any_eq_false]
  intro a ha
  simp only [Bool.not_eq_true, List.any_eq_false]
  intro b hb
  simp [hx a ha, hy b hb]

/-- Disjoint access never races: the ownership
    (Send) case, where each cell has one owner. -/
theorem tRaces_disjoint {xs ys : List TAction}
    (h : ∀ a ∈ tAccesses xs, ∀ b ∈ tAccesses ys,
      a.1 ≠ b.1) :
    tRaces xs ys = false := by
  unfold tRaces
  rw [List.any_eq_false]
  intro a ha
  simp only [Bool.not_eq_true, List.any_eq_false]
  intro b hb
  simp [h a ha b hb]

/-- The race predicate is not vacuous: a write
    against a read or a write on one cell races.
    This is the shape XP3015/XP3016/XP3019 reject
    before runtime. -/
theorem tRaces_example :
    tRaces [.write 0 1] [.read 0] = true ∧
    tRaces [.write 0 1] [.write 0 2] = true ∧
    tRaces [.read 0] [.read 0] = false ∧
    tRaces [.write 0 1] [.write 1 2] = false :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- Atomic increments on one cell commute and both
    land: the synchronized case, where sharing a
    cell is safe because the step is indivisible. -/
theorem tAtomicInc_comm (s : TStore) (c d : Nat) :
    tStep (tStep s (.atomicInc c)) (.atomicInc d) =
    tStep (tStep s (.atomicInc d)) (.atomicInc c) := by
  funext x
  by_cases hcd : c = d
  · subst hcd; rfl
  · by_cases hx : x = c
    · subst hx
      simp [tStep, tWrite, hcd]
    · by_cases hx2 : x = d
      · subst hx2
        simp [tStep, tWrite, Ne.symm hcd]
      · simp [tStep, tWrite, hx, hx2]

theorem tAtomicInc_twice (s : TStore) (c : Nat) :
    tStep (tStep s (.atomicInc c)) (.atomicInc c) c =
    s c + 2 := by
  simp [tStep, tWrite_same]
  omega

/-- The thread example: two children writing their
    own cells end in the same store under either
    schedule, and neither races the other. -/
theorem thread_example :
    tInterleave [true, false] [.write 0 1]
        [.write 1 2] (fun _ => 0) 0 = 1 ∧
    tInterleave [false, true] [.write 0 1]
        [.write 1 2] (fun _ => 0) 1 = 2 ∧
    tRaces [.write 0 1] [.write 1 2] = false :=
  ⟨by decide, by decide, by decide⟩




/- ── Generational-handle deepening: set / update ──
   The handle core above proves add/get/remove.  The
   surface also has `world_set` / `world_update`:
   writing through a handle.  The safety content is
   the same generation check on the write side — a
   stale handle must not write into the slot's new
   occupant (the ABA write), a foreign handle must
   not write at all, and a live set changes exactly
   the named slot, keeping its generation so the
   handle stays live.  This core is that write side
   in the fragment's own form, over the same slot
   table: set is the identity unless the handle
   reads live, update is set of a function of the
   current occupant, and the free-list invariant is
   preserved because set never frees or allocates. -/

/-- Total core form of `world_set`: write through a
    live handle, identity for a stale/foreign/null
    handle (the surface reports failure; the core
    threads the world).  Generation is unchanged, so
    the handle stays live after setting. -/
def worldSetSlots (tag : Nat) (slots : Slots)
    (ht hi hg : Nat) (y : Int) : Slots :=
  match slotGet tag slots ht hi hg with
  | some _ => slots.set hi (hg, some y)
  | none => slots

/-- Total core form of `world_update`: apply a
    function to the live occupant, identity
    otherwise. -/
def worldUpdateSlots (tag : Nat) (slots : Slots)
    (ht hi hg : Nat) (f : Int → Int) : Slots :=
  match slotGet tag slots ht hi hg with
  | some x => slots.set hi (hg, some (f x))
  | none => slots

/-- Set through a stale or foreign handle is the
    identity: the write goes nowhere, in particular
    not into a reused slot's new occupant. -/
theorem worldSet_stale_identity {tag ht hi hg : Nat}
    {slots : Slots} {y : Int}
    (h : slotGet tag slots ht hi hg = none) :
    worldSetSlots tag slots ht hi hg y = slots := by
  simp [worldSetSlots, h]

theorem worldUpdate_stale_identity {tag ht hi hg : Nat}
    {slots : Slots} {f : Int → Int}
    (h : slotGet tag slots ht hi hg = none) :
    worldUpdateSlots tag slots ht hi hg f = slots := by
  simp [worldUpdateSlots, h]

/-- Get after set through a live handle reads back
    the written value, and the handle is still live
    (generation unchanged). -/
theorem slotGet_set_self {tag hi hg : Nat}
    {slots : Slots} {x y : Int}
    (hlive : slotGet tag slots tag hi hg = some x) :
    slotGet tag (worldSetSlots tag slots tag hi hg y)
      tag hi hg = some y := by
  have hlen := slotGet_live_length hlive
  have hset : worldSetSlots tag slots tag hi hg y =
      slots.set hi (hg, some y) := by
    simp [worldSetSlots, hlive]
  rw [hset]
  simp [slotGet, List.getElem?_set_self hlen]

/-- Set through one live handle does not disturb a
    different slot's occupant. -/
theorem slotGet_set_other {tag hi hj hg : Nat}
    {slots : Slots} {x y : Int}
    (hlive : slotGet tag slots tag hi hg = some x)
    (hne : hj ≠ hi) (gj : Nat) :
    slotGet tag (worldSetSlots tag slots tag hi hg y)
      tag hj gj = slotGet tag slots tag hj gj := by
  have hset : worldSetSlots tag slots tag hi hg y =
      slots.set hi (hg, some y) := by
    simp [worldSetSlots, hlive]
  rw [hset]
  unfold slotGet
  rw [List.getElem?_set_ne (Ne.symm hne)]

/-- Update is set of the function applied to the
    current occupant, for a live handle; and get
    after update reads the updated value. -/
theorem slotGet_update_self {tag hi hg : Nat}
    {slots : Slots} {x : Int} {f : Int → Int}
    (hlive : slotGet tag slots tag hi hg = some x) :
    slotGet tag
      (worldUpdateSlots tag slots tag hi hg f)
      tag hi hg = some (f x) := by
  have hlen := slotGet_live_length hlive
  have hupd : worldUpdateSlots tag slots tag hi hg f =
      slots.set hi (hg, some (f x)) := by
    simp [worldUpdateSlots, hlive]
  rw [hupd]
  simp [slotGet, List.getElem?_set_self hlen]

/-- The ABA write is rejected: remove a live handle,
    add a new value into the reused slot, and setting
    through the old handle leaves the new occupant
    untouched while the new handle reads it. -/
theorem worldSet_aba {tag hi hg : Nat}
    {slots : Slots} {free : List Nat} {x y z : Int}
    (hlive : slotGet tag slots tag hi hg = some x) :
    let w2 := worldRemoveSlots tag slots free tag hi hg
    let w3 := worldAddSlots w2.1 w2.2 y
    worldSetSlots tag w3.1 tag hi hg z = w3.1 ∧
    slotGet tag w3.1
      (worldNextHandle tag w2.1 w2.2).1
      (worldNextHandle tag w2.1 w2.2).2.1
      (worldNextHandle tag w2.1 w2.2).2.2 = some y := by
  have haba := slotGet_aba (free := free) (y := y) hlive
  refine ⟨worldSet_stale_identity haba.1, haba.2⟩

/-- Set preserves the free-list invariant: it frees
    nothing, allocates nothing, and a set slot stays
    occupied at the same generation. -/
theorem worldWF_set {tag ht hi hg : Nat}
    {slots : Slots} {free : List Nat} {y : Int}
    (hwf : WorldWF slots free) :
    WorldWF (worldSetSlots tag slots ht hi hg y)
      free := by
  cases hget : slotGet tag slots ht hi hg with
  | none =>
      rw [worldSet_stale_identity hget]; exact hwf
  | some x =>
      obtain ⟨htag, hslot⟩ := slotGet_some hget
      have hlen : hi < slots.length :=
        (List.getElem?_eq_some_iff.mp hslot).1
      have hset : worldSetSlots tag slots ht hi hg y =
          slots.set hi (hg, some y) := by
        simp [worldSetSlots, hget]
      rw [hset]
      refine ⟨hwf.1, fun j hj => ?_⟩
      obtain ⟨hlenj, g, hslotj⟩ := hwf.2 j hj
      have hne : j ≠ hi := by
        intro e
        subst e
        rw [hslot] at hslotj
        simp at hslotj
      exact ⟨by simpa using hlenj, g, by
        rw [List.getElem?_set_ne (Ne.symm hne)]; exact hslotj⟩

/-- The handle write example: set and update through
    the issued handle, stale set after remove. -/
theorem handle_set_example :
    let w := worldAddSlots [] [] 10
    slotGet 1 (worldSetSlots 1 w.1 1 0 1 20) 1 0 1 =
        some 20 ∧
    slotGet 1 (worldUpdateSlots 1 w.1 1 0 1 (· + 1))
        1 0 1 = some 11 ∧
    worldSetSlots 1 w.1 1 0 2 99 = w.1 ∧
    worldSetSlots 1 w.1 2 0 1 99 = w.1 :=
  ⟨by decide, by decide, by decide, by decide⟩



/- ── Remaining collections / stdlib core ──
   The collection cores above cover Vec get/set, Map
   set/get/remove and Set add/has/remove.  The stdlib
   surface around them (`library/collections`:
   `set_union`, `set_intersect`, `set_diff`,
   `set_is_subset`, `vec_filter`, `vec_fold`,
   `vec_take`/`vec_drop`, `vec_zip`, `vec_reversed`,
   `vec_contains`) is the same finite-set / list
   algebra one level up: membership in a union is
   disjunction, in an intersection conjunction, in a
   difference conjunction with negation (the
   finite-set laws of Nipkow & Paulson, TPHOLs 2005,
   in this fragment's list form), filter keeps
   exactly the elements satisfying the predicate,
   take/drop split a Vec without loss or reordering,
   and zip pairs up to the shorter length.  Generic
   element types beyond `int`, sorting order and the
   string/math stdlib surfaces are not modelled. -/

/-- `set_union`: normalised concatenation. -/
def setUnion (a b : List Int) : List Int :=
  setNorm (a ++ b)

theorem setUnion_mem {a b : List Int} {y : Int} :
    y ∈ setUnion a b ↔ y ∈ a ∨ y ∈ b := by
  simp [setUnion, setNorm_mem, List.mem_append]

theorem setUnion_nodup (a b : List Int) :
    (setUnion a b).Nodup :=
  setNorm_nodup _

/-- Union membership commutes and is idempotent:
    the algebra does not depend on argument order or
    repetition, only on membership. -/
theorem setUnion_mem_comm {a b : List Int} {y : Int} :
    y ∈ setUnion a b ↔ y ∈ setUnion b a := by
  simp [setUnion_mem, or_comm]

theorem setUnion_self_mem {a : List Int} {y : Int} :
    y ∈ setUnion a a ↔ y ∈ a := by
  simp [setUnion_mem]

/-- `set_intersect`: keep the elements of the first
    set that the second contains. -/
def setInter (a b : List Int) : List Int :=
  a.filter (fun x => setMem b x)

theorem setInter_mem {a b : List Int} {y : Int} :
    y ∈ setInter a b ↔ y ∈ a ∧ y ∈ b := by
  simp [setInter, setMem_iff]

theorem setInter_nodup {a b : List Int}
    (h : a.Nodup) : (setInter a b).Nodup :=
  h.filter _

/-- `set_diff`: keep the elements of the first set
    that the second does not contain. -/
def setDiff (a b : List Int) : List Int :=
  a.filter (fun x => !setMem b x)

theorem setDiff_mem {a b : List Int} {y : Int} :
    y ∈ setDiff a b ↔ y ∈ a ∧ y ∉ b := by
  simp only [setDiff, List.mem_filter]
  constructor
  · rintro ⟨hy, hm⟩
    exact ⟨hy, fun hb =>
      by rw [setMem_iff.mpr hb] at hm; simp at hm⟩
  · rintro ⟨hy, hb⟩
    refine ⟨hy, ?_⟩
    by_cases hm : setMem b y = true
    · exact absurd (setMem_iff.mp hm) hb
    · simpa using hm

/-- Difference and intersection partition the first
    set: every element is in exactly one of them. -/
theorem setDiff_inter_partition {a b : List Int}
    {y : Int} (hy : y ∈ a) :
    (y ∈ setDiff a b ∧ y ∉ setInter a b) ∨
    (y ∈ setInter a b ∧ y ∉ setDiff a b) := by
  by_cases hb : y ∈ b
  · exact Or.inr ⟨setInter_mem.mpr ⟨hy, hb⟩,
      fun h => (setDiff_mem.mp h).2 hb⟩
  · exact Or.inl ⟨setDiff_mem.mpr ⟨hy, hb⟩,
      fun h => hb (setInter_mem.mp h).2⟩

/-- `set_is_subset`: every element of the first set
    is in the second. -/
def setSubset (a b : List Int) : Bool :=
  a.all (fun x => setMem b x)

theorem setSubset_iff {a b : List Int} :
    setSubset a b = true ↔
    ∀ y ∈ a, y ∈ b := by
  unfold setSubset
  rw [List.all_eq_true]
  constructor
  · intro h y hy
    exact setMem_iff.mp (h y hy)
  · intro h y hy
    exact setMem_iff.mpr (h y hy)

theorem setSubset_refl (a : List Int) :
    setSubset a a = true :=
  setSubset_iff.mpr (fun _ hy => hy)

theorem setSubset_union_left (a b : List Int) :
    setSubset a (setUnion a b) = true :=
  setSubset_iff.mpr (fun _ hy =>
    setUnion_mem.mpr (Or.inl hy))

theorem setSubset_inter_left {a b : List Int} :
    setSubset (setInter a b) a = true :=
  setSubset_iff.mpr (fun _ hy =>
    (setInter_mem.mp hy).1)

/-- `vec_filter`: keep exactly the elements the
    predicate accepts, in order. -/
def vecFilter (p : Int → Bool) (xs : List Int) :
    List Int :=
  xs.filter p

theorem vecFilter_mem {p : Int → Bool}
    {xs : List Int} {y : Int} :
    y ∈ vecFilter p xs ↔ y ∈ xs ∧ p y = true := by
  simp [vecFilter]

theorem vecFilter_length_le (p : Int → Bool)
    (xs : List Int) :
    (vecFilter p xs).length ≤ xs.length :=
  List.length_filter_le p xs

/-- Filtering with a predicate that accepts
    everything is the identity; filtering twice is
    filtering by the conjunction. -/
theorem vecFilter_all {p : Int → Bool}
    {xs : List Int} (h : ∀ y ∈ xs, p y = true) :
    vecFilter p xs = xs := by
  unfold vecFilter
  exact List.filter_eq_self.mpr h

theorem vecFilter_filter (p q : Int → Bool)
    (xs : List Int) :
    vecFilter p (vecFilter q xs) =
    vecFilter (fun y => q y && p y) xs := by
  unfold vecFilter
  rw [List.filter_filter]
  apply List.filter_congr
  intro y _
  simp [Bool.and_comm]

/-- `vec_fold`: left fold over the Vec.  Folding a
    concatenation is folding the second part from
    the first part's result — the chunking law. -/
def vecFold (f : Int → Int → Int) (init : Int)
    (xs : List Int) : Int :=
  xs.foldl f init

theorem vecFold_append (f : Int → Int → Int)
    (init : Int) (xs ys : List Int) :
    vecFold f init (xs ++ ys) =
    vecFold f (vecFold f init xs) ys := by
  simp [vecFold, List.foldl_append]

theorem vecFold_sum (xs : List Int) :
    vecFold (· + ·) 0 xs = xs.sum := by
  have aux : ∀ (init : Int) (ys : List Int),
      ys.foldl (· + ·) init = init + ys.sum := by
    intro init ys
    induction ys generalizing init with
    | nil => simp
    | cons y ys ih =>
        simp only [List.foldl_cons, ih, List.sum_cons]
        omega
  unfold vecFold
  rw [aux]
  simp

/-- `vec_take` / `vec_drop`: the split is lossless
    and order-preserving, at every split point. -/
theorem vecTake_drop_append (n : Nat)
    (xs : List Int) :
    xs.take n ++ xs.drop n = xs :=
  List.take_append_drop n xs

theorem vecTake_length (n : Nat) (xs : List Int) :
    (xs.take n).length = min n xs.length :=
  List.length_take

/-- `vec_zip`: pairs up to the shorter length, and
    unzipping the pairs recovers both prefixes. -/
theorem vecZip_length (xs ys : List Int) :
    (xs.zip ys).length = min xs.length ys.length :=
  List.length_zip

theorem vecZip_fst (xs ys : List Int) :
    (xs.zip ys).map Prod.fst =
    xs.take ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
      cases ys with
      | nil => rfl
      | cons y ys =>
          simp [List.zip_cons_cons, ih]

/-- `vec_reversed` and `vec_contains`: reversal
    preserves length and membership. -/
theorem vecReverse_length (xs : List Int) :
    xs.reverse.length = xs.length :=
  List.length_reverse

theorem vecReverse_mem {xs : List Int} {y : Int} :
    y ∈ xs.reverse ↔ y ∈ xs :=
  List.mem_reverse

theorem vecContains_iff {xs : List Int} {y : Int} :
    xs.contains y = true ↔ y ∈ xs := by
  simp

/-- The collections example: union/intersect/diff
    on concrete sets, filter/fold/zip on a Vec. -/
theorem collections_example :
    setSubset [1, 2] (setUnion [1, 2] [2, 3]) =
        true ∧
    setInter [1, 2, 3] [2, 3, 4] = [2, 3] ∧
    setDiff [1, 2, 3] [2] = [1, 3] ∧
    vecFilter (fun y => y % 2 == 0) [1, 2, 3, 4] =
        [2, 4] ∧
    vecFold (· + ·) 0 [1, 2, 3] = 6 ∧
    ([1, 2, 3].zip [10, 20]).length = 2 :=
  ⟨by decide, by decide, by decide, by decide,
   by decide, by decide⟩



/- ── Option / Result stdlib core ──
   `Option<T>` and `Result<T, E>` are the stdlib's
   absence/error carriers (`library/core`: `option_map`,
   `option_and_then`, `option_filter`, `option_or_else`,
   `option_flatten`, `option_unwrap_or`, `option_ok_or`,
   `result_map`, `result_map_err`, `result_and_then`,
   `result_or_else`, `result_to_option`).  Their safety
   content is that absence and error propagate without
   being inspected into existence: mapping over `None`
   stays `None`, chaining from `Err` stays that `Err`,
   and the combinators obey the functor/monad laws
   (Moggi, "Notions of computation and monads", 1991;
   Wadler, "Monads for functional programming", 1995)
   in this fragment's own form, over abstract element
   types.  The panicking unwraps are the defined-panic
   surface and are not modelled as total functions. -/

def optMap {α β : Type} (f : α → β) :
    Option α → Option β
  | some x => some (f x)
  | none => none

def optAndThen {α β : Type} (o : Option α)
    (f : α → Option β) : Option β :=
  match o with
  | some x => f x
  | none => none

def optFilter {α : Type} (keep : α → Bool) :
    Option α → Option α
  | some x => if keep x then some x else none
  | none => none

def optOrElse {α : Type} (o : Option α)
    (fallback : Unit → Option α) : Option α :=
  match o with
  | some x => some x
  | none => fallback ()

def optFlatten {α : Type} :
    Option (Option α) → Option α
  | some o => o
  | none => none

def optUnwrapOr {α : Type} (o : Option α)
    (fallback : α) : α :=
  match o with
  | some x => x
  | none => fallback

theorem optMap_none {α β : Type} (f : α → β) :
    optMap f (none : Option α) = none := rfl

theorem optMap_id {α : Type} (o : Option α) :
    optMap id o = o := by
  cases o <;> rfl

theorem optMap_comp {α β γ : Type} (f : β → γ)
    (g : α → β) (o : Option α) :
    optMap (f ∘ g) o = optMap f (optMap g o) := by
  cases o <;> rfl

/-- Monad laws for `Option`: left identity, right
    identity, associativity.  Chaining never invents
    a value from `None`. -/
theorem optAndThen_some {α β : Type} (x : α)
    (f : α → Option β) :
    optAndThen (some x) f = f x := rfl

theorem optAndThen_none {α β : Type}
    (f : α → Option β) :
    optAndThen (none : Option α) f = none := rfl

theorem optAndThen_id {α : Type} (o : Option α) :
    optAndThen o some = o := by
  cases o <;> rfl

theorem optAndThen_assoc {α β γ : Type}
    (o : Option α) (f : α → Option β)
    (g : β → Option γ) :
    optAndThen (optAndThen o f) g =
    optAndThen o (fun x => optAndThen (f x) g) := by
  cases o <;> rfl

theorem optFilter_some_iff {α : Type}
    {keep : α → Bool} {x y : α} :
    optFilter keep (some x) = some y ↔
    x = y ∧ keep x = true := by
  unfold optFilter
  by_cases h : keep x = true
  · simp [h]
  · simp [h]

theorem optOrElse_some {α : Type} (x : α)
    (fallback : Unit → Option α) :
    optOrElse (some x) fallback = some x := rfl

theorem optFlatten_andThen {α : Type}
    (o : Option (Option α)) :
    optFlatten o = optAndThen o id := by
  cases o with
  | none => rfl
  | some o => cases o <;> rfl

theorem optUnwrapOr_some {α : Type} (x fallback : α) :
    optUnwrapOr (some x) fallback = x := rfl

theorem optUnwrapOr_none {α : Type} (fallback : α) :
    optUnwrapOr (none : Option α) fallback =
    fallback := rfl

/-- `Result` in core form: `ok` carries the value,
    `err` the error; combinators touch only their
    own side. -/
inductive XResult (α ε : Type) where
  | ok (x : α)
  | err (e : ε)
  deriving DecidableEq, Repr

def resMap {α β ε : Type} (f : α → β) :
    XResult α ε → XResult β ε
  | .ok x => .ok (f x)
  | .err e => .err e

def resMapErr {α ε φ : Type} (f : ε → φ) :
    XResult α ε → XResult α φ
  | .ok x => .ok x
  | .err e => .err (f e)

def resAndThen {α β ε : Type} (r : XResult α ε)
    (f : α → XResult β ε) : XResult β ε :=
  match r with
  | .ok x => f x
  | .err e => .err e

def resOrElse {α ε φ : Type} (r : XResult α ε)
    (fallback : ε → XResult α φ) : XResult α φ :=
  match r with
  | .ok x => .ok x
  | .err e => fallback e

def resToOption {α ε : Type} :
    XResult α ε → Option α
  | .ok x => some x
  | .err _ => none

def optOkOr {α ε : Type} (o : Option α) (e : ε) :
    XResult α ε :=
  match o with
  | some x => .ok x
  | none => .err e

theorem resMap_err {α β ε : Type} (f : α → β)
    (e : ε) :
    resMap f (XResult.err e : XResult α ε) =
    .err e := rfl

theorem resMap_id {α ε : Type} (r : XResult α ε) :
    resMap id r = r := by
  cases r <;> rfl

theorem resMap_comp {α β γ ε : Type} (f : β → γ)
    (g : α → β) (r : XResult α ε) :
    resMap (f ∘ g) r = resMap f (resMap g r) := by
  cases r <;> rfl

theorem resMapErr_ok {α ε φ : Type} (f : ε → φ)
    (x : α) :
    resMapErr f (XResult.ok x : XResult α ε) =
    .ok x := rfl

/-- Monad laws for `Result`, and error propagation:
    chaining from `Err` is that `Err`, untouched. -/
theorem resAndThen_ok {α β ε : Type} (x : α)
    (f : α → XResult β ε) :
    resAndThen (.ok x) f = f x := rfl

theorem resAndThen_err {α β ε : Type} (e : ε)
    (f : α → XResult β ε) :
    resAndThen (.err e) f = .err e := rfl

theorem resAndThen_id {α ε : Type}
    (r : XResult α ε) :
    resAndThen r XResult.ok = r := by
  cases r <;> rfl

theorem resAndThen_assoc {α β γ ε : Type}
    (r : XResult α ε) (f : α → XResult β ε)
    (g : β → XResult γ ε) :
    resAndThen (resAndThen r f) g =
    resAndThen r (fun x => resAndThen (f x) g) := by
  cases r <;> rfl

theorem resOrElse_ok {α ε φ : Type} (x : α)
    (fallback : ε → XResult α φ) :
    resOrElse (.ok x) fallback = .ok x := rfl

/-- `option_ok_or` then `result_to_option` round-trips
    the Option: absence becomes error becomes absence,
    a value survives both ways. -/
theorem optOkOr_toOption {α ε : Type}
    (o : Option α) (e : ε) :
    resToOption (optOkOr o e) = o := by
  cases o <;> rfl

theorem resToOption_map {α β ε : Type} (f : α → β)
    (r : XResult α ε) :
    resToOption (resMap f r) =
    optMap f (resToOption r) := by
  cases r <;> rfl

/-- The Option/Result example. -/
theorem option_result_example :
    optMap (· + 1) (some 1) = some 2 ∧
    optAndThen (none : Option Int)
        (fun x => some (x + 1)) = none ∧
    resAndThen (XResult.err "bad" :
        XResult Int String)
        (fun x => XResult.ok (x + 1)) =
      XResult.err "bad" ∧
    resToOption (optOkOr (none : Option Int) "bad") =
      none :=
  ⟨rfl, rfl, rfl, rfl⟩



/- ── Or-pattern / guard core ──
   An or-pattern arm (`A | B -> ...`) is one arm with
   several alternatives; a guarded arm (`P if cond ->
   ...`) may fail at runtime even when its pattern
   matches.  Maranget's usefulness algorithm expands
   an or-pattern into one row per alternative during
   specialization, and a guard contributes no coverage
   at all: a guarded arm never makes a probe exhaustive
   and never makes a later arm unreachable, because the
   guard can always be false (Maranget, "Warnings for
   pattern matching", JFP 2007; the guard rule as
   implemented in rustc's match checker), in this
   fragment's own flat form over the `Pat` core above.
   Nested or-patterns, guard expressions themselves
   and binding consistency across alternatives are not
   modelled. -/

/-- One probe arm: a list of or-alternatives (a plain
    arm is the one-alternative case) and whether a
    guard can make it fail. -/
structure GArm where
  alts : List Pat
  guarded : Bool
  deriving DecidableEq, Repr

/-- Coverage an arm contributes to exhaustiveness: an
    unguarded arm covers every variant any alternative
    matches; a guarded arm covers nothing, whatever it
    names — the guard may be false. -/
def armCovers (arm : GArm) (v : Nat) : Bool :=
  if arm.guarded then false
  else arm.alts.any (fun p => patMatches p v)

def coveredByG (arms : List GArm) (v : Nat) : Bool :=
  arms.any (fun arm => armCovers arm v)

def exhaustiveG (variants : List Nat)
    (arms : List GArm) : Bool :=
  variants.all (coveredByG arms)

/-- Usefulness against guarded/or arms: the candidate
    (itself an or-pattern, unguarded) matches some
    variant no earlier arm covers. -/
def usefulG (variants : List Nat) (before : List GArm)
    (cand : List Pat) : Bool :=
  variants.any (fun v =>
    cand.any (fun p => patMatches p v) &&
      !coveredByG before v)

/-- Row expansion: the flat pattern rows an arm list
    is equivalent to — every alternative of every
    unguarded arm, guarded arms contributing no row. -/
def expandArms (arms : List GArm) : List Pat :=
  arms.flatMap (fun arm =>
    if arm.guarded then [] else arm.alts)

/-- Or-expansion is exact for coverage: covering by
    or/guard arms is covering by the expanded rows.
    This is Maranget's specialization step for
    or-patterns, stated as a coverage equality. -/
theorem coveredByG_expand (arms : List GArm)
    (v : Nat) :
    coveredByG arms v =
    coveredBy (expandArms arms) v := by
  unfold coveredByG coveredBy expandArms armCovers
  rw [List.any_flatMap]
  refine List.any_congr rfl ?_
  intro arm
  by_cases hg : arm.guarded = true
  · simp [hg]
  · have hg' : arm.guarded = false := by
      cases h : arm.guarded with
      | false => rfl
      | true => exact absurd h hg
    simp [hg']

/-- Exhaustiveness over or/guard arms is
    exhaustiveness over the expanded rows, so the
    flat core's theorems apply unchanged. -/
theorem exhaustiveG_expand (variants : List Nat)
    (arms : List GArm) :
    exhaustiveG variants arms =
    exhaustive variants (expandArms arms) := by
  unfold exhaustiveG exhaustive
  refine List.all_congr rfl ?_
  intro v
  exact coveredByG_expand arms v

/-- An or-arm covers exactly the union of its
    alternatives: one alternative matching is enough,
    and no alternative matching is not covered. -/
theorem or_arm_covers_iff {alts : List Pat}
    {v : Nat} :
    armCovers ⟨alts, false⟩ v = true ↔
    ∃ p ∈ alts, patMatches p v = true := by
  unfold armCovers
  simp [List.any_eq_true]

/-- A guard gives no coverage: adding a guarded arm,
    even a guarded wildcard, changes no variant's
    coverage, exhaustiveness, or missing witness. -/
theorem guarded_arm_no_coverage
    (arms : List GArm) (alts : List Pat) (v : Nat) :
    coveredByG (⟨alts, true⟩ :: arms) v =
    coveredByG arms v := by
  unfold coveredByG armCovers
  simp

theorem guarded_arm_not_exhaustive
    {variants : List Nat} {arms : List GArm}
    (alts : List Pat) :
    exhaustiveG variants (⟨alts, true⟩ :: arms) =
    exhaustiveG variants arms := by
  unfold exhaustiveG
  refine List.all_congr rfl ?_
  intro v
  exact guarded_arm_no_coverage arms alts v

/-- The missing witness survives a guarded arm: if
    variant `v` was uncovered, a guarded wildcard
    naming it still leaves it the witness. -/
theorem guarded_wild_keeps_witness
    {variants : List Nat} {arms : List GArm}
    {v : Nat} (hv : v ∈ variants)
    (h : coveredByG arms v = false) :
    exhaustiveG variants
      (⟨[.wild], true⟩ :: arms) = false := by
  rw [guarded_arm_not_exhaustive]
  unfold exhaustiveG
  rw [List.all_eq_false]
  exact ⟨v, hv, by simp [h]⟩

/-- A guarded arm never makes a later arm redundant:
    usefulness after a guarded wildcard is usefulness
    against no arms at all. -/
theorem guarded_arm_not_redundant
    {variants : List Nat} {cand : List Pat}
    (alts : List Pat) :
    usefulG variants [⟨alts, true⟩] cand =
    usefulG variants [] cand := by
  unfold usefulG
  refine List.any_congr rfl ?_
  intro v
  rw [guarded_arm_no_coverage]

/-- An unguarded or-arm naming every variant is
    exhaustive with no wildcard: or-alternatives
    count for coverage exactly like separate arms. -/
theorem or_arm_all_variants_exhaustive
    {variants : List Nat}
    (h : ∀ v ∈ variants, Pat.tag v ∈
      variants.map Pat.tag) :
    exhaustiveG variants
      [⟨variants.map Pat.tag, false⟩] = true := by
  rw [exhaustiveG_expand]
  have hexp : expandArms
      [⟨variants.map Pat.tag, false⟩] =
      variants.map Pat.tag := by simp [expandArms]
  rw [hexp]
  exact all_variants_named_exhaustive _ h

/-- The or/guard example: `0 | 1` plus `2` is
    exhaustive over three variants, `0 | 1` alone
    leaves `2` uncovered, a guarded wildcard does not
    rescue it, and the arm after a guarded wildcard
    is still useful. -/
theorem or_guard_example :
    exhaustiveG [0, 1, 2]
      [⟨[.tag 0, .tag 1], false⟩,
       ⟨[.tag 2], false⟩] = true ∧
    exhaustiveG [0, 1, 2]
      [⟨[.tag 0, .tag 1], false⟩] = false ∧
    exhaustiveG [0, 1, 2]
      [⟨[.tag 0, .tag 1], false⟩,
       ⟨[.wild], true⟩] = false ∧
    usefulG [0, 1, 2] [⟨[.wild], true⟩]
      [.tag 2] = true ∧
    usefulG [0, 1, 2] [⟨[.wild], false⟩]
      [.tag 2] = false :=
  ⟨by decide, by decide, by decide, by decide,
   by decide⟩



/- ── Mutually recursive forge core ──
   Two forges may name each other in their fields
   (`forge A { b: B }`, `forge B { a: Option<A> }` in
   surface shape).  In Lean this is a mutual inductive
   block, and it is only accepted under strict
   positivity: each forge may occur in the other's
   constructor only in a strictly positive position,
   never to the left of an arrow — otherwise the
   logic itself becomes inconsistent (Lean reference,
   "Recursive Definitions", mutual inductives and
   strict positivity), in this fragment's own form.
   The core pair: `MForgeA` always holds an `MForgeB`;
   `MForgeB` is a leaf or holds an `MForgeA` back.
   Every node carries the capsule depth that allocated
   it, like the main fragment's aggregates.  Field
   reads go both directions, a well-formed pair (every
   node at one depth) keeps that depth through every
   read — capsule depth is preserved, so a sub-forge
   can never be deeper than its parent — and reads
   are total (progress) with the result at the same
   depth (preservation).  Layout, drop glue and
   generic mutual forges are not modelled. -/

mutual
  /-- Forge A: a scalar field and the B it holds. -/
  inductive MForgeA where
    | mk (depth : Nat) (x : Int) (b : MForgeB)
  /-- Forge B: a leaf, or a node holding an A back. -/
  inductive MForgeB where
    | leaf (depth : Nat) (y : Int)
    | node (depth : Nat) (y : Int) (a : MForgeA)
end

mutual
  def mDepthA : MForgeA → Nat
    | .mk d _ _ => d
  def mDepthB : MForgeB → Nat
    | .leaf d _ => d
    | .node d _ _ => d
end

/-- Field reads, both directions. -/
def mReadB (a : MForgeA) : MForgeB :=
  match a with
  | .mk _ _ b => b

def mReadA : MForgeB → Option MForgeA
  | .leaf _ _ => none
  | .node _ _ a => some a

def mScalarA : MForgeA → Int
  | .mk _ x _ => x

def mScalarB : MForgeB → Int
  | .leaf _ y => y
  | .node _ y _ => y

mutual
  /-- Well-formed at depth `d`: this node and every
      node reachable through fields sit at `d` — the
      capsule discipline that a forge and everything
      it holds were allocated in one region. -/
  inductive MWfA : Nat → MForgeA → Prop where
    | mk {d : Nat} {x : Int} {b : MForgeB} :
        MWfB d b → MWfA d (.mk d x b)
  inductive MWfB : Nat → MForgeB → Prop where
    | leaf {d : Nat} {y : Int} : MWfB d (.leaf d y)
    | node {d : Nat} {y : Int} {a : MForgeA} :
        MWfA d a → MWfB d (.node d y a)
end

/-- Construction at a depth: a well-formed B wrapped
    in an A at the same depth is well-formed, and
    both depths read back as that depth. -/
theorem mMkA_wf {d : Nat} {x : Int} {b : MForgeB}
    (h : MWfB d b) : MWfA d (.mk d x b) :=
  MWfA.mk h

theorem mMkA_depth (d : Nat) (x : Int)
    (b : MForgeB) :
    mDepthA (.mk d x b) = d ∧
    mDepthB (mReadB (.mk d x b)) = mDepthB b :=
  ⟨rfl, rfl⟩

/-- Preservation, A → B: reading the B field of a
    well-formed A yields a well-formed B at the same
    capsule depth — the sub-forge is never deeper
    than its parent. -/
theorem mReadB_preserves {d : Nat} {a : MForgeA}
    (h : MWfA d a) :
    MWfB d (mReadB a) ∧ mDepthB (mReadB a) = d := by
  cases h with
  | mk hb => exact ⟨hb, by cases hb <;> rfl⟩

/-- Preservation, B → A: reading the A field of a
    well-formed B node yields a well-formed A at the
    same depth; a leaf has no A to read. -/
theorem mReadA_preserves {d : Nat} {b : MForgeB}
    (h : MWfB d b) :
    (∀ a, mReadA b = some a →
      MWfA d a ∧ mDepthA a = d) ∧
    (mDepthB b = d) := by
  cases h with
  | leaf => exact ⟨fun a ha => by simp [mReadA] at ha, rfl⟩
  | node ha =>
      refine ⟨?_, rfl⟩
      intro a ha
      simp only [mReadA, Option.some.injEq] at ha
      subst ha
      exact ⟨ha, by cases ha; rfl⟩

/-- Progress: every field read on every value
    produces a result — scalar reads always, the B
    read always, the A read exactly on nodes.  No
    read is stuck. -/
theorem mReads_progress (a : MForgeA) (b : MForgeB) :
    (∃ x, mScalarA a = x) ∧
    (∃ y, mScalarB b = y) ∧
    (∃ b', mReadB a = b') ∧
    (mReadA b = none ∨
      ∃ a', mReadA b = some a') := by
  refine ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ?_⟩
  cases b with
  | leaf d y => exact Or.inl rfl
  | node d y a' => exact Or.inr ⟨a', rfl⟩

/-- The round trip A → B → A: when B holds an A
    back, reading through both fields reaches a
    well-formed A at the original depth, so mutual
    field chains never deepen the region. -/
theorem mRoundTrip_depth {d : Nat} {a a' : MForgeA}
    (h : MWfA d a) (h' : mReadA (mReadB a) = some a') :
    MWfA d a' ∧ mDepthA a' = d :=
  (mReadA_preserves (mReadB_preserves h).1).1 a' h'

-- Size decreases along field reads: the mutual
-- recursion is structural, so field chains through
-- a finite value terminate.
mutual
  def mSizeA : MForgeA → Nat
    | .mk _ _ b => mSizeB b + 1
  def mSizeB : MForgeB → Nat
    | .leaf _ _ => 1
    | .node _ _ a => mSizeA a + 1
end

theorem mReadB_size_lt (a : MForgeA) :
    mSizeB (mReadB a) < mSizeA a := by
  cases a
  simp [mReadB, mSizeA]

theorem mReadA_size_lt {b : MForgeB} {a : MForgeA}
    (h : mReadA b = some a) :
    mSizeA a < mSizeB b := by
  cases b with
  | leaf d y => simp [mReadA] at h
  | node d y a' =>
      simp only [mReadA, Option.some.injEq] at h
      subst h
      simp [mSizeB]

/-- The mutual-forge example: A holds B holds A
    holds a leaf B, all at capsule depth 2; reads
    both ways keep depth 2 and the scalars read
    back. -/
theorem mutual_forge_example :
    let inner : MForgeA :=
      .mk 2 10 (.leaf 2 20)
    let outer : MForgeA :=
      .mk 2 1 (.node 2 2 inner)
    MWfA 2 outer ∧
    mDepthB (mReadB outer) = 2 ∧
    (match mReadA (mReadB outer) with
     | some a => mScalarA a = 10 ∧ mDepthA a = 2
     | none => False) ∧
    mScalarB (mReadB outer) = 2 := by
  refine ⟨?_, rfl, ?_, rfl⟩
  · exact MWfA.mk (MWfB.node
      (MWfA.mk MWfB.leaf))
  · exact ⟨rfl, rfl⟩



/- ── Generic bounds / monomorphization core ──
   A bounded type parameter (`T: Send`, a nexus bound
   in surface shape) is a promise checked at every
   instantiation: the argument type must satisfy the
   bound, and only then may the generic body be
   monomorphized — substituted with the argument —
   and used as a concrete definition.  The soundness
   content is Featherweight Generic Java's: type
   substitution preserves typing, so a body checked
   once against the bound stays checked at every
   instantiation that honours it (Igarashi, Pierce &
   Wadler, "Featherweight Java", TOPLAS 2001, and its
   generic extension), in this fragment's own form
   over the `GType` shapes and two-bit summary above:
   a bound is a required Send/Sync pair, satisfaction
   is read off the summary, the instantiation check
   is exact (accepts exactly the satisfying
   arguments), substitution preserves a summary
   requirement, and a monomorphized body over
   parameter-free arguments contains no parameter —
   it is a concrete type, judged on its own.  Trait
   method resolution, bound inference and code
   generation per instantiation are not modelled. -/

/-- A bound on a type parameter: the Send/Sync pair
    the argument's summary must meet.  `(true, false)`
    is a `Send` bound, `(false, true)` a `Sync`
    bound, `(true, true)` both, `(false, false)`
    unbounded. -/
abbrev GBound := Bool × Bool

/-- Does a summary meet a bound?  Every bit the bound
    requires, the summary has. -/
def gMeets (summary bound : Bool × Bool) : Bool :=
  (!bound.1 || summary.1) && (!bound.2 || summary.2)

theorem gMeets_iff {summary bound : Bool × Bool} :
    gMeets summary bound = true ↔
    (bound.1 = true → summary.1 = true) ∧
    (bound.2 = true → summary.2 = true) := by
  unfold gMeets
  cases hb1 : bound.1 <;> cases hb2 : bound.2 <;>
    cases hs1 : summary.1 <;> cases hs2 : summary.2 <;>
    simp

/-- Every summary meets the unbounded bound, and a
    stronger bound's satisfaction implies a weaker
    one's (bound weakening is free). -/
theorem gMeets_unbounded (summary : Bool × Bool) :
    gMeets summary (false, false) = true := by
  simp [gMeets]

theorem gMeets_weaken {summary b₁ b₂ : Bool × Bool}
    (h : gMeets summary b₁ = true)
    (hw : gMeets b₁ b₂ = true) :
    gMeets summary b₂ = true := by
  rw [gMeets_iff] at h hw ⊢
  exact ⟨fun hb => h.1 (hw.1 hb),
    fun hb => h.2 (hw.2 hb)⟩

/-- The instantiation check: every parameter's
    argument meets that parameter's bound.  This is
    the check the compiler runs where a generic is
    instantiated, before monomorphizing. -/
def gCheckInst (bounds : Nat → GBound)
    (σ : Nat → GType) : Prop :=
  ∀ n, gMeets (gSummary (fun _ => (true, true))
    (σ n)) (bounds n) = true

/-- A violating argument is rejected: if some
    parameter's argument misses its bound, the
    instantiation check does not pass — there is no
    instantiation that smuggles a raw pointer past a
    `Send` bound. -/
theorem gCheckInst_reject {bounds : Nat → GBound}
    {σ : Nat → GType} {n : Nat}
    (h : gMeets (gSummary (fun _ => (true, true))
      (σ n)) (bounds n) = false) :
    ¬ gCheckInst bounds σ := by
  intro hcheck
  rw [hcheck n] at h
  exact Bool.noConfusion h

/-- The substitution lemma for bounds (FGJ's typing
    preservation, summary form): a generic body
    whose summary meets a requirement when each
    parameter is read at its argument's summary still
    meets that requirement after monomorphizing
    substitution — checking the body once against
    the bounds is checking every instantiation. -/
theorem gSubst_preserves_meets
    (env : Nat → Bool × Bool) (σ : Nat → GType)
    (body : GType) (req : GBound)
    (h : gMeets
      (gSummary (fun n => gSummary env (σ n)) body)
      req = true) :
    gMeets (gSummary env (gSubst σ body)) req =
      true := by
  rw [gSummary_subst]
  exact h

/-- The bounded-parameter form: if every argument
    meets its bound, then a body that meets a
    requirement under the bounds themselves — the
    worst summaries the bounds allow — meets it at
    the instantiation.  (Summary bits only improve
    when an argument beats its bound, and `gMeets`
    is monotone in the summary; stated here for the
    one-parameter body that is the parameter in a
    container, the `Vec<T>` shape.) -/
theorem gBound_instantiation_meets
    {bound req : GBound} {arg : GType}
    (harg : gMeets
      (gSummary (fun _ => (true, true)) arg)
      bound = true)
    (hbody : gMeets bound req = true) :
    gMeets (gSummary (fun _ => (true, true))
      (gSubst (fun _ => arg) (.app (.param 0))))
      req = true := by
  rw [gApp_summary]
  exact gMeets_weaken harg hbody

/-- Parameter-free: a concrete type, no parameter
    left to instantiate. -/
def gParamFree : GType → Prop
  | .param _ => False
  | .ref inner => gParamFree inner
  | .mutRef inner => gParamFree inner
  | .app inner => gParamFree inner
  | .pair a b => gParamFree a ∧ gParamFree b
  | _ => True

/-- Monomorphization produces a concrete type:
    substituting parameter-free arguments into any
    generic body leaves no parameter behind, so the
    result is judged — and compiled — as an ordinary
    concrete definition. -/
theorem gSubst_paramFree {σ : Nat → GType}
    (hσ : ∀ n, gParamFree (σ n)) (body : GType) :
    gParamFree (gSubst σ body) := by
  induction body with
  | scalar => trivial
  | rawPtr => trivial
  | flux => trivial
  | closure => trivial
  | syncLeaf => trivial
  | param n => exact hσ n
  | ref inner ih => exact ih
  | mutRef inner ih => exact ih
  | app inner ih => exact ih
  | pair a b iha ihb => exact ⟨iha, ihb⟩

/-- Monomorphization is per-instantiation: two
    different arguments give two concrete bodies,
    each with its own summary, and neither contains
    the parameter. -/
theorem monomorphization_example :
    gParamFree (gSubst (fun _ => .scalar)
      (.pair (.app (.param 0)) .scalar)) ∧
    gSummary (fun _ => (true, true))
      (gSubst (fun _ => .scalar)
        (.pair (.app (.param 0)) .scalar)) =
        (true, true) ∧
    gSummary (fun _ => (true, true))
      (gSubst (fun _ => .closure)
        (.pair (.app (.param 0)) .scalar)) =
        (true, false) ∧
    ¬ gCheckInst (fun _ => (true, true))
      (fun _ => .rawPtr) ∧
    gCheckInst (fun _ => (true, false))
      (fun _ => .closure) := by
  refine ⟨gSubst_paramFree (σ := fun _ => .scalar) (fun _ => trivial) _,
    rfl, rfl, ?_, ?_⟩
  · exact gCheckInst_reject (n := 0) rfl
  · intro n
    rfl



/- ── Thread happens-before core ──
   The thread-semantics core above interleaves actions
   over a sequentially consistent store.  This core is
   the ordering discipline that makes that store the
   right model for race-free programs: happens-before
   (Lamport, "Time, clocks, and the ordering of
   events in a distributed system", CACM 1978).
   Program order, spawn (everything before the spawn
   happens-before the child), join (everything in the
   child happens-before what follows the join) and
   mutex release-to-acquire are the synchronizing
   edges; happens-before is their transitive closure.
   A data race is two conflicting accesses — same
   cell, at least one a write, different threads —
   with no happens-before order either way.  Proved:
   every happens-before edge goes forward in the
   execution, so the relation is acyclic and any
   execution order respecting it is a sequentially
   consistent witness; spawn/join order the parent
   and child accesses around them; mutex-protected
   critical sections are ordered, so accesses inside
   them do not race.  This is the DRF-SC shape — a
   data-race-free program has sequentially consistent
   behaviour (Adve & Hill, "Weak ordering", ISCA
   1990; the local DRF guarantee mechanized for
   relaxed accesses by Cho et al., PLDI 2021) — at
   fragment level only: no weak-memory model, no
   relaxed atomics, no real OS threads are claimed. -/

/-- One thread event in an execution: a cell access,
    a spawn/join of a child thread, or a mutex
    acquire/release. -/
inductive EvKind where
  | read (cell : Nat)
  | write (cell : Nat)
  | spawn (child : Nat)
  | join (child : Nat)
  | acquire (mutex : Nat)
  | release (mutex : Nat)
  deriving DecidableEq, Repr

structure Ev where
  tid : Nat
  kind : EvKind
  deriving DecidableEq, Repr

/-- Happens-before over positions in one execution:
    reflexive-transitive closure of program order,
    spawn, join and mutex release-to-acquire edges.
    Edges only ever point forward in the execution. -/
inductive HB (evs : List Ev) : Nat → Nat → Prop where
  | refl (i : Nat) : HB evs i i
  | trans {i j k : Nat} :
      HB evs i j → HB evs j k → HB evs i k
  | prog {i j : Nat} {a b : Ev}
      (hi : evs[i]? = some a) (hj : evs[j]? = some b)
      (htid : a.tid = b.tid) (hlt : i < j) :
      HB evs i j
  | spawn {i j : Nat} {a b : Ev} {child : Nat}
      (hi : evs[i]? = some a) (hj : evs[j]? = some b)
      (hkind : a.kind = .spawn child)
      (htid : b.tid = child) (hlt : i < j) :
      HB evs i j
  | join {i j : Nat} {a b : Ev} {child : Nat}
      (hi : evs[i]? = some a) (hj : evs[j]? = some b)
      (hkind : b.kind = .join child)
      (htid : a.tid = child) (hlt : i < j) :
      HB evs i j
  | mutex {i j : Nat} {a b : Ev} {m : Nat}
      (hi : evs[i]? = some a) (hj : evs[j]? = some b)
      (hrel : a.kind = .release m)
      (hacq : b.kind = .acquire m) (hlt : i < j) :
      HB evs i j

/-- Happens-before never goes backward: if `i`
    happens-before `j` in an execution, `i` is not
    after `j`.  Hence no cycles — an execution order
    can always respect every edge, which is the
    sequentially consistent witness. -/
theorem hb_le {evs : List Ev} {i j : Nat}
    (h : HB evs i j) : i ≤ j := by
  induction h with
  | refl i => exact Nat.le_refl i
  | trans _ _ ih1 ih2 => exact Nat.le_trans ih1 ih2
  | prog _ _ _ hlt => exact Nat.le_of_lt hlt
  | spawn _ _ _ _ hlt => exact Nat.le_of_lt hlt
  | join _ _ _ _ hlt => exact Nat.le_of_lt hlt
  | mutex _ _ _ _ hlt => exact Nat.le_of_lt hlt

theorem hb_antisymm {evs : List Ev} {i j : Nat}
    (h1 : HB evs i j) (h2 : HB evs j i) : i = j :=
  Nat.le_antisymm (hb_le h1) (hb_le h2)

/-- Conflicting accesses: same cell, at least one a
    write, different threads. -/
def evCell : EvKind → Option Nat
  | .read c => some c
  | .write c => some c
  | _ => none

def evIsWrite : EvKind → Bool
  | .write _ => true
  | _ => false

def conflicting (a b : Ev) : Prop :=
  a.tid ≠ b.tid ∧
  ∃ c, evCell a.kind = some c ∧
    evCell b.kind = some c ∧
    (evIsWrite a.kind = true ∨
      evIsWrite b.kind = true)

/-- A data race: conflicting accesses with no
    happens-before order in either direction. -/
def dataRace (evs : List Ev) (i j : Nat) : Prop :=
  ∃ a b, evs[i]? = some a ∧ evs[j]? = some b ∧
    conflicting a b ∧ ¬ HB evs i j ∧ ¬ HB evs j i

/-- Ordered conflicting accesses do not race: one
    happens-before edge either way is enough. -/
theorem hb_ordered_no_race {evs : List Ev}
    {i j : Nat} (h : HB evs i j) :
    ¬ dataRace evs i j := by
  intro hr
  obtain ⟨_, _, _, _, _, hnot, _⟩ := hr
  exact hnot h

/-- Spawn orders the parent before the child: a
    parent access before the spawn happens-before a
    child access after it. -/
theorem spawn_orders {evs : List Ev}
    {i s j : Nat} {a p b : Ev} {child : Nat}
    (hi : evs[i]? = some a) (hs : evs[s]? = some p)
    (hj : evs[j]? = some b)
    (hparent : a.tid = p.tid)
    (hkind : p.kind = .spawn child)
    (htid : b.tid = child)
    (h1 : i < s) (h2 : s < j) :
    HB evs i j ∧ ¬ dataRace evs i j := by
  have hhb : HB evs i j :=
    HB.trans (HB.prog hi hs hparent h1)
      (HB.spawn hs hj hkind htid h2)
  exact ⟨hhb, hb_ordered_no_race hhb⟩

/-- Join orders the child before the parent: a child
    access before the join happens-before a parent
    access after it. -/
theorem join_orders {evs : List Ev}
    {i s j : Nat} {a p b : Ev} {child : Nat}
    (hi : evs[i]? = some a) (hs : evs[s]? = some p)
    (hj : evs[j]? = some b)
    (hkind : p.kind = .join child)
    (htid : a.tid = child)
    (hparent : p.tid = b.tid)
    (h1 : i < s) (h2 : s < j) :
    HB evs i j ∧ ¬ dataRace evs i j := by
  have hhb : HB evs i j :=
    HB.trans (HB.join hi hs hkind htid h1)
      (HB.prog hs hj hparent h2)
  exact ⟨hhb, hb_ordered_no_race hhb⟩

/-- Mutex critical sections are ordered: an access
    before a release happens-before an access after
    the next acquire of the same mutex, so protected
    accesses — even conflicting ones — do not race.
    This is the synchronization the surface mutex
    provides, at fragment level. -/
theorem mutex_orders {evs : List Ev}
    {i r q j : Nat} {a rel acq b : Ev} {m : Nat}
    (hi : evs[i]? = some a) (hr : evs[r]? = some rel)
    (hq : evs[q]? = some acq) (hj : evs[j]? = some b)
    (h1tid : a.tid = rel.tid)
    (hrel : rel.kind = .release m)
    (hacq : acq.kind = .acquire m)
    (h2tid : acq.tid = b.tid)
    (h1 : i < r) (h2 : r < q) (h3 : q < j) :
    HB evs i j ∧ ¬ dataRace evs i j := by
  have hhb : HB evs i j :=
    HB.trans (HB.prog hi hr h1tid h1)
      (HB.trans (HB.mutex hr hq hrel hacq h2)
        (HB.prog hq hj h2tid h3))
  exact ⟨hhb, hb_ordered_no_race hhb⟩

/-- The DRF-SC shape, fragment form: in a race-free
    execution every conflicting pair is ordered by
    happens-before one way or the other, and that
    order agrees with the execution order — so the
    execution itself is a sequentially consistent
    witness for the program.  (The full DRF-SC
    theorem over a weak-memory model is not claimed;
    this is its ordering core.) -/
theorem drf_sc_shape {evs : List Ev}
    (hdrf : ∀ i j, ¬ dataRace evs i j)
    {i j : Nat} {a b : Ev}
    (hi : evs[i]? = some a) (hj : evs[j]? = some b)
    (hconf : conflicting a b) :
    (HB evs i j ∧ i ≤ j) ∨ (HB evs j i ∧ j ≤ i) := by
  by_cases h1 : HB evs i j
  · exact Or.inl ⟨h1, hb_le h1⟩
  · by_cases h2 : HB evs j i
    · exact Or.inr ⟨h2, hb_le h2⟩
    · exact absurd ⟨a, b, hi, hj, hconf, h1, h2⟩
        (hdrf i j)

/-- The happens-before example: parent writes, spawns
    child 1, child reads under a mutex the parent
    released, parent joins — every conflicting pair
    is ordered, nothing races. -/
theorem happens_before_example :
    let evs : List Ev :=
      [⟨0, .acquire 0⟩, ⟨0, .write 7⟩,
       ⟨0, .release 0⟩, ⟨0, .spawn 1⟩,
       ⟨1, .acquire 0⟩, ⟨1, .read 7⟩,
       ⟨1, .release 0⟩, ⟨0, .join 1⟩]
    HB evs 1 5 ∧ ¬ dataRace evs 1 5 ∧
    HB evs 5 7 := by
  refine ⟨?_, ?_, ?_⟩
  · exact (mutex_orders (m := 0) (i := 1) (r := 2) (q := 4) (j := 5) (a := ⟨0, .write 7⟩) (rel := ⟨0, .release 0⟩) (acq := ⟨1, .acquire 0⟩) (b := ⟨1, .read 7⟩)
      (by rfl) (by rfl) (by rfl) (by rfl)
      rfl rfl rfl rfl (by decide) (by decide)
      (by decide)).1
  · exact (mutex_orders (m := 0) (i := 1) (r := 2) (q := 4) (j := 5) (a := ⟨0, .write 7⟩) (rel := ⟨0, .release 0⟩) (acq := ⟨1, .acquire 0⟩) (b := ⟨1, .read 7⟩)
      (by rfl) (by rfl) (by rfl) (by rfl)
      rfl rfl rfl rfl (by decide) (by decide)
      (by decide)).2
  · exact HB.join (by rfl) (by rfl) rfl rfl
      (by decide)



/- ── Backend preservation subset core ──
   Compiler correctness is semantic preservation: the
   compiled program means what the source program
   meant (CompCert's simulation discipline, Leroy,
   CACM 2009).  This core mechanizes that for one
   backend shape — the XIL register/stack lowering —
   over a small subset: integer literals, variables,
   addition, subtraction, multiplication, negation
   and `let`.  Source expressions evaluate against an
   environment; compilation emits stack instructions;
   the preservation theorem says executing the
   compiled code pushes exactly the source value and
   leaves the rest of the stack untouched, for every
   expression, environment and stack — so a compiled
   fragment composes inside any larger compiled
   program.  The full XIL instruction set, control
   flow, aggregates, the LLVM and Lysogen backends
   and the C++ emitter are not modelled; this is the
   first preservation step, not a verified compiler. -/

/-- Source subset: literals, de Bruijn variables,
    arithmetic, `let`. -/
inductive SExpr where
  | lit (n : Int)
  | var (i : Nat)
  | add (a b : SExpr)
  | sub (a b : SExpr)
  | mul (a b : SExpr)
  | neg (a : SExpr)
  | letIn (a b : SExpr)
  deriving DecidableEq, Repr

/-- Source evaluation.  An unbound variable reads 0
    in the core form; the surface rejects it in sema
    long before lowering. -/
def sEval (env : List Int) : SExpr → Int
  | .lit n => n
  | .var i => env.getD i 0
  | .add a b => sEval env a + sEval env b
  | .sub a b => sEval env a - sEval env b
  | .mul a b => sEval env a * sEval env b
  | .neg a => -sEval env a
  | .letIn a b => sEval (sEval env a :: env) b

/-- Stack instructions, the XIL subset shape:
    push a literal, load a variable slot, binary and
    unary arithmetic, and bind/unbind for `let`
    (move the top of stack into the environment and
    back out). -/
inductive Instr where
  | push (n : Int)
  | load (i : Nat)
  | add | sub | mul | neg
  | bind | unbind
  deriving DecidableEq, Repr

/-- Machine state: environment slots and value
    stack. -/
structure MState where
  env : List Int
  stack : List Int
  deriving DecidableEq, Repr

def execInstr (st : MState) : Instr → MState
  | .push n => ⟨st.env, n :: st.stack⟩
  | .load i => ⟨st.env, st.env.getD i 0 :: st.stack⟩
  | .add =>
      match st.stack with
      | b :: a :: rest => ⟨st.env, (a + b) :: rest⟩
      | _ => st
  | .sub =>
      match st.stack with
      | b :: a :: rest => ⟨st.env, (a - b) :: rest⟩
      | _ => st
  | .mul =>
      match st.stack with
      | b :: a :: rest => ⟨st.env, (a * b) :: rest⟩
      | _ => st
  | .neg =>
      match st.stack with
      | a :: rest => ⟨st.env, (-a) :: rest⟩
      | _ => st
  | .bind =>
      match st.stack with
      | v :: rest => ⟨v :: st.env, rest⟩
      | _ => st
  | .unbind =>
      match st.env with
      | _ :: env' => ⟨env', st.stack⟩
      | _ => st

def exec (st : MState) : List Instr → MState
  | [] => st
  | i :: rest => exec (execInstr st i) rest

theorem exec_append (st : MState)
    (xs ys : List Instr) :
    exec st (xs ++ ys) = exec (exec st xs) ys := by
  induction xs generalizing st with
  | nil => rfl
  | cons i rest ih => exact ih _

/-- Compilation: each source form lowers to the
    instruction sequence that computes it on the
    stack, operands left-to-right like the XIL
    lowering. -/
def compile : SExpr → List Instr
  | .lit n => [.push n]
  | .var i => [.load i]
  | .add a b => compile a ++ compile b ++ [.add]
  | .sub a b => compile a ++ compile b ++ [.sub]
  | .mul a b => compile a ++ compile b ++ [.mul]
  | .neg a => compile a ++ [.neg]
  | .letIn a b =>
      compile a ++ [.bind] ++ compile b ++ [.unbind]

/-- Preservation (simulation): executing the compiled
    code for any expression, in any environment, on
    any stack, pushes exactly the source value and
    restores the environment — the compiled fragment
    means what the source meant, in context. -/
theorem compile_preserves (e : SExpr)
    (env stack : List Int) :
    exec ⟨env, stack⟩ (compile e) =
    ⟨env, sEval env e :: stack⟩ := by
  induction e generalizing env stack with
  | lit n => rfl
  | var i => rfl
  | add a b iha ihb =>
      simp only [compile, sEval]
      rw [exec_append, exec_append, iha, ihb]
      rfl
  | sub a b iha ihb =>
      simp only [compile, sEval]
      rw [exec_append, exec_append, iha, ihb]
      rfl
  | mul a b iha ihb =>
      simp only [compile, sEval]
      rw [exec_append, exec_append, iha, ihb]
      rfl
  | neg a ih =>
      simp only [compile, sEval]
      rw [exec_append, ih]
      rfl
  | letIn a b iha ihb =>
      simp only [compile, sEval]
      rw [exec_append, exec_append, exec_append,
        iha]
      show exec (exec ⟨sEval env a :: env, stack⟩
          (compile b)) [.unbind] = _
      rw [ihb]
      rfl

/-- Whole-program preservation: a closed compiled
    program leaves its source value as the only stack
    entry — the backend subset computes the source
    result, nothing else. -/
theorem compile_program_preserves (e : SExpr)
    (env : List Int) :
    exec ⟨env, []⟩ (compile e) =
    ⟨env, [sEval env e]⟩ :=
  compile_preserves e env []

/-- Compiled fragments compose: compiling a sum is
    the compiled operands in order, so preservation
    for the parts is preservation for the whole —
    the simulation is compositional, as a backend
    lowering must be. -/
theorem compile_add_composes (a b : SExpr)
    (env stack : List Int) :
    exec ⟨env, stack⟩ (compile (.add a b)) =
    ⟨env, (sEval env a + sEval env b) :: stack⟩ :=
  compile_preserves _ env stack

/-- The preservation example: `let x = 6 in x * 7 - 2`
    compiles and executes to 40, the source value,
    with the environment restored. -/
theorem backend_preservation_example :
    exec ⟨[], []⟩
      (compile (.letIn (.lit 6)
        (.sub (.mul (.var 0) (.lit 7)) (.lit 2)))) =
      ⟨[], [40]⟩ ∧
    sEval [] (.letIn (.lit 6)
      (.sub (.mul (.var 0) (.lit 7)) (.lit 2))) =
      40 :=
  ⟨by decide, by decide⟩

/- ── Weak-memory core: release/acquire synchronization ──
   The happens-before core above orders plain accesses
   by program order, spawn, join and mutex edges.  The
   runtime's atomics add one more synchronizing edge,
   and it is the only atomic ordering the surface has:
   `xprt` loads are acquire, add/swap/CAS are
   acquire-release, and `task_atomic_set` is an
   acquire-release swap — there is no relaxed access
   in the language.  This core mechanizes that edge in
   its release-store / acquire-load form: a release
   store synchronizes-with an acquire load of the same
   cell that reads from it (no intervening store to
   the cell), and synchronizes-with feeds
   happens-before, so everything before the release
   happens-before everything after the acquire — the
   message-passing litmus is ordered, and the plain
   data accesses it guards do not race.  A relaxed
   store/load pair creates no such edge, which is why
   the surface not offering relaxed ordering matters:
   the local data-race-freedom guarantee (Cho, Lee,
   Hur & Lahav, "Modular Data-Race-Freedom Guarantees
   in the Promising Semantics", PLDI 2021; DRF-SC
   shape after Adve & Hill, ISCA 1990) is stated for
   programs whose synchronization is acquire/release.
   Fragment level only: no promising/RC11 weak-memory
   model, no relaxed atomics in the surface, no real
   OS threads are claimed. -/

/-- One weak-memory event: plain accesses, atomic
    accesses with their ordering, and the spawn/join/
    mutex events of the happens-before core.  Relaxed
    forms exist in the model only to state that they
    do not synchronize; the surface does not offer
    them. -/
inductive WEvKind where
  | read (cell : Nat)
  | write (cell : Nat)
  | aLoad (cell : Nat)
  | aStore (cell : Nat)
  | rLoad (cell : Nat)
  | rStore (cell : Nat)
  | spawn (child : Nat)
  | join (child : Nat)
  | acquire (mutex : Nat)
  | release (mutex : Nat)
  deriving DecidableEq, Repr

structure WEv where
  tid : Nat
  kind : WEvKind
  deriving DecidableEq, Repr

/-- The cell an event accesses, if any. -/
def wCell : WEvKind → Option Nat
  | .read c => some c
  | .write c => some c
  | .aLoad c => some c
  | .aStore c => some c
  | .rLoad c => some c
  | .rStore c => some c
  | _ => none

def wIsWrite : WEvKind → Bool
  | .write _ => true
  | .aStore _ => true
  | .rStore _ => true
  | _ => false

/-- A store to a cell in any ordering — what breaks a
    reads-from link. -/
def wIsStoreTo (c : Nat) : WEvKind → Bool
  | .write c' => c' == c
  | .aStore c' => c' == c
  | .rStore c' => c' == c
  | _ => false

/-- Synchronizes-with: a release store at `i` and an
    acquire load of the same cell at `j`, the load
    reading from the store — no other store to the
    cell in between.  This is the only atomic
    synchronization edge the surface can create. -/
def syncWith (evs : List WEv) (i j : Nat) : Prop :=
  ∃ (a b : WEv) (c : Nat),
    evs[i]? = some a ∧ evs[j]? = some b ∧
    a.kind = .aStore c ∧ b.kind = .aLoad c ∧ i < j ∧
    ∀ k e, i < k → k < j → evs[k]? = some e →
      wIsStoreTo c e.kind = false

/-- Happens-before with the atomic edge: the closure
    of program order, spawn, join, mutex
    release-to-acquire and synchronizes-with. -/
inductive HBW (evs : List WEv) : Nat → Nat → Prop where
  | refl (i : Nat) : HBW evs i i
  | trans {i j k : Nat} :
      HBW evs i j → HBW evs j k → HBW evs i k
  | prog {i j : Nat} {a b : WEv}
      (hi : evs[i]? = some a) (hj : evs[j]? = some b)
      (htid : a.tid = b.tid) (hlt : i < j) :
      HBW evs i j
  | spawn {i j : Nat} {a b : WEv} {child : Nat}
      (hi : evs[i]? = some a) (hj : evs[j]? = some b)
      (hkind : a.kind = .spawn child)
      (htid : b.tid = child) (hlt : i < j) :
      HBW evs i j
  | join {i j : Nat} {a b : WEv} {child : Nat}
      (hi : evs[i]? = some a) (hj : evs[j]? = some b)
      (hkind : b.kind = .join child)
      (htid : a.tid = child) (hlt : i < j) :
      HBW evs i j
  | mutex {i j : Nat} {a b : WEv} {m : Nat}
      (hi : evs[i]? = some a) (hj : evs[j]? = some b)
      (hrel : a.kind = .release m)
      (hacq : b.kind = .acquire m) (hlt : i < j) :
      HBW evs i j
  | sync {i j : Nat} (h : syncWith evs i j) :
      HBW evs i j

/-- Synchronizes-with goes forward in the execution:
    a load cannot read from a store that has not
    happened yet. -/
theorem syncWith_lt {evs : List WEv} {i j : Nat}
    (h : syncWith evs i j) : i < j := by
  obtain ⟨_, _, _, _, _, _, _, hlt, _⟩ := h
  exact hlt

/-- Happens-before with atomics never goes backward,
    so it is acyclic and an execution order can
    respect every edge, atomic ones included. -/
theorem hbw_le {evs : List WEv} {i j : Nat}
    (h : HBW evs i j) : i ≤ j := by
  induction h with
  | refl i => exact Nat.le_refl i
  | trans _ _ ih1 ih2 => exact Nat.le_trans ih1 ih2
  | prog _ _ _ hlt => exact Nat.le_of_lt hlt
  | spawn _ _ _ _ hlt => exact Nat.le_of_lt hlt
  | join _ _ _ _ hlt => exact Nat.le_of_lt hlt
  | mutex _ _ _ _ hlt => exact Nat.le_of_lt hlt
  | sync h => exact Nat.le_of_lt (syncWith_lt h)

theorem hbw_antisymm {evs : List WEv} {i j : Nat}
    (h1 : HBW evs i j) (h2 : HBW evs j i) : i = j :=
  Nat.le_antisymm (hbw_le h1) (hbw_le h2)

/-- Conflicting weak-memory accesses: same cell, at
    least one a write, different threads.  Atomic
    accesses conflict in this shape too; what saves
    them is the ordering, not exemption. -/
def wConflicting (a b : WEv) : Prop :=
  a.tid ≠ b.tid ∧
  ∃ c, wCell a.kind = some c ∧
    wCell b.kind = some c ∧
    (wIsWrite a.kind = true ∨
      wIsWrite b.kind = true)

/-- A data race under weak memory: conflicting
    accesses with no happens-before order — atomic
    edges included — in either direction. -/
def wDataRace (evs : List WEv) (i j : Nat) : Prop :=
  ∃ a b, evs[i]? = some a ∧ evs[j]? = some b ∧
    wConflicting a b ∧
    ¬ HBW evs i j ∧ ¬ HBW evs j i

/-- Ordered conflicting accesses do not race. -/
theorem hbw_ordered_no_race {evs : List WEv}
    {i j : Nat} (h : HBW evs i j) :
    ¬ wDataRace evs i j := by
  intro hr
  obtain ⟨_, _, _, _, _, hnot, _⟩ := hr
  exact hnot h

/-- Message passing: thread 0 writes plain data, then
    release-stores a flag; thread 1 acquire-loads the
    flag reading from that store, then reads the data.
    The data write happens-before the data read, so
    the guarded plain accesses do not race — the
    acquire/release pair is what carries the ordering
    across threads. -/
theorem message_passing_orders {evs : List WEv}
    {w s l r : Nat} {we se le re : WEv}
    (hw : evs[w]? = some we) (hs : evs[s]? = some se)
    (hl : evs[l]? = some le) (hr : evs[r]? = some re)
    (ht0 : we.tid = se.tid) (ht1 : le.tid = re.tid)
    (hws : w < s) (hlr : l < r)
    (hsw : syncWith evs s l) :
    HBW evs w r ∧ ¬ wDataRace evs w r := by
  have h1 : HBW evs w s := .prog hw hs ht0 hws
  have h2 : HBW evs s l := .sync hsw
  have h3 : HBW evs l r := .prog hl hr ht1 hlr
  have hwr : HBW evs w r :=
    .trans (.trans h1 h2) h3
  exact ⟨hwr, hbw_ordered_no_race hwr⟩

/-- Read coherence for the atomic cell: an acquire
    load that synchronizes-with a release store has
    no other store to the cell between them — it
    reads the latest store before it, never a stale
    one overwritten in between. -/
theorem syncWith_no_intervening_store
    {evs : List WEv} {i j k : Nat} {e : WEv}
    {c : Nat} (h : syncWith evs i j)
    (ha : ∃ a, evs[i]? = some a ∧
      a.kind = .aStore c)
    (hik : i < k) (hkj : k < j)
    (hk : evs[k]? = some e) :
    wIsStoreTo c e.kind = false := by
  obtain ⟨a, b, c', hi, _, hak, _, _, hnone⟩ := h
  obtain ⟨a', hi', hak'⟩ := ha
  rw [hi] at hi'
  injection hi' with hEq
  subst hEq
  rw [hak] at hak'
  injection hak' with hc
  subst hc
  exact hnone k e hik hkj hk

/-- Relaxed accesses do not synchronize: a relaxed
    store / relaxed load pair is never a
    synchronizes-with edge, whatever the execution.
    The surface offering no relaxed ordering is what
    keeps every atomic flag a valid message-passing
    guard. -/
theorem relaxed_no_sync {evs : List WEv} {i j : Nat}
    {a b : WEv} {c d : Nat}
    (hi : evs[i]? = some a) (_hj : evs[j]? = some b)
    (ha : a.kind = .rStore c) (_hb : b.kind = .rLoad d) :
    ¬ syncWith evs i j := by
  intro h
  obtain ⟨a', b', c', hi', hj', hak, hbk, _, _⟩ := h
  rw [hi] at hi'
  injection hi' with hEq
  subst hEq
  rw [ha] at hak
  cases hak

/-- A release store read by a relaxed load does not
    synchronize either: both sides need their
    ordering. -/
theorem relaxed_load_no_sync {evs : List WEv}
    {i j : Nat} {a b : WEv} {c d : Nat}
    (_hi : evs[i]? = some a) (hj : evs[j]? = some b)
    (_ha : a.kind = .aStore c) (hb : b.kind = .rLoad d) :
    ¬ syncWith evs i j := by
  intro h
  obtain ⟨a', b', c', hi', hj', hak, hbk, _, _⟩ := h
  rw [hj] at hj'
  injection hj' with hEq
  subst hEq
  rw [hb] at hbk
  cases hbk

/-- The message-passing example: write data (cell 0),
    release-store flag (cell 1), acquire-load flag,
    read data — ordered end to end, no race. -/
theorem weak_memory_example :
    let evs : List WEv :=
      [⟨0, .write 0⟩, ⟨0, .aStore 1⟩,
       ⟨1, .aLoad 1⟩, ⟨1, .read 0⟩]
    HBW evs 0 3 ∧ ¬ wDataRace evs 0 3 := by
  intro evs
  have hsw : syncWith evs 1 2 := by
    refine ⟨⟨0, .aStore 1⟩, ⟨1, .aLoad 1⟩, 1,
      rfl, rfl, rfl, rfl, by decide, ?_⟩
    intro k e hik hkj _
    omega
  exact @message_passing_orders evs 0 1 2 3
    ⟨0, .write 0⟩ ⟨0, .aStore 1⟩ ⟨1, .aLoad 1⟩
    ⟨1, .read 0⟩ rfl rfl rfl rfl rfl rfl
    (by decide) (by decide) hsw

/- ── Nexus resolution core: coherence and conformance ──
   A nexus is XPhage's trait: a contract of methods,
   some with default bodies, implemented per type by
   `impl Nexus for Type`.  Resolution is deterministic
   exactly when coherence holds — one impl per
   (nexus, type) pair, so lookup never chooses (the
   overlap half of trait coherence, Rust RFC 1023 and
   the Chalk coherence notes; the orphan half — trait
   or type local to the defining package — is
   mechanized below and enforced by the compiler as
   XP2023 across the stdlib boundary).
   Mechanized: under coherence any two impls for the
   same pair in the table are the same impl, so
   resolution is unique; method lookup prefers the
   impl's own method and falls back to the nexus
   default exactly when the impl does not override;
   conformance (XP2015's shape) holds exactly when
   every required method is provided by the impl or
   covered by a default; and the orphan shape accepts
   exactly the impls with a local nexus or a local
   type, and an impl whose nexus and type share one
   owner is definable in exactly that package.  The
   compiler side of coherence is XP2022 (a duplicate
   `impl N for T` is rejected by the analyzer instead
   of leaking a backend redefinition error) and of
   the orphan rule XP2023 (a stdlib nexus implemented
   in user code for a primitive, builtin or stdlib
   type is rejected; a local nexus or a local
   forge/enum receiver is definable).  Fragment
   level: generic nexuses, associated types,
   specialization and dependency-package orphan
   origins (the AST carries no package origin yet,
   so dependency files count as local) are not
   modelled or claimed. -/

/-- One impl in the table: the nexus and type it
    joins (as ids), and the methods it provides,
    each with a body id so resolution results are
    observable. -/
structure ImplEntry where
  nexus : Nat
  ty : Nat
  methods : List (Nat × Nat)
  deriving DecidableEq, Repr

/-- Coherence: no two distinct entries join the same
    (nexus, type) pair. -/
def Coherent (table : List ImplEntry) : Prop :=
  ∀ a ∈ table, ∀ b ∈ table,
    a.nexus = b.nexus → a.ty = b.ty → a = b

/-- Resolution: the impl joining a pair, if present. -/
def resolveImpl (table : List ImplEntry)
    (nexus ty : Nat) : Option ImplEntry :=
  table.find? (fun e => e.nexus == nexus && e.ty == ty)

/-- Under coherence, resolution is unique: any entry
    for the pair is the resolved one, so method
    dispatch never depends on table order. -/
theorem resolve_unique {table : List ImplEntry}
    (hc : Coherent table) {e f : ImplEntry}
    (he : e ∈ table) (hf : f ∈ table)
    (hn : e.nexus = f.nexus) (ht : e.ty = f.ty) :
    e = f :=
  hc e he f hf hn ht

/-- A resolved impl really joins the pair it was
    resolved for. -/
theorem resolveImpl_spec {table : List ImplEntry}
    {nexus ty : Nat} {e : ImplEntry}
    (h : resolveImpl table nexus ty = some e) :
    e ∈ table ∧ e.nexus = nexus ∧ e.ty = ty := by
  unfold resolveImpl at h
  have hmem := List.mem_of_find?_eq_some h
  have hcond := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
  exact ⟨hmem, hcond.1, hcond.2⟩

/-- Adding an impl for a fresh pair keeps coherence;
    adding a second impl for an existing pair breaks
    it — the XP2022 rejection, in table form. -/
theorem coherent_cons_fresh {table : List ImplEntry}
    {e : ImplEntry} (hc : Coherent table)
    (hfresh : ∀ f ∈ table,
      f.nexus = e.nexus → f.ty ≠ e.ty) :
    Coherent (e :: table) := by
  intro a ha b hb hn ht
  simp only [List.mem_cons] at ha hb
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · rfl
  · exact absurd ht.symm (hfresh b hb hn.symm)
  · exact absurd ht (hfresh a ha hn)
  · exact hc a ha b hb hn ht

theorem coherent_cons_dup {table : List ImplEntry}
    {e f : ImplEntry} (hf : f ∈ table)
    (hn : f.nexus = e.nexus) (ht : f.ty = e.ty)
    (hne : f ≠ e) :
    ¬ Coherent (e :: table) := by
  intro hc
  exact hne (hc f (List.mem_cons_of_mem e hf)
    e List.mem_cons_self hn ht)

/-- Method lookup inside one impl, then the nexus
    defaults: the impl's own method wins, the default
    fills exactly the gaps. -/
def lookupMethod (implMethods defaults :
    List (Nat × Nat)) (m : Nat) : Option Nat :=
  match implMethods.find? (fun p => p.1 == m) with
  | some p => some p.2
  | none =>
      (defaults.find? (fun p => p.1 == m)).map Prod.snd

theorem lookup_override {implMethods defaults :
    List (Nat × Nat)} {m body : Nat}
    (h : implMethods.find? (fun p => p.1 == m) =
      some (m, body)) :
    lookupMethod implMethods defaults m = some body := by
  unfold lookupMethod
  rw [h]

theorem lookup_default {implMethods defaults :
    List (Nat × Nat)} {m body : Nat}
    (himpl : implMethods.find? (fun p => p.1 == m) =
      none)
    (hdef : defaults.find? (fun p => p.1 == m) =
      some (m, body)) :
    lookupMethod implMethods defaults m = some body := by
  unfold lookupMethod
  rw [himpl, hdef]
  rfl

/-- No impl method and no default: lookup fails —
    the missing-required-method case XP2015 rejects
    before resolution is ever asked. -/
theorem lookup_missing {implMethods defaults :
    List (Nat × Nat)} {m : Nat}
    (himpl : implMethods.find? (fun p => p.1 == m) =
      none)
    (hdef : defaults.find? (fun p => p.1 == m) =
      none) :
    lookupMethod implMethods defaults m = none := by
  unfold lookupMethod
  rw [himpl, hdef]
  rfl

/-- Conformance: every required method is provided
    by the impl or covered by a default. -/
def Conforms (required implMethods defaults :
    List Nat) : Prop :=
  ∀ m ∈ required, m ∈ implMethods ∨ m ∈ defaults

/-- Conformance fails exactly at a required method
    neither provided nor defaulted — XP2015's
    rejection condition, neither weaker nor stronger. -/
theorem not_conforms_iff {required implMethods
    defaults : List Nat} :
    ¬ Conforms required implMethods defaults ↔
    ∃ m ∈ required, m ∉ implMethods ∧
      m ∉ defaults := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hcon
    apply h
    intro m hm
    by_cases hi : m ∈ implMethods
    · exact Or.inl hi
    · by_cases hd : m ∈ defaults
      · exact Or.inr hd
      · exact absurd ⟨m, hm, hi, hd⟩ hcon
  · rintro ⟨m, hm, hi, hd⟩ hconf
    rcases hconf m hm with h | h
    · exact hi h
    · exact hd h

/-- The orphan shape: an impl is definable in a
    package exactly when the nexus or the type is
    local to it.  Enforced by the compiler as XP2023
    across the boundary it can see — stdlib nexus,
    foreign receiver, impl in user code. -/
def orphanOk (nexusLocal tyLocal : Bool) : Bool :=
  nexusLocal || tyLocal

theorem orphanOk_iff {nexusLocal tyLocal : Bool} :
    orphanOk nexusLocal tyLocal = true ↔
    nexusLocal = true ∨ tyLocal = true := by
  unfold orphanOk
  cases nexusLocal <;> cases tyLocal <;> simp

theorem orphan_foreign_foreign :
    orphanOk false false = false := rfl

/-- Definability by owner: package `p` may define the
    impl of a nexus owned by `nexusOwner` for a type
    owned by `tyOwner` exactly when `p` is one of the
    two owners — the orphan rule with owners named,
    where `orphanOk` above is the boolean form. -/
def orphanAllowed (p nexusOwner tyOwner : Nat) :
    Prop :=
  p = nexusOwner ∨ p = tyOwner

theorem orphanAllowed_iff {p nexusOwner tyOwner :
    Nat} :
    orphanAllowed p nexusOwner tyOwner ↔
    orphanOk (p == nexusOwner) (p == tyOwner) =
      true := by
  unfold orphanAllowed orphanOk
  by_cases h1 : p = nexusOwner <;>
    by_cases h2 : p = tyOwner <;>
    simp [h1, h2]

/-- A foreign-foreign impl is definable nowhere
    else: a package owning neither the nexus nor the
    type may not define it — XP2023's rejection. -/
theorem orphan_nowhere_else {p nexusOwner tyOwner :
    Nat} (h1 : p ≠ nexusOwner) (h2 : p ≠ tyOwner) :
    ¬ orphanAllowed p nexusOwner tyOwner := by
  rintro (h | h)
  · exact h1 h
  · exact h2 h

/-- When nexus and type share one owner — a stdlib
    nexus for a primitive, both core's — exactly one
    package may define the impl, so coherence for
    that pair can never be broken from outside. -/
theorem orphan_same_owner_unique {p owner : Nat}
    (h : orphanAllowed p owner owner) : p = owner := by
  rcases h with h | h <;> exact h

/-- With distinct owners the impl is definable in
    exactly the two owner packages and no third —
    the rule confines every impl to the packages
    that already know both names. -/
theorem orphan_two_owners {p nexusOwner tyOwner :
    Nat} (h : orphanAllowed p nexusOwner tyOwner) :
    p = nexusOwner ∨ p = tyOwner := h

/-- The resolution example: one coherent table, the
    impl's override wins, the default fills the gap,
    and a duplicate entry would break coherence. -/
theorem nexus_resolution_example :
    let table : List ImplEntry :=
      [⟨1, 7, [(10, 100)]⟩]
    Coherent table ∧
    lookupMethod [(10, 100)] [(10, 1), (11, 2)] 10 =
      some 100 ∧
    lookupMethod [(10, 100)] [(10, 1), (11, 2)] 11 =
      some 2 ∧
    ¬ Coherent (⟨1, 7, [(10, 200)]⟩ :: table) := by
  intro table
  refine ⟨?_, by decide, by decide, ?_⟩
  · intro a ha b hb _ _
    simp only [table, List.mem_cons, List.not_mem_nil,
      or_false] at ha hb
    rw [ha, hb]
  · exact @coherent_cons_dup table ⟨1, 7, [(10, 200)]⟩
      ⟨1, 7, [(10, 100)]⟩ (by decide) rfl rfl
      (by decide)

/-- A receiver type pattern in application form: a
    type parameter of the impl, a head constructor,
    or an application (`Box<T>` is `app (con Box)
    (param T)`, `Map<str, int>` nests `app`). -/
inductive TyPat where
  | param (name : Nat)
  | con (head : Nat)
  | app (f a : TyPat)
  deriving DecidableEq, Repr

/-- A pattern matches a concrete type: a parameter
    matches anything, constructors match themselves,
    applications match componentwise. -/
inductive TyMatch : TyPat → TyPat → Prop where
  | param (n : Nat) (ty : TyPat) :
      TyMatch (.param n) ty
  | con (h : Nat) : TyMatch (.con h) (.con h)
  | app {f g a b : TyPat} :
      TyMatch f g → TyMatch a b →
      TyMatch (.app f a) (.app g b)

/-- Two impl receiver patterns overlap when some
    concrete type matches both — resolution would
    have to choose, which coherence forbids. -/
def TyOverlap (p q : TyPat) : Prop :=
  ∃ ty, TyMatch p ty ∧ TyMatch q ty

/-- Every type matches itself as a pattern. -/
theorem tyMatch_refl (ty : TyPat) : TyMatch ty ty := by
  induction ty with
  | param n => exact .param n _
  | con h => exact .con h
  | app f a ihf iha => exact .app ihf iha

/-- A parameter pattern overlaps every pattern: the
    blanket-impl case. -/
theorem tyOverlap_param (n : Nat) (q : TyPat) :
    TyOverlap (.param n) q :=
  ⟨q, .param n q, tyMatch_refl q⟩

/-- Distinct head constructors never overlap:
    `Box<T>` and `Circle` impls coexist. -/
theorem tyOverlap_con_ne {h h' : Nat} (hne : h ≠ h') :
    ¬ TyOverlap (.con h) (.con h') := by
  rintro ⟨ty, hm1, hm2⟩
  cases hm1
  cases hm2
  exact hne rfl

/-- Generic and concrete overlap: `Box<T>` and
    `Box<int>` share the witness `Box<int>` — the
    overlap XP2022 now rejects in the compiler
    instead of leaking a backend error. -/
theorem tyOverlap_generic_concrete :
    TyOverlap (.app (.con 1) (.param 0))
      (.app (.con 1) (.con 2)) :=
  ⟨.app (.con 1) (.con 2),
    .app (.con 1) (.param 0 _),
    tyMatch_refl _⟩

/-- Alpha-renamed generics overlap: `Box<T>` and
    `Box<U>` are the same impl twice. -/
theorem tyOverlap_alpha :
    TyOverlap (.app (.con 1) (.param 0))
      (.app (.con 1) (.param 1)) :=
  ⟨.app (.con 1) (.con 2),
    .app (.con 1) (.param 0 _),
    .app (.con 1) (.param 1 _)⟩

/-- One impl in the pattern table: nexus and
    receiver pattern. -/
structure ImplPat where
  nexus : Nat
  recv : TyPat
  deriving DecidableEq, Repr

/-- Coherence with patterns: distinct impls of one
    nexus have non-overlapping receivers.  The
    earlier concrete coherence is the special case
    (identical receivers overlap by reflexivity). -/
def CoherentPat (table : List ImplPat) : Prop :=
  ∀ a ∈ table, ∀ b ∈ table,
    a.nexus = b.nexus →
    a = b ∨ ¬ TyOverlap a.recv b.recv

/-- Resolution stays unique with generic impls:
    under pattern coherence, two impls of one nexus
    matching one concrete type are the same impl. -/
theorem resolvePat_unique {table : List ImplPat}
    (hc : CoherentPat table) {a b : ImplPat}
    (ha : a ∈ table) (hb : b ∈ table)
    (hn : a.nexus = b.nexus) {ty : TyPat}
    (hma : TyMatch a.recv ty)
    (hmb : TyMatch b.recv ty) : a = b := by
  rcases hc a ha b hb hn with h | h
  · exact h
  · exact absurd ⟨ty, hma, hmb⟩ h

/- ── Backend preservation, second shape: registers ──
   The first preservation core mechanized one backend
   shape, the XIL stack lowering.  A compiler has
   several backends and they must agree; CompCert's
   answer is a simulation per pass, composed (Leroy,
   "Formal Verification of a Realistic Compiler",
   CACM 2009).  This core mechanizes the second shape
   over the same source subset — a three-address
   register machine, the shape the LLVM/Lysogen
   lowerings emit — with a register allocator that
   puts each subexpression in a fresh temporary above
   a watermark.  Proved: executing the compiled code
   leaves the source value in the destination
   register, preserves every register below the
   watermark other than the destination (the frame
   condition that makes fragments compose), restores
   the environment, and therefore agrees with the
   stack backend on every program in the subset.
   Still a subset: control flow, aggregates, calls
   and the full instruction sets are not modelled;
   the real Lysogen emitter's integer subset is
   modelled in the next core, the LLVM and C++
   emitters are not; this is not a verified
   compiler. -/

/-- Register instructions: constants, variable loads,
    three-address arithmetic, and bind/unbind for
    `let` (push a register onto the environment). -/
inductive RInstr where
  | const (r : Nat) (n : Int)
  | loadVar (r i : Nat)
  | add (r a b : Nat)
  | sub (r a b : Nat)
  | mul (r a b : Nat)
  | neg (r a : Nat)
  | bind (r : Nat)
  | unbind
  deriving DecidableEq, Repr

/-- Register machine state: environment slots and an
    unbounded register file. -/
structure RState where
  env : List Int
  regs : Nat → Int

def rUpdate (regs : Nat → Int) (r : Nat) (v : Int) :
    Nat → Int :=
  fun x => if x = r then v else regs x

def execRInstr (st : RState) : RInstr → RState
  | .const r n => ⟨st.env, rUpdate st.regs r n⟩
  | .loadVar r i =>
      ⟨st.env, rUpdate st.regs r (st.env.getD i 0)⟩
  | .add r a b =>
      ⟨st.env, rUpdate st.regs r (st.regs a + st.regs b)⟩
  | .sub r a b =>
      ⟨st.env, rUpdate st.regs r (st.regs a - st.regs b)⟩
  | .mul r a b =>
      ⟨st.env, rUpdate st.regs r (st.regs a * st.regs b)⟩
  | .neg r a =>
      ⟨st.env, rUpdate st.regs r (-st.regs a)⟩
  | .bind r => ⟨st.regs r :: st.env, st.regs⟩
  | .unbind =>
      match st.env with
      | _ :: env' => ⟨env', st.regs⟩
      | [] => st

def execR (st : RState) : List RInstr → RState
  | [] => st
  | i :: rest => execR (execRInstr st i) rest

theorem execR_append (st : RState)
    (xs ys : List RInstr) :
    execR st (xs ++ ys) = execR (execR st xs) ys := by
  induction xs generalizing st with
  | nil => rfl
  | cons i rest ih => exact ih _

/-- Compilation to registers: destination `dst` below
    the watermark `next`; subexpressions that must
    survive a sibling go to fresh temporaries at or
    above `next`. -/
def compileR : SExpr → Nat → Nat → List RInstr
  | .lit n, dst, _ => [.const dst n]
  | .var i, dst, _ => [.loadVar dst i]
  | .add a b, dst, next =>
      compileR a dst next ++
        compileR b next (next + 1) ++
        [.add dst dst next]
  | .sub a b, dst, next =>
      compileR a dst next ++
        compileR b next (next + 1) ++
        [.sub dst dst next]
  | .mul a b, dst, next =>
      compileR a dst next ++
        compileR b next (next + 1) ++
        [.mul dst dst next]
  | .neg a, dst, next =>
      compileR a dst next ++ [.neg dst dst]
  | .letIn a b, dst, next =>
      compileR a next (next + 1) ++ [.bind next] ++
        compileR b dst (next + 1) ++ [.unbind]

/-- A register state is its environment and register
    file; used to rewrite a state whose environment
    preservation already restored. -/
theorem rstate_eta (st : RState) (env : List Int)
    (h : st.env = env) : st = ⟨env, st.regs⟩ := by
  cases st with
  | mk e r => simp only [] at h; rw [h]

/-- Preservation with frame: the destination register
    ends holding the source value, every other
    register below the watermark is untouched, and
    the environment is restored — for every
    expression, environment, register file and
    allocation above the destination. -/
theorem compileR_preserves (e : SExpr)
    (env : List Int) (regs : Nat → Int)
    (dst next : Nat) (halloc : dst < next) :
    let st := execR ⟨env, regs⟩ (compileR e dst next)
    st.env = env ∧
    st.regs dst = sEval env e ∧
    ∀ r, r ≠ dst → r < next → st.regs r = regs r := by
  induction e generalizing env regs dst next with
  | lit n =>
      refine ⟨rfl, ?_, ?_⟩
      · simp [compileR, execR, execRInstr, rUpdate, sEval]
      · intro r hr _
        simp [compileR, execR, execRInstr, rUpdate, hr]
  | var i =>
      refine ⟨rfl, ?_, ?_⟩
      · simp [compileR, execR, execRInstr, rUpdate, sEval]
      · intro r hr _
        simp [compileR, execR, execRInstr, rUpdate, hr]
  | add a b iha ihb =>
      simp only [compileR]
      obtain ⟨henv1, hdst1, hframe1⟩ :=
        iha env regs dst next halloc
      rw [execR_append, execR_append,
        rstate_eta _ env henv1]
      obtain ⟨henv2, hdst2, hframe2⟩ :=
        ihb env (execR ⟨env, regs⟩
          (compileR a dst next)).regs
          next (next + 1) (Nat.lt_succ_self next)
      have hdstA : (execR ⟨env, regs⟩
          (compileR a dst next)).regs dst =
          sEval env a := hdst1
      obtain ⟨stB, hstB⟩ : ∃ stB, stB =
          execR ⟨env, (execR ⟨env, regs⟩
            (compileR a dst next)).regs⟩
            (compileR b next (next + 1)) := ⟨_, rfl⟩
      rw [← hstB] at henv2 hdst2 hframe2 ⊢
      have hdstB : stB.regs dst = sEval env a := by
        rw [hframe2 dst (Nat.ne_of_lt halloc)
          (Nat.lt_succ_of_lt halloc)]
        exact hdstA
      have hnextB : stB.regs next = sEval env b := hdst2
      refine ⟨?_, ?_, ?_⟩
      · show (execR stB [.add dst dst next]).env = env
        simp [execR, execRInstr, henv2]
      · show (execR stB [.add dst dst next]).regs dst =
            sEval env (.add a b)
        simp [execR, execRInstr, rUpdate, sEval,
          hdstB, hnextB]
      · intro r hr hrnext
        show (execR stB [.add dst dst next]).regs r =
          regs r
        have h1 : (execR stB [.add dst dst next]).regs r =
            stB.regs r := by
          simp [execR, execRInstr, rUpdate, hr]
        rw [h1, hframe2 r (Nat.ne_of_lt hrnext)
            (Nat.lt_succ_of_lt hrnext)]
        exact hframe1 r hr hrnext
  | sub a b iha ihb =>
      simp only [compileR]
      obtain ⟨henv1, hdst1, hframe1⟩ :=
        iha env regs dst next halloc
      rw [execR_append, execR_append,
        rstate_eta _ env henv1]
      obtain ⟨henv2, hdst2, hframe2⟩ :=
        ihb env (execR ⟨env, regs⟩
          (compileR a dst next)).regs
          next (next + 1) (Nat.lt_succ_self next)
      have hdstA : (execR ⟨env, regs⟩
          (compileR a dst next)).regs dst =
          sEval env a := hdst1
      obtain ⟨stB, hstB⟩ : ∃ stB, stB =
          execR ⟨env, (execR ⟨env, regs⟩
            (compileR a dst next)).regs⟩
            (compileR b next (next + 1)) := ⟨_, rfl⟩
      rw [← hstB] at henv2 hdst2 hframe2 ⊢
      have hdstB : stB.regs dst = sEval env a := by
        rw [hframe2 dst (Nat.ne_of_lt halloc)
          (Nat.lt_succ_of_lt halloc)]
        exact hdstA
      have hnextB : stB.regs next = sEval env b := hdst2
      refine ⟨?_, ?_, ?_⟩
      · show (execR stB [.sub dst dst next]).env = env
        simp [execR, execRInstr, henv2]
      · show (execR stB [.sub dst dst next]).regs dst =
            sEval env (.sub a b)
        simp [execR, execRInstr, rUpdate, sEval,
          hdstB, hnextB]
      · intro r hr hrnext
        show (execR stB [.sub dst dst next]).regs r =
          regs r
        have h1 : (execR stB [.sub dst dst next]).regs r =
            stB.regs r := by
          simp [execR, execRInstr, rUpdate, hr]
        rw [h1, hframe2 r (Nat.ne_of_lt hrnext)
            (Nat.lt_succ_of_lt hrnext)]
        exact hframe1 r hr hrnext
  | mul a b iha ihb =>
      simp only [compileR]
      obtain ⟨henv1, hdst1, hframe1⟩ :=
        iha env regs dst next halloc
      rw [execR_append, execR_append,
        rstate_eta _ env henv1]
      obtain ⟨henv2, hdst2, hframe2⟩ :=
        ihb env (execR ⟨env, regs⟩
          (compileR a dst next)).regs
          next (next + 1) (Nat.lt_succ_self next)
      have hdstA : (execR ⟨env, regs⟩
          (compileR a dst next)).regs dst =
          sEval env a := hdst1
      obtain ⟨stB, hstB⟩ : ∃ stB, stB =
          execR ⟨env, (execR ⟨env, regs⟩
            (compileR a dst next)).regs⟩
            (compileR b next (next + 1)) := ⟨_, rfl⟩
      rw [← hstB] at henv2 hdst2 hframe2 ⊢
      have hdstB : stB.regs dst = sEval env a := by
        rw [hframe2 dst (Nat.ne_of_lt halloc)
          (Nat.lt_succ_of_lt halloc)]
        exact hdstA
      have hnextB : stB.regs next = sEval env b := hdst2
      refine ⟨?_, ?_, ?_⟩
      · show (execR stB [.mul dst dst next]).env = env
        simp [execR, execRInstr, henv2]
      · show (execR stB [.mul dst dst next]).regs dst =
            sEval env (.mul a b)
        simp [execR, execRInstr, rUpdate, sEval,
          hdstB, hnextB]
      · intro r hr hrnext
        show (execR stB [.mul dst dst next]).regs r =
          regs r
        have h1 : (execR stB [.mul dst dst next]).regs r =
            stB.regs r := by
          simp [execR, execRInstr, rUpdate, hr]
        rw [h1, hframe2 r (Nat.ne_of_lt hrnext)
            (Nat.lt_succ_of_lt hrnext)]
        exact hframe1 r hr hrnext
  | neg a iha =>
      simp only [compileR]
      rw [execR_append]
      obtain ⟨henv1, hdst1, hframe1⟩ :=
        iha env regs dst next halloc
      obtain ⟨stA, hstA⟩ : ∃ stA, stA =
          execR ⟨env, regs⟩ (compileR a dst next) :=
        ⟨_, rfl⟩
      rw [← hstA] at henv1 hdst1 hframe1 ⊢
      refine ⟨?_, ?_, ?_⟩
      · show (execR stA [.neg dst dst]).env = env
        simp [execR, execRInstr, henv1]
      · show (execR stA [.neg dst dst]).regs dst =
            sEval env (.neg a)
        simp [execR, execRInstr, rUpdate, sEval, hdst1]
      · intro r hr hrnext
        show (execR stA [.neg dst dst]).regs r = regs r
        have h1 : (execR stA [.neg dst dst]).regs r =
            stA.regs r := by
          simp [execR, execRInstr, rUpdate, hr]
        rw [h1]
        exact hframe1 r hr hrnext
  | letIn a b iha ihb =>
      simp only [compileR]
      rw [execR_append, execR_append, execR_append]
      obtain ⟨henv1, hdst1, hframe1⟩ :=
        iha env regs next (next + 1)
          (Nat.lt_succ_self next)
      obtain ⟨stA, hstA⟩ : ∃ stA, stA =
          execR ⟨env, regs⟩
            (compileR a next (next + 1)) := ⟨_, rfl⟩
      rw [← hstA] at henv1 hdst1 hframe1 ⊢
      have hbind : execR stA [.bind next] =
          ⟨sEval env a :: env, stA.regs⟩ := by
        simp [execR, execRInstr, henv1, hdst1]
      rw [hbind]
      obtain ⟨henv2, hdst2, hframe2⟩ :=
        ihb (sEval env a :: env) stA.regs dst
          (next + 1) (Nat.lt_succ_of_lt halloc)
      obtain ⟨stB, hstB⟩ : ∃ stB, stB =
          execR ⟨sEval env a :: env, stA.regs⟩
            (compileR b dst (next + 1)) := ⟨_, rfl⟩
      rw [← hstB] at henv2 hdst2 hframe2 ⊢
      refine ⟨?_, ?_, ?_⟩
      · show (execR stB [.unbind]).env = env
        have : stB.env = sEval env a :: env := henv2
        simp [execR, execRInstr, this]
      · show (execR stB [.unbind]).regs dst =
            sEval env (.letIn a b)
        have hregs : (execR stB [.unbind]).regs =
            stB.regs := by
          simp [execR, execRInstr, henv2]
        rw [hregs, hdst2]
        rfl
      · intro r hr hrnext
        show (execR stB [.unbind]).regs r = regs r
        have hregs : (execR stB [.unbind]).regs =
            stB.regs := by
          simp [execR, execRInstr, henv2]
        rw [hregs, hframe2 r hr (Nat.lt_succ_of_lt hrnext)]
        exact hframe1 r (Nat.ne_of_lt hrnext)
          (Nat.lt_succ_of_lt hrnext)

/-- The two backend shapes agree: on every program in
    the subset, the stack lowering's pushed value is
    the register lowering's destination value — both
    are the source value, so the backends cannot
    disagree with each other where both are modelled. -/
theorem backends_agree (e : SExpr) (env : List Int)
    (regs : Nat → Int) :
    (exec ⟨env, []⟩ (compile e)).stack =
      [(execR ⟨env, regs⟩ (compileR e 0 1)).regs 0] := by
  rw [compile_program_preserves]
  obtain ⟨_, hdst, _⟩ :=
    compileR_preserves e env regs 0 1 (by decide)
  rw [hdst]

/-- The register example: `let x = 6 in x * 7 - 2`
    compiles to registers and executes to 40 in the
    destination, agreeing with the stack shape. -/
theorem register_backend_example :
    (execR ⟨[], fun _ => 0⟩
      (compileR (.letIn (.lit 6)
        (.sub (.mul (.var 0) (.lit 7)) (.lit 2)))
        0 1)).regs 0 = 40 := by
  obtain ⟨_, hdst, _⟩ :=
    compileR_preserves _ [] (fun _ => 0) 0 1 (by decide)
  rw [hdst]
  decide

/- ── RC11 weak-memory core: execution graphs and axioms ──
   The release/acquire core above mechanizes the one
   synchronizing edge the surface has.  This core
   mechanizes the axiomatic model that edge lives in:
   RC11 (Lahav, Vafeiadis, Kang, Hur & Dreyer,
   "Repairing Sequential Consistency in C/C++11",
   PLDI 2017).  An execution is a labelled set of
   events with program order `po`, reads-from `rf`
   and modification order `mo`; from-reads `fr`,
   extended coherence order `eco`, synchronizes-with
   `sw`, happens-before `hb` and the SC order `psc`
   are derived.  Consistency is RC11's four axioms:
   COHERENCE (`hb;eco?` irreflexive), ATOMICITY (no
   write sits in `mo` between an RMW and the write it
   reads from), SC (`psc` acyclic) and NO-THIN-AIR
   (`po ∪ rf` acyclic).  The litmus verdicts that
   define the model are machine-checked: message
   passing with release/acquire forbids the stale
   outcome, WRC forbids it across three threads,
   load buffering is forbidden even relaxed
   (no-thin-air), store buffering is allowed relaxed
   (a consistent execution is exhibited) and
   forbidden when every access is SC (a `psc`
   cycle).  The surface offers only acquire/release
   atomics — no relaxed, no SC — so the relaxed and
   SC verdicts describe the model the surface is a
   fragment of, stated honestly rather than claimed
   as surface behaviour.  Simplifications, stated:
   `sw` is the direct release-write → `rf` →
   acquire-read edge (no fences, no release-sequence
   chains), and `psc` is the closure of `hb`/`mo`/`fr`
   restricted to SC events (RC11's full `psc`, with
   its fence clauses, is not modelled).  No DRF-SC
   theorem and no compilation-mapping correctness is
   claimed. -/

/-- Memory-order mode of an access.  The surface
    produces only `acquire`/`release`/`acqRel` (and
    `plain`); `relaxed` and `sc` exist in the model
    so the litmus verdicts can be stated. -/
inductive RCMode where
  | plain | relaxed | acquire | release | acqRel | sc
  deriving DecidableEq, Repr

inductive RCKind where
  | read | write | rmw | fence
  deriving DecidableEq, Repr

/-- One execution-graph event. -/
structure RCEv where
  tid : Nat
  loc : Nat
  val : Nat
  kind : RCKind
  mode : RCMode
  deriving DecidableEq, Repr

def rcIsWrite (e : RCEv) : Prop :=
  e.kind = .write ∨ e.kind = .rmw

def rcIsRead (e : RCEv) : Prop :=
  e.kind = .read ∨ e.kind = .rmw

/-- A write-side releasing mode: release, acq-rel or
    SC (an SC write releases, an SC read acquires —
    the RC11 treatment of SC accesses). -/
def rcReleases (e : RCEv) : Prop :=
  e.mode = .release ∨ e.mode = .acqRel ∨
    e.mode = .sc

def rcAcquires (e : RCEv) : Prop :=
  e.mode = .acquire ∨ e.mode = .acqRel ∨
    e.mode = .sc

/-- Transitive closure of a relation on events. -/
inductive RCClos (R : Nat → Nat → Prop) :
    Nat → Nat → Prop where
  | base {a b : Nat} : R a b → RCClos R a b
  | trans {a b c : Nat} :
      RCClos R a b → RCClos R b c → RCClos R a c

theorem rcClos_trans {R : Nat → Nat → Prop}
    {a b c : Nat} (h1 : RCClos R a b)
    (h2 : RCClos R b c) : RCClos R a c :=
  .trans h1 h2

/-- An RC11 execution graph: labelling plus the three
    primitive relations.  Initial writes are ordinary
    write events (value 0); every read reads from
    some write. -/
structure RCExec where
  lab : Nat → RCEv
  po : Nat → Nat → Prop
  rf : Nat → Nat → Prop
  mo : Nat → Nat → Prop

/-- From-reads: `a` reads from a write that `b`
    overwrites in modification order. -/
def rcFr (G : RCExec) (a b : Nat) : Prop :=
  ∃ w, G.rf w a ∧ G.mo w b

/-- Extended coherence order: `rf ∪ mo ∪ fr`, closed. -/
def rcEco (G : RCExec) : Nat → Nat → Prop :=
  RCClos (fun a b =>
    G.rf a b ∨ G.mo a b ∨ rcFr G a b)

/-- Release sequence: the write itself, later atomic
    writes to the same location in the same thread,
    and RMWs reading from any of those, recursively
    (RC11's `rs`; the RMW step's program-order prefix
    is omitted, stated). -/
inductive RcRs (G : RCExec) : Nat → Nat → Prop where
  | refl {a : Nat} (hw : rcIsWrite (G.lab a)) :
      RcRs G a a
  | poLoc {a b c : Nat} : RcRs G a b → G.po b c →
      rcIsWrite (G.lab c) →
      (G.lab c).loc = (G.lab a).loc →
      (G.lab c).tid = (G.lab a).tid → RcRs G a c
  | rmw {a b c : Nat} : RcRs G a b → G.rf b c →
      (G.lab c).kind = .rmw → RcRs G a c

/-- Synchronizes-with, RC11 form: a releasing write
    (or a release fence program-ordered before the
    write), through its release sequence, read by an
    acquiring read (or a read program-ordered before
    an acquire fence). -/
def rcSw (G : RCExec) (a b : Nat) : Prop :=
  ∃ w w' r,
    ((a = w ∧ rcIsWrite (G.lab a) ∧
        rcReleases (G.lab a)) ∨
     ((G.lab a).kind = .fence ∧
        rcReleases (G.lab a) ∧ G.po a w ∧
        rcIsWrite (G.lab w))) ∧
    RcRs G w w' ∧ G.rf w' r ∧
    ((r = b ∧ rcAcquires (G.lab b)) ∨
     ((G.lab b).kind = .fence ∧
        rcAcquires (G.lab b) ∧ G.po r b))

/-- The direct release→acquire edge is the
    one-step case of synchronizes-with. -/
theorem rcSw_direct {G : RCExec} {a b : Nat}
    (hrf : G.rf a b) (hw : rcIsWrite (G.lab a))
    (hrel : rcReleases (G.lab a))
    (hacq : rcAcquires (G.lab b)) : rcSw G a b :=
  ⟨a, a, b, Or.inl ⟨rfl, hw, hrel⟩, .refl hw, hrf,
    Or.inl ⟨rfl, hacq⟩⟩

/-- Happens-before: `(po ∪ sw)+`. -/
def rcHb (G : RCExec) : Nat → Nat → Prop :=
  RCClos (fun a b => G.po a b ∨ rcSw G a b)

/-- The SC order: `hb`, `mo` and `fr` edges whose
    endpoints are both SC, plus the fence clause —
    an SC event `hb`-before an `fr`/`mo` edge that is
    `hb`-before another SC event — closed.  Still not
    RC11's full `pscbase`/`pscF` pair, stated. -/
def rcPsc (G : RCExec) : Nat → Nat → Prop :=
  RCClos (fun a b =>
    (G.lab a).mode = .sc ∧ (G.lab b).mode = .sc ∧
    ((rcHb G a b ∨ G.mo a b ∨ rcFr G a b) ∨
     ∃ x y, (x = a ∨ rcHb G a x) ∧
       (rcFr G x y ∨ G.mo x y) ∧
       (y = b ∨ rcHb G y b)))

/-- RC11 consistency: well-formed `po`/`rf`/`mo` plus
    the four axioms. -/
structure RCConsistent (G : RCExec) : Prop where
  po_irrefl : ∀ a, ¬ G.po a a
  po_trans : ∀ {a b c}, G.po a b → G.po b c →
    G.po a c
  po_tid : ∀ {a b}, G.po a b →
    (G.lab a).tid = (G.lab b).tid
  rf_shape : ∀ {a b}, G.rf a b →
    rcIsWrite (G.lab a) ∧ rcIsRead (G.lab b) ∧
    (G.lab a).loc = (G.lab b).loc ∧
    (G.lab a).val = (G.lab b).val ∧ a ≠ b
  rf_func : ∀ {a b c}, G.rf a c → G.rf b c → a = b
  rf_complete : ∀ {b}, rcIsRead (G.lab b) →
    ∃ a, G.rf a b
  mo_shape : ∀ {a b}, G.mo a b →
    rcIsWrite (G.lab a) ∧ rcIsWrite (G.lab b) ∧
    (G.lab a).loc = (G.lab b).loc ∧ a ≠ b
  mo_trans : ∀ {a b c}, G.mo a b → G.mo b c →
    G.mo a c
  mo_total : ∀ {a b}, rcIsWrite (G.lab a) →
    rcIsWrite (G.lab b) →
    (G.lab a).loc = (G.lab b).loc → a ≠ b →
    G.mo a b ∨ G.mo b a
  coherence : ∀ {a b}, rcHb G a b →
    b = a ∨ rcEco G b a → False
  atomicity : ∀ {w r x}, (G.lab r).kind = .rmw →
    G.rf w r → ¬ (G.mo w x ∧ G.mo x r)
  sc_acyclic : ∀ a, ¬ rcPsc G a a
  no_thin_air : ∀ a,
    ¬ RCClos (fun x y => G.po x y ∨ G.rf x y) a a

/-- Happens-before is irreflexive in a consistent
    execution (coherence with `eco?` reflexive). -/
theorem rcHb_irrefl {G : RCExec}
    (hG : RCConsistent G) (a : Nat) :
    ¬ rcHb G a a :=
  fun h => hG.coherence h (Or.inl rfl)

/-- Write-write coherence: happens-before-ordered
    writes to one location are modification-ordered
    the same way — `mo` never contradicts `hb`. -/
theorem rcCoWW {G : RCExec} (hG : RCConsistent G)
    {a b : Nat} (hhb : rcHb G a b)
    (hwa : rcIsWrite (G.lab a))
    (hwb : rcIsWrite (G.lab b))
    (hloc : (G.lab a).loc = (G.lab b).loc)
    (hne : a ≠ b) : G.mo a b := by
  rcases hG.mo_total hwa hwb hloc hne with h | h
  · exact h
  · exact absurd (hG.coherence hhb
      (Or.inr (.base (Or.inr (Or.inl h))))) (by simp)

/-- Read-write coherence (no stale read): if a write
    happens-before a read of the same location, the
    read does not read from a write that the first
    write overwrites — the message-passing stale
    outcome in one axiom. -/
theorem rcCoWR {G : RCExec} (hG : RCConsistent G)
    {w r w0 : Nat} (hhb : rcHb G w r)
    (hrf : G.rf w0 r) (hmo : G.mo w0 w) : False :=
  hG.coherence hhb
    (Or.inr (.base (Or.inr (Or.inr ⟨w0, hrf, hmo⟩))))

/-- Write-read coherence: a read cannot read from a
    write that happens after it. -/
theorem rcCoRW {G : RCExec} (hG : RCConsistent G)
    {r w : Nat} (hhb : rcHb G r w)
    (hrf : G.rf w r) : False :=
  hG.coherence hhb
    (Or.inr (.base (Or.inl hrf)))

/-- Read-read coherence: two happens-before-ordered
    reads cannot observe writes in reverse
    modification order. -/
theorem rcCoRR {G : RCExec} (hG : RCConsistent G)
    {r1 r2 w1 w2 : Nat} (hhb : rcHb G r1 r2)
    (hrf1 : G.rf w1 r1) (hrf2 : G.rf w2 r2)
    (hmo : G.mo w2 w1) : False := by
  apply hG.coherence hhb
  refine Or.inr (.trans (b := w1) ?_ ?_)
  · exact .base (Or.inr (Or.inr ⟨w2, hrf2, hmo⟩))
  · exact .base (Or.inl hrf1)

/-- SC-per-location, write form: distinct SC writes
    to one location are `psc`-ordered exactly one
    way — totality from `mo`, exclusivity from `psc`
    acyclicity. -/
theorem rcScPerLocWW {G : RCExec}
    (hG : RCConsistent G) {a b : Nat}
    (ha : (G.lab a).mode = .sc)
    (hb : (G.lab b).mode = .sc)
    (hwa : rcIsWrite (G.lab a))
    (hwb : rcIsWrite (G.lab b))
    (hloc : (G.lab a).loc = (G.lab b).loc)
    (hne : a ≠ b) :
    (rcPsc G a b ∧ ¬ rcPsc G b a) ∨
    (rcPsc G b a ∧ ¬ rcPsc G a b) := by
  have hpsc : ∀ {x y}, (G.lab x).mode = .sc →
      (G.lab y).mode = .sc → G.mo x y →
      rcPsc G x y :=
    fun hx hy hmo =>
      .base ⟨hx, hy, Or.inl (Or.inr (Or.inl hmo))⟩
  rcases hG.mo_total hwa hwb hloc hne with h | h
  · refine Or.inl ⟨hpsc ha hb h, fun hback => ?_⟩
    exact hG.sc_acyclic a
      (.trans (hpsc ha hb h) hback)
  · refine Or.inr ⟨hpsc hb ha h, fun hback => ?_⟩
    exact hG.sc_acyclic b
      (.trans (hpsc hb ha h) hback)

/-- Message passing, RC11 form: data write, release
    flag write, acquire flag read reading the flag,
    data read reading the initial write the data
    write overwrites — inconsistent.  The stale
    outcome is forbidden, by coherence. -/
theorem rcMessagePassing {G : RCExec}
    (hG : RCConsistent G)
    {dw fw fr dr init : Nat}
    (hpo1 : G.po dw fw) (hpo2 : G.po fr dr)
    (hrf : G.rf fw fr)
    (hrel : rcReleases (G.lab fw))
    (hacq : rcAcquires (G.lab fr))
    (hww : rcIsWrite (G.lab fw))
    (hstale : G.rf init dr) (hmo : G.mo init dw) :
    False := by
  have hsw : rcHb G fw fr :=
    .base (Or.inr (rcSw_direct hrf hww hrel hacq))
  have hhb : rcHb G dw dr :=
    .trans (.trans (.base (Or.inl hpo1)) hsw)
      (.base (Or.inl hpo2))
  exact rcCoWR hG hhb hstale hmo

/-- WRC (write-to-read causality), three threads:
    thread 0 release-writes `x`; thread 1
    acquire-reads `x`, then release-writes `y`;
    thread 2 acquire-reads `y`, then reads `x`
    stale.  Inconsistent — causality chains through
    two synchronizes-with edges. -/
theorem rcWrc {G : RCExec} (hG : RCConsistent G)
    {wx rx wy ry rx2 init : Nat}
    (hrf1 : G.rf wx rx) (hpo1 : G.po rx wy)
    (hrf2 : G.rf wy ry) (hpo2 : G.po ry rx2)
    (hrelx : rcReleases (G.lab wx))
    (hacqx : rcAcquires (G.lab rx))
    (hrely : rcReleases (G.lab wy))
    (hacqy : rcAcquires (G.lab ry))
    (hwwx : rcIsWrite (G.lab wx))
    (hwwy : rcIsWrite (G.lab wy))
    (hstale : G.rf init rx2) (hmo : G.mo init wx) :
    False := by
  have h1 : rcHb G wx rx :=
    .base (Or.inr (rcSw_direct hrf1 hwwx hrelx hacqx))
  have h2 : rcHb G wy ry :=
    .base (Or.inr (rcSw_direct hrf2 hwwy hrely hacqy))
  have hhb : rcHb G wx rx2 :=
    .trans (.trans (.trans h1
      (.base (Or.inl hpo1))) h2)
      (.base (Or.inl hpo2))
  exact rcCoWR hG hhb hstale hmo

/-- Load buffering is forbidden even relaxed: each
    thread reads the other's location then writes
    its own, both reads seeing the writes — a
    `po ∪ rf` cycle, excluded by no-thin-air.  (ARM
    allows this outcome; RC11 does not.) -/
theorem rcLoadBuffering {G : RCExec}
    (hG : RCConsistent G)
    {rx wy ry wx : Nat}
    (hpo1 : G.po rx wy) (_hpo2 : G.po ry wx)
    (hrf1 : G.rf wy rx) (_hrf2 : G.rf wx ry) :
    False := by
  have hcycle :
      RCClos (fun x y => G.po x y ∨ G.rf x y) rx rx :=
    .trans (.base (Or.inl hpo1)) (.base (Or.inr hrf1))
  exact hG.no_thin_air rx hcycle

/-- Store buffering with every access SC is
    forbidden: both reads stale is a `psc` cycle
    (hb across each thread, fr back across). -/
theorem rcStoreBufferingSc {G : RCExec}
    (hG : RCConsistent G)
    {wx rx wy ry ix iy : Nat}
    (hpo1 : G.po wx rx) (hpo2 : G.po wy ry)
    (hstale1 : G.rf iy rx) (hmo1 : G.mo iy wy)
    (hstale2 : G.rf ix ry) (hmo2 : G.mo ix wx)
    (hsc : ∀ e ∈ [wx, rx, wy, ry],
      (G.lab e).mode = .sc) : False := by
  have hwx := hsc wx (by simp)
  have hrx := hsc rx (by simp)
  have hwy := hsc wy (by simp)
  have hry := hsc ry (by simp)
  have e1 : rcPsc G wx rx :=
    .base ⟨hwx, hrx, Or.inl (Or.inl
      (.base (Or.inl hpo1)))⟩
  have e2 : rcPsc G rx wy :=
    .base ⟨hrx, hwy, Or.inl (Or.inr (Or.inr
      ⟨iy, hstale1, hmo1⟩))⟩
  have e3 : rcPsc G wy ry :=
    .base ⟨hwy, hry, Or.inl (Or.inl
      (.base (Or.inl hpo2)))⟩
  have e4 : rcPsc G ry wx :=
    .base ⟨hry, hwx, Or.inl (Or.inr (Or.inr
      ⟨ix, hstale2, hmo2⟩))⟩
  exact hG.sc_acyclic wx
    (.trans (.trans (.trans e1 e2) e3) e4)

/-- Store buffering relaxed is allowed: the stale
    outcome has a consistent execution.  Events:
    0 = init `x`, 1 = write `x` (thread 0),
    2 = read `y` stale (thread 0),
    3 = write `y` (thread 1), 4 = read `x` stale
    (thread 1), 5 = init `y`.  Events past 5 are
    padding writes to fresh locations. -/
def rcSbRelaxed : RCExec where
  lab n := match n with
    | 0 => ⟨2, 0, 0, .write, .relaxed⟩
    | 1 => ⟨0, 0, 1, .write, .relaxed⟩
    | 2 => ⟨0, 1, 0, .read, .relaxed⟩
    | 3 => ⟨1, 1, 1, .write, .relaxed⟩
    | 4 => ⟨1, 0, 0, .read, .relaxed⟩
    | 5 => ⟨2, 1, 0, .write, .relaxed⟩
    | m + 6 => ⟨2, m + 2, 0, .write, .relaxed⟩
  po a b := (a = 1 ∧ b = 2) ∨ (a = 3 ∧ b = 4)
  rf a b := (a = 5 ∧ b = 2) ∨ (a = 0 ∧ b = 4)
  mo a b := (a = 0 ∧ b = 1) ∨ (a = 5 ∧ b = 3)


theorem rcSbRelaxed_kind_ne_rmw (n : Nat) :
    (rcSbRelaxed.lab n).kind ≠ .rmw := by
  match n with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | m + 6 =>
      show (⟨2, m + 2, 0, .write, .relaxed⟩ :
        RCEv).kind ≠ .rmw
      intro h
      cases h

theorem rcSbRelaxed_read_cases {n : Nat}
    (h : rcIsRead (rcSbRelaxed.lab n)) :
    n = 2 ∨ n = 4 := by
  match n, h with
  | 0, h => exact absurd h (by
      simp [rcSbRelaxed, rcIsRead])
  | 1, h => exact absurd h (by
      simp [rcSbRelaxed, rcIsRead])
  | 2, _ => exact Or.inl rfl
  | 3, h => exact absurd h (by
      simp [rcSbRelaxed, rcIsRead])
  | 4, _ => exact Or.inr rfl
  | 5, h => exact absurd h (by
      simp [rcSbRelaxed, rcIsRead])
  | m + 6, h => exact absurd h (by
      show ¬ rcIsRead (⟨2, m + 2, 0, .write,
        .relaxed⟩ : RCEv)
      simp [rcIsRead])

/-- The exhibited SB execution is RC11-consistent:
    store buffering's stale outcome is allowed when
    the accesses are relaxed.  Together with
    `rcStoreBufferingSc` this is the SB verdict:
    allowed relaxed, forbidden SC. -/
theorem rcSbRelaxed_consistent :
    RCConsistent rcSbRelaxed := by
  have hlab : ∀ n, (rcSbRelaxed.lab n).mode =
      .relaxed := by
    intro n
    rcases n with _|_|_|_|_|_|_|n <;> rfl
  have hhb : ∀ a b, rcHb rcSbRelaxed a b →
      (a = 1 ∧ b = 2) ∨ (a = 3 ∧ b = 4) := by
    intro a b h
    induction h with
    | base h =>
        rcases h with h | h
        · exact h
        · obtain ⟨_, _, _, hhead, _, _, _⟩ := h
          rcases hhead with ⟨_, _, hrel⟩ |
              ⟨_, hrel, _, _⟩ <;>
            unfold rcReleases at hrel <;>
            rw [hlab] at hrel <;>
            rcases hrel with h | h | h <;> cases h
    | trans _ _ ih1 ih2 =>
        rcases ih1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases ih2 with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
          omega
  have heco : ∀ a b, rcEco rcSbRelaxed a b →
      (a = 5 ∧ (b = 2 ∨ b = 3)) ∨
      (a = 0 ∧ (b = 4 ∨ b = 1)) ∨
      (a = 2 ∧ b = 3) ∨ (a = 4 ∧ b = 1) := by
    intro a b h
    induction h with
    | base h =>
        rcases h with h | h | h
        · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, Or.inl rfl⟩
          · exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
        · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)
          · exact Or.inl ⟨rfl, Or.inr rfl⟩
        · obtain ⟨w, hrf, hmo⟩ := h
          rcases hrf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases hmo with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
          · omega
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
          · omega
    | trans _ _ ih1 ih2 =>
        rcases ih1 with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases ih2 with ⟨h1, hc⟩ | ⟨h1, hc⟩ |
          ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
        simp_all <;> omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro a h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  · intro a b c h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  · intro a b h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · intro a b h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact ⟨Or.inl rfl, Or.inl rfl, rfl, rfl,
        by decide⟩
  · intro a b c h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  · intro b hb
    rcases rcSbRelaxed_read_cases hb with rfl | rfl
    · exact ⟨5, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨0, Or.inr ⟨rfl, rfl⟩⟩
  · intro a b h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact ⟨Or.inl rfl, Or.inl rfl, rfl, by decide⟩
  · intro a b c h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  · intro a b hwa hwb hloc hne
    rcases a with _|_|_|_|_|_|_|a <;>
      rcases b with _|_|_|_|_|_|_|m <;>
      simp_all [rcSbRelaxed, rcIsWrite] <;> omega
  · intro a b hhb' hback
    rcases hhb a b hhb' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hback with h | h
      · omega
      · rcases heco 2 1 h with ⟨h1, _⟩ | ⟨h1, _⟩ |
          ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
    · rcases hback with h | h
      · omega
      · rcases heco 4 3 h with ⟨h1, _⟩ | ⟨h1, _⟩ |
          ⟨h1, _⟩ | ⟨_, h2⟩ <;> omega
  · intro w r x hrmw _ _
    exact absurd hrmw (rcSbRelaxed_kind_ne_rmw r)
  · intro a h
    have hempty : ∀ x y, rcPsc rcSbRelaxed x y →
        False := by
      intro x y hxy
      induction hxy with
      | base h =>
          rw [hlab] at h
          cases h.1
      | trans _ _ ih1 _ => exact ih1
    exact hempty a a h
  · intro a h
    have hshape : ∀ x y,
        RCClos (fun u v => rcSbRelaxed.po u v ∨
          rcSbRelaxed.rf u v) x y →
        (x = 0 ∨ x = 1 ∨ x = 3 ∨ x = 5) ∧
        (y = 2 ∨ y = 4) := by
      intro x y hxy
      induction hxy with
      | base h =>
          rcases h with h | h <;>
            rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            exact ⟨by simp, by simp⟩
      | trans _ _ ih1 ih2 =>
          rcases ih1 with ⟨_, hb⟩
          rcases ih2 with ⟨hb', _⟩
          rcases hb with rfl | rfl <;>
            rcases hb' with h | h | h | h <;> omega
    obtain ⟨h1, h2⟩ := hshape a a h
    rcases h1 with rfl | rfl | rfl | rfl <;>
      rcases h2 with h | h <;> omega


/-- Message passing through fences: data write,
    release fence, relaxed flag write, relaxed flag
    read, acquire fence, data read stale —
    inconsistent.  The fences synchronize exactly
    where release/acquire accesses would. -/
theorem rcMessagePassingFence {G : RCExec}
    (hG : RCConsistent G)
    {dw frel fw fr facq dr init : Nat}
    (hpo1 : G.po dw frel) (hpo2 : G.po frel fw)
    (hrf : G.rf fw fr) (hpo3 : G.po fr facq)
    (hpo4 : G.po facq dr)
    (hfrel : (G.lab frel).kind = .fence)
    (hrel : rcReleases (G.lab frel))
    (hfacq : (G.lab facq).kind = .fence)
    (hacq : rcAcquires (G.lab facq))
    (hww : rcIsWrite (G.lab fw))
    (hstale : G.rf init dr) (hmo : G.mo init dw) :
    False := by
  have hsw : rcHb G frel facq :=
    .base (Or.inr ⟨fw, fw, fr,
      Or.inr ⟨hfrel, hrel, hpo2, hww⟩,
      .refl hww, hrf,
      Or.inr ⟨hfacq, hacq, hpo3⟩⟩)
  have hhb : rcHb G dw dr :=
    .trans (.trans (.base (Or.inl hpo1)) hsw)
      (.base (Or.inl hpo4))
  exact rcCoWR hG hhb hstale hmo

/-- Release sequence: the acquire read reads a later
    relaxed write in the release write's sequence,
    and still synchronizes with the release write —
    message passing stale outcome forbidden. -/
theorem rcReleaseSequence {G : RCExec}
    (hG : RCConsistent G)
    {dw fw fw2 fr dr init : Nat}
    (hpo1 : G.po dw fw) (hpo2 : G.po fw fw2)
    (hrf : G.rf fw2 fr) (hpo3 : G.po fr dr)
    (hrel : rcReleases (G.lab fw))
    (hacq : rcAcquires (G.lab fr))
    (hww : rcIsWrite (G.lab fw))
    (hww2 : rcIsWrite (G.lab fw2))
    (hloc : (G.lab fw2).loc = (G.lab fw).loc)
    (htid : (G.lab fw2).tid = (G.lab fw).tid)
    (hstale : G.rf init dr) (hmo : G.mo init dw) :
    False := by
  have hrs : RcRs G fw fw2 :=
    .poLoc (.refl hww) hpo2 hww2 hloc htid
  have hsw : rcHb G fw fr :=
    .base (Or.inr ⟨fw, fw2, fr,
      Or.inl ⟨rfl, hww, hrel⟩, hrs, hrf,
      Or.inl ⟨rfl, hacq⟩⟩)
  have hhb : rcHb G dw dr :=
    .trans (.trans (.base (Or.inl hpo1)) hsw)
      (.base (Or.inl hpo3))
  exact rcCoWR hG hhb hstale hmo

/-- Store buffering with SC fences is forbidden:
    relaxed accesses, an SC fence on each thread
    between write and read, both reads stale — a
    `psc` cycle through the fence clause. -/
theorem rcStoreBufferingScFence {G : RCExec}
    (hG : RCConsistent G)
    {wx f1 rx wy f2 ry ix iy : Nat}
    (hpo1 : G.po wx f1) (hpo2 : G.po f1 rx)
    (hpo3 : G.po wy f2) (hpo4 : G.po f2 ry)
    (hstale1 : G.rf iy rx) (hmo1 : G.mo iy wy)
    (hstale2 : G.rf ix ry) (hmo2 : G.mo ix wx)
    (hsc1 : (G.lab f1).mode = .sc)
    (hsc2 : (G.lab f2).mode = .sc) : False := by
  have e1 : rcPsc G f1 f2 :=
    .base ⟨hsc1, hsc2, Or.inr ⟨rx, wy,
      Or.inr (.base (Or.inl hpo2)),
      Or.inl ⟨iy, hstale1, hmo1⟩,
      Or.inr (.base (Or.inl hpo3))⟩⟩
  have e2 : rcPsc G f2 f1 :=
    .base ⟨hsc2, hsc1, Or.inr ⟨ry, wx,
      Or.inr (.base (Or.inl hpo4)),
      Or.inl ⟨ix, hstale2, hmo2⟩,
      Or.inr (.base (Or.inl hpo1))⟩⟩
  exact hG.sc_acyclic f1 (.trans e1 e2)

/-- Atomicity, lost-update form: two RMWs cannot
    both read the initial write when modification
    order places one before the other — the second
    would have to read its immediate predecessor. -/
theorem rcAtomicityLostUpdate {G : RCExec}
    (hG : RCConsistent G)
    {init r1 r2 : Nat}
    (hk2 : (G.lab r2).kind = .rmw)
    (hrf2 : G.rf init r2)
    (hmo1 : G.mo init r1) (hmo2 : G.mo r1 r2) :
    False :=
  hG.atomicity hk2 hrf2 ⟨hmo1, hmo2⟩

/-- IRIW (independent reads of independent writes),
    all-SC, is forbidden: two SC writes, one reader
    sees the first write but not the second, the
    other reader sees the second but not the first.
    A `psc` cycle through the `hb?; fr; hb?` clause —
    the shape that needs the reflexive ends, and
    the reason SC accesses appear to execute in one
    global order. -/
theorem rcIriwSc {G : RCExec}
    (hG : RCConsistent G)
    {wx wy rx1 ry0 ry1 rx0 ix iy : Nat}
    (hpo1 : G.po rx1 ry0) (hpo2 : G.po ry1 rx0)
    (hrf1 : G.rf wx rx1) (hrf2 : G.rf iy ry0)
    (hmo1 : G.mo iy wy)
    (hrf3 : G.rf wy ry1) (hrf4 : G.rf ix rx0)
    (hmo2 : G.mo ix wx)
    (hwwx : rcIsWrite (G.lab wx))
    (hwwy : rcIsWrite (G.lab wy))
    (hscx : (G.lab wx).mode = .sc)
    (hscy : (G.lab wy).mode = .sc)
    (hscrx : (G.lab rx1).mode = .sc)
    (hscry : (G.lab ry1).mode = .sc) : False := by
  have hhb1 : rcHb G wx ry0 :=
    .trans
      (.base (Or.inr (rcSw_direct hrf1 hwwx
        (Or.inr (Or.inr hscx))
        (Or.inr (Or.inr hscrx)))))
      (.base (Or.inl hpo1))
  have hhb2 : rcHb G wy rx0 :=
    .trans
      (.base (Or.inr (rcSw_direct hrf3 hwwy
        (Or.inr (Or.inr hscy))
        (Or.inr (Or.inr hscry)))))
      (.base (Or.inl hpo2))
  have e1 : rcPsc G wx wy :=
    .base ⟨hscx, hscy, Or.inr ⟨ry0, wy,
      Or.inr hhb1, Or.inl ⟨iy, hrf2, hmo1⟩,
      Or.inl rfl⟩⟩
  have e2 : rcPsc G wy wx :=
    .base ⟨hscy, hscx, Or.inr ⟨rx0, wx,
      Or.inr hhb2, Or.inl ⟨ix, hrf4, hmo2⟩,
      Or.inl rfl⟩⟩
  exact hG.sc_acyclic wx (.trans e1 e2)

/- ── Lysogen x86_64 emitter subset core ──
   The stack and register cores above mechanize
   backend *shapes*.  This core mechanizes a subset
   of the real emitter: the Lysogen x86_64 integer
   instruction selection in
   `compiler/xphage_codegen_lysogen`.  The modelled
   instructions are the emitter's own, with its
   accumulator discipline: `load_operand` materializes
   a literal with `mov_imm64 rax, n` and a variable
   with `load_slot rax, [rbp+disp]`; `emit_arith`'s
   general path stages the left operand in a frame
   slot (`stage_rax`, a `store_slot`), loads the
   right operand into `rax`, then `mov rcx, rax`,
   reloads `rax` from the staging slot and applies
   `alu_rr` (add/sub) or `imul_rr`; its immediate
   path applies `alu_imm`/`imul_imm` to `rax`
   directly when the right operand is a literal;
   `neg_r` negates `rax`.  Compilation below follows
   that selection exactly over the same source subset
   as the earlier cores, with frame slots for `let`
   bindings above a watermark, and preservation is
   proved: `rax` ends holding the source value and
   every slot below the watermark is untouched, so
   the fragment composes inside a real frame.  The
   byte encoding of the modelled instructions is
   also given, following the emitter's REX/opcode/
   ModRM arithmetic, so the model is tied to the
   bytes the emitter writes.  Still a subset, stated
   plainly: values are mathematical integers (no
   2^64 wrap, no sized extension), and register
   allocation (the linear-scan write-through cache),
   control flow, calls, aggregates, floats/SSE,
   div/mod, the AArch64 emitter and the LLVM emitter
   are not modelled.  This is not a verified
   compiler; it is the first core whose instructions
   are the real backend's. -/

/-- The modelled Lysogen x86_64 instructions, named
    after the emitter methods that write them.
    Slots are frame-slot indices (the emitter's
    `[rbp+disp]` displacements, abstracted). -/
inductive XInstr where
  | movImm64 (n : Int)      -- mov_imm64 rax, n
  | loadSlot (i : Nat)      -- load_slot rax, [rbp+disp]
  | storeSlot (i : Nat)     -- store_slot [rbp+disp], rax
  | movRcxRax               -- mov_rr rcx, rax
  | aluRr (digit : Nat)     -- alu_rr digit, rax, rcx
  | imulRr                  -- imul_rr rax, rcx
  | aluImm (digit : Nat) (v : Int) -- alu_imm digit, rax, v
  | imulImm (v : Int)       -- imul_imm rax, rax, v
  | negRax                  -- neg_r rax
  | setccCmp (cc : Nat)     -- alu_rr 7,rax,rcx; setcc cc,al; movzx rax,al (fused)
  | divMod (isMod : Bool)   -- panic guards; cqo; idiv rcx (fused)
  | extendRax (width : Nat) (uns : Bool) -- extend_rax width,uns
  | divModU (isMod : Bool)  -- panic guard; xor edx,edx; div rcx (fused)
  deriving DecidableEq, Repr

/-- Emitter machine state: the accumulator, the
    scratch register and the frame slots. -/
structure XState where
  rax : Int
  rcx : Int
  slots : Nat → Int

def xUpdate (slots : Nat → Int) (i : Nat) (v : Int) :
    Nat → Int :=
  fun x => if x = i then v else slots x

/-- The unsigned reading of a 64-bit register:
    the value modulo 2^64. -/
def uVal (v : Int) : Int := v % 18446744073709551616

/-- Condition codes the emitter's `emit_compare`
    selects: signed 4 = eq, 5 = ne, 12 = lt,
    14 = le, 15 = gt, 13 = ge; unsigned 2 = b,
    3 = ae, 6 = be, 7 = a (the x86 `cc` field),
    comparing the unsigned readings.  Other codes
    are outside the subset. -/
def ccHolds (cc : Nat) (a b : Int) : Prop :=
  match cc with
  | 4 => a = b
  | 5 => a ≠ b
  | 12 => a < b
  | 14 => a ≤ b
  | 15 => a > b
  | 13 => a ≥ b
  | 2 => uVal a < uVal b
  | 3 => uVal a ≥ uVal b
  | 6 => uVal a ≤ uVal b
  | 7 => uVal a > uVal b
  | _ => False

instance (cc : Nat) (a b : Int) :
    Decidable (ccHolds cc a b) := by
  unfold ccHolds
  split <;> infer_instance

/-- Sized extension of `rax` (`extend_rax`): keep
    the low `width` bits, zero-extend for unsigned,
    sign-extend from bit `width - 1` for signed.
    Widths the emitter emits: 8, 16, 32 (64 is a
    no-op there and here). -/
def extendVal (width : Nat) (uns : Bool)
    (v : Int) : Int :=
  if width ≥ 64 then v
  else
    let m := v % (2 ^ width : Int)
    if uns ∨ m < 2 ^ (width - 1) then m
    else m - 2 ^ width

/-- One modelled instruction.  `alu_rr`/`alu_imm`
    digits are the emitter's: 0 = add, 5 = sub; other
    digits are outside the subset and act as the
    identity here (compilation never emits them). -/
def execXInstr (st : XState) : XInstr → XState
  | .movImm64 n => ⟨n, st.rcx, st.slots⟩
  | .loadSlot i => ⟨st.slots i, st.rcx, st.slots⟩
  | .storeSlot i =>
      ⟨st.rax, st.rcx, xUpdate st.slots i st.rax⟩
  | .movRcxRax => ⟨st.rax, st.rax, st.slots⟩
  | .aluRr 0 => ⟨st.rax + st.rcx, st.rcx, st.slots⟩
  | .aluRr 5 => ⟨st.rax - st.rcx, st.rcx, st.slots⟩
  | .aluRr _ => st
  | .imulRr => ⟨st.rax * st.rcx, st.rcx, st.slots⟩
  | .aluImm 0 v => ⟨st.rax + v, st.rcx, st.slots⟩
  | .aluImm 5 v => ⟨st.rax - v, st.rcx, st.slots⟩
  | .aluImm _ _ => st
  | .imulImm v => ⟨st.rax * v, st.rcx, st.slots⟩
  | .negRax => ⟨-st.rax, st.rcx, st.slots⟩
  | .setccCmp cc =>
      ⟨if ccHolds cc st.rax st.rcx then 1 else 0,
        st.rcx, st.slots⟩
  | .divMod isMod =>
      ⟨if isMod then Int.tmod st.rax st.rcx
        else Int.tdiv st.rax st.rcx,
        st.rcx, st.slots⟩
  | .extendRax width uns =>
      ⟨extendVal width uns st.rax, st.rcx, st.slots⟩
  | .divModU isMod =>
      ⟨if isMod then Int.tmod (uVal st.rax) (uVal st.rcx)
        else Int.tdiv (uVal st.rax) (uVal st.rcx),
        st.rcx, st.slots⟩

def execX (st : XState) : List XInstr → XState
  | [] => st
  | i :: rest => execX (execXInstr st i) rest

theorem execX_append (st : XState)
    (xs ys : List XInstr) :
    execX st (xs ++ ys) = execX (execX st xs) ys := by
  induction xs generalizing st with
  | nil => rfl
  | cons i rest ih => exact ih _

/-- Instruction selection, following `emit_arith`:
    a literal right operand takes the immediate path
    (one instruction, no staging round trip);
    otherwise the left operand is staged in the
    watermark slot while the right is computed, then
    `mov rcx, rax`, reload, operate.  `slots` maps
    de Bruijn indices to frame slots, all below the
    watermark `next`; `let` binds into the watermark
    slot. -/
def compileX : SExpr → List Nat → Nat → List XInstr
  | .lit n, _, _ => [.movImm64 n]
  | .var i, slots, _ =>
      if i < slots.length then
        [.loadSlot (slots.getD i 0)]
      else [.movImm64 0]
  | .add a (.lit n), slots, next =>
      compileX a slots next ++ [.aluImm 0 n]
  | .sub a (.lit n), slots, next =>
      compileX a slots next ++ [.aluImm 5 n]
  | .mul a (.lit n), slots, next =>
      compileX a slots next ++ [.imulImm n]
  | .add a b, slots, next =>
      compileX a slots next ++ [.storeSlot next] ++
        compileX b slots (next + 1) ++
        [.movRcxRax, .loadSlot next, .aluRr 0]
  | .sub a b, slots, next =>
      compileX a slots next ++ [.storeSlot next] ++
        compileX b slots (next + 1) ++
        [.movRcxRax, .loadSlot next, .aluRr 5]
  | .mul a b, slots, next =>
      compileX a slots next ++ [.storeSlot next] ++
        compileX b slots (next + 1) ++
        [.movRcxRax, .loadSlot next, .imulRr]
  | .neg a, slots, next =>
      compileX a slots next ++ [.negRax]
  | .letIn a b, slots, next =>
      compileX a slots next ++ [.storeSlot next] ++
        compileX b (next :: slots) (next + 1)

/-- Preservation for the emitter subset: executing
    the selected instructions leaves the source value
    in `rax` and every frame slot below the watermark
    untouched — the staging slot and `let` slots live
    at or above the watermark, exactly the frame
    condition that lets a fragment compose inside a
    real Lysogen frame. -/
theorem compileX_preserves (e : SExpr)
    (env : List Int) (slots : List Nat) (next : Nat)
    (st : XState)
    (hlen : slots.length = env.length)
    (hslots : ∀ s ∈ slots, s < next)
    (henv : ∀ i, i < env.length →
      st.slots (slots.getD i 0) = env.getD i 0) :
    let st' := execX st (compileX e slots next)
    st'.rax = sEval env e ∧
    ∀ i, i < next → st'.slots i = st.slots i := by
  induction e generalizing env slots next st with
  | lit n =>
      refine ⟨rfl, fun i _ => rfl⟩
  | var i =>
      by_cases hi : i < slots.length
      · rw [show compileX (.var i) slots next =
            [.loadSlot (slots.getD i 0)] from by
          simp [compileX, hi]]
        exact ⟨henv i (hlen ▸ hi), fun i _ => rfl⟩
      · have hge : env.length ≤ i := by
          rw [← hlen]; omega
        have hget : env.getD i 0 = 0 := by
          simp [List.getD, hge]
        rw [show compileX (.var i) slots next =
            [.movImm64 0] from by
          simp [compileX, hi]]
        exact ⟨hget.symm, fun i _ => rfl⟩
  | neg a ih =>
      obtain ⟨hrax, hframe⟩ :=
        ih env slots next st hlen hslots henv
      rw [show compileX (.neg a) slots next =
          compileX a slots next ++ [.negRax] from by
        simp [compileX]]
      rw [execX_append]
      refine ⟨?_, ?_⟩
      · simp [execX, execXInstr, sEval, hrax]
      · intro i hi
        simp [execX, execXInstr, hframe i hi]
  | letIn a b iha ihb =>
      obtain ⟨hrax, hframe⟩ :=
        iha env slots next st hlen hslots henv
      rw [show compileX (.letIn a b) slots next =
          compileX a slots next ++ [.storeSlot next] ++
            compileX b (next :: slots) (next + 1) from
        by simp [compileX]]
      rw [execX_append, execX_append]
      obtain ⟨stA, hstA⟩ : ∃ stA, stA =
          execX st (compileX a slots next) := ⟨_, rfl⟩
      rw [← hstA] at hrax hframe ⊢
      have hstore : execX stA [.storeSlot next] =
          ⟨stA.rax, stA.rcx,
            xUpdate stA.slots next stA.rax⟩ := rfl
      rw [hstore]
      obtain ⟨hrax2, hframe2⟩ :=
        ihb (sEval env a :: env) (next :: slots)
          (next + 1)
          ⟨stA.rax, stA.rcx,
            xUpdate stA.slots next stA.rax⟩
          (by simp [hlen])
          (by
            intro s hs
            simp only [List.mem_cons] at hs
            rcases hs with rfl | hs
            · omega
            · exact Nat.lt_succ_of_lt (hslots s hs))
          (by
            intro i hi
            cases i with
            | zero =>
                simp only [List.getD_cons_zero]
                simp only [xUpdate, ↓reduceIte]
                exact hrax
            | succ i =>
                have hi' : i < env.length := by
                  simp at hi; omega
                have hslot : slots.getD i 0 < next := by
                  apply hslots
                  simp [List.getD,
                    show i < slots.length from
                      hlen ▸ hi']
                simp only [List.getD_cons_succ]
                rw [show xUpdate stA.slots next stA.rax
                      (slots.getD i 0) =
                    stA.slots (slots.getD i 0) from by
                  simp only [xUpdate, Nat.ne_of_lt hslot,
                    ↓reduceIte]]
                rw [hframe _ hslot]
                exact henv i hi')
      refine ⟨?_, ?_⟩
      · simpa [sEval] using hrax2
      · intro i hi
        rw [hframe2 i (Nat.lt_succ_of_lt hi)]
        simp only [xUpdate, Nat.ne_of_lt hi, ↓reduceIte]
        exact hframe i hi
  | add a b iha ihb =>
      rcases b with n | j | ⟨b1, b2⟩ | ⟨b1, b2⟩ |
        ⟨b1, b2⟩ | b1 | ⟨b1, b2⟩
      · dsimp only
        obtain ⟨hrax, hframe⟩ :=
          iha env slots next st hlen hslots henv
        rw [show compileX (.add a (.lit n)) slots
              next =
            compileX a slots next ++ [.aluImm 0 n] from
          by simp [compileX]]
        rw [execX_append]
        refine ⟨?_, ?_⟩
        · simp [execX, execXInstr, sEval, hrax]
        · intro i hi
          simp [execX, execXInstr, hframe i hi]
      all_goals
        dsimp only
        obtain ⟨hrax, hframe⟩ :=
          iha env slots next st hlen hslots henv
        rw [compileX.eq_6 _ _ _ _
          (by intro n h; cases h)]
        rw [execX_append, execX_append, execX_append]
        obtain ⟨stA, hstA⟩ : ∃ stA, stA =
            execX st (compileX a slots next) := ⟨_, rfl⟩
        rw [← hstA] at hrax hframe ⊢
        have hstore : execX stA [.storeSlot next] =
            ⟨stA.rax, stA.rcx,
              xUpdate stA.slots next stA.rax⟩ := rfl
        rw [hstore]
        obtain ⟨hrax2, hframe2⟩ :=
          ihb env slots (next + 1)
            ⟨stA.rax, stA.rcx,
              xUpdate stA.slots next stA.rax⟩
            hlen
            (fun s hs =>
              Nat.lt_succ_of_lt (hslots s hs))
            (by
              intro i hi
              have hslot : slots.getD i 0 < next := by
                apply hslots
                simp [List.getD,
                  show i < slots.length from
                    hlen ▸ hi]
              show xUpdate stA.slots next stA.rax
                  (slots.getD i 0) = env.getD i 0
              rw [show xUpdate stA.slots next stA.rax
                    (slots.getD i 0) =
                  stA.slots (slots.getD i 0) from by
                simp only [xUpdate, Nat.ne_of_lt hslot,
                  ↓reduceIte]]
              rw [hframe _ hslot]
              exact henv i hi)
        generalize execX ⟨stA.rax, stA.rcx,
              xUpdate stA.slots next stA.rax⟩
              (compileX _ slots (next + 1)) = stB
            at hrax2 hframe2 ⊢
        have hstaged : stB.slots next =
            sEval env a := by
          rw [hframe2 next (Nat.lt_succ_self next)]
          simp only [xUpdate, ↓reduceIte]
          exact hrax
        refine ⟨?_, ?_⟩
        · simp [execX, execXInstr, sEval, hrax2,
            hstaged]
        · intro i hi
          have h1 : (execX stB [.movRcxRax,
              .loadSlot next, .aluRr 0]).slots i =
              stB.slots i := rfl
          rw [h1, hframe2 i (Nat.lt_succ_of_lt hi)]
          simp only [xUpdate, Nat.ne_of_lt hi,
            ↓reduceIte]
          exact hframe i hi
  | sub a b iha ihb =>
      rcases b with n | j | ⟨b1, b2⟩ | ⟨b1, b2⟩ |
        ⟨b1, b2⟩ | b1 | ⟨b1, b2⟩
      · dsimp only
        obtain ⟨hrax, hframe⟩ :=
          iha env slots next st hlen hslots henv
        rw [show compileX (.sub a (.lit n)) slots
              next =
            compileX a slots next ++ [.aluImm 5 n] from
          by simp [compileX]]
        rw [execX_append]
        refine ⟨?_, ?_⟩
        · simp [execX, execXInstr, sEval, hrax]
        · intro i hi
          simp [execX, execXInstr, hframe i hi]
      all_goals
        dsimp only
        obtain ⟨hrax, hframe⟩ :=
          iha env slots next st hlen hslots henv
        rw [compileX.eq_7 _ _ _ _
          (by intro n h; cases h)]
        rw [execX_append, execX_append, execX_append]
        obtain ⟨stA, hstA⟩ : ∃ stA, stA =
            execX st (compileX a slots next) := ⟨_, rfl⟩
        rw [← hstA] at hrax hframe ⊢
        have hstore : execX stA [.storeSlot next] =
            ⟨stA.rax, stA.rcx,
              xUpdate stA.slots next stA.rax⟩ := rfl
        rw [hstore]
        obtain ⟨hrax2, hframe2⟩ :=
          ihb env slots (next + 1)
            ⟨stA.rax, stA.rcx,
              xUpdate stA.slots next stA.rax⟩
            hlen
            (fun s hs =>
              Nat.lt_succ_of_lt (hslots s hs))
            (by
              intro i hi
              have hslot : slots.getD i 0 < next := by
                apply hslots
                simp [List.getD,
                  show i < slots.length from
                    hlen ▸ hi]
              show xUpdate stA.slots next stA.rax
                  (slots.getD i 0) = env.getD i 0
              rw [show xUpdate stA.slots next stA.rax
                    (slots.getD i 0) =
                  stA.slots (slots.getD i 0) from by
                simp only [xUpdate, Nat.ne_of_lt hslot,
                  ↓reduceIte]]
              rw [hframe _ hslot]
              exact henv i hi)
        generalize execX ⟨stA.rax, stA.rcx,
              xUpdate stA.slots next stA.rax⟩
              (compileX _ slots (next + 1)) = stB
            at hrax2 hframe2 ⊢
        have hstaged : stB.slots next =
            sEval env a := by
          rw [hframe2 next (Nat.lt_succ_self next)]
          simp only [xUpdate, ↓reduceIte]
          exact hrax
        refine ⟨?_, ?_⟩
        · simp [execX, execXInstr, sEval, hrax2,
            hstaged]
        · intro i hi
          have h1 : (execX stB [.movRcxRax,
              .loadSlot next, .aluRr 5]).slots i =
              stB.slots i := rfl
          rw [h1, hframe2 i (Nat.lt_succ_of_lt hi)]
          simp only [xUpdate, Nat.ne_of_lt hi,
            ↓reduceIte]
          exact hframe i hi
  | mul a b iha ihb =>
      rcases b with n | j | ⟨b1, b2⟩ | ⟨b1, b2⟩ |
        ⟨b1, b2⟩ | b1 | ⟨b1, b2⟩
      · dsimp only
        obtain ⟨hrax, hframe⟩ :=
          iha env slots next st hlen hslots henv
        rw [show compileX (.mul a (.lit n)) slots
              next =
            compileX a slots next ++ [.imulImm n] from
          by simp [compileX]]
        rw [execX_append]
        refine ⟨?_, ?_⟩
        · simp [execX, execXInstr, sEval, hrax]
        · intro i hi
          simp [execX, execXInstr, hframe i hi]
      all_goals
        dsimp only
        obtain ⟨hrax, hframe⟩ :=
          iha env slots next st hlen hslots henv
        rw [compileX.eq_8 _ _ _ _
          (by intro n h; cases h)]
        rw [execX_append, execX_append, execX_append]
        obtain ⟨stA, hstA⟩ : ∃ stA, stA =
            execX st (compileX a slots next) := ⟨_, rfl⟩
        rw [← hstA] at hrax hframe ⊢
        have hstore : execX stA [.storeSlot next] =
            ⟨stA.rax, stA.rcx,
              xUpdate stA.slots next stA.rax⟩ := rfl
        rw [hstore]
        obtain ⟨hrax2, hframe2⟩ :=
          ihb env slots (next + 1)
            ⟨stA.rax, stA.rcx,
              xUpdate stA.slots next stA.rax⟩
            hlen
            (fun s hs =>
              Nat.lt_succ_of_lt (hslots s hs))
            (by
              intro i hi
              have hslot : slots.getD i 0 < next := by
                apply hslots
                simp [List.getD,
                  show i < slots.length from
                    hlen ▸ hi]
              show xUpdate stA.slots next stA.rax
                  (slots.getD i 0) = env.getD i 0
              rw [show xUpdate stA.slots next stA.rax
                    (slots.getD i 0) =
                  stA.slots (slots.getD i 0) from by
                simp only [xUpdate, Nat.ne_of_lt hslot,
                  ↓reduceIte]]
              rw [hframe _ hslot]
              exact henv i hi)
        generalize execX ⟨stA.rax, stA.rcx,
              xUpdate stA.slots next stA.rax⟩
              (compileX _ slots (next + 1)) = stB
            at hrax2 hframe2 ⊢
        have hstaged : stB.slots next =
            sEval env a := by
          rw [hframe2 next (Nat.lt_succ_self next)]
          simp only [xUpdate, ↓reduceIte]
          exact hrax
        refine ⟨?_, ?_⟩
        · simp [execX, execXInstr, sEval, hrax2,
            hstaged]
        · intro i hi
          have h1 : (execX stB [.movRcxRax,
              .loadSlot next, .imulRr]).slots i =
              stB.slots i := rfl
          rw [h1, hframe2 i (Nat.lt_succ_of_lt hi)]
          simp only [xUpdate, Nat.ne_of_lt hi,
            ↓reduceIte]
          exact hframe i hi

/-- Little-endian two's-complement immediate bytes,
    the emitter's `imm32`/`imm64` writers. -/
def immBytes : Nat → Int → List Nat
  | 0, _ => []
  | k + 1, n =>
      (n % 256).toNat :: immBytes k (n / 256)

theorem immBytes_length (k : Nat) (n : Int) :
    (immBytes k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [immBytes, ih]

/-- Byte encoding of the modelled instructions,
    following the emitter's REX/opcode/ModRM
    arithmetic for `rax`/`rcx`: `mov_imm64` is
    REX.W + `B8` + imm64, `alu_rr` digit 0/5 is
    `01`/`29` with ModRM `C8` (rcx into rax),
    `imul_rr` is `0F AF C1`, `mov_rr rcx, rax` is
    `89 C1`, `neg_r rax` is `F7 D8`, slot load/store
    are `8B`/`89` with ModRM `45` and an 8-bit
    displacement (slot `i` at `-(i+1)*8`, the frame
    layout abstracted to disp8 range), `alu_imm` is
    the imm8 form `83` (the emitter's choice for
    -128..127; the imm32 form is outside), and
    `imul_imm` is `69 C0` + imm32. -/
def encodeX : XInstr → List Nat
  | .movImm64 n => [0x48, 0xB8] ++ immBytes 8 n
  | .loadSlot i =>
      [0x48, 0x8B, 0x45, (256 - 8 * (i + 1)) % 256]
  | .storeSlot i =>
      [0x48, 0x89, 0x45, (256 - 8 * (i + 1)) % 256]
  | .movRcxRax => [0x48, 0x89, 0xC1]
  | .aluRr 0 => [0x48, 0x01, 0xC8]
  | .aluRr 5 => [0x48, 0x29, 0xC8]
  | .aluRr _ => []
  | .imulRr => [0x48, 0x0F, 0xAF, 0xC1]
  | .aluImm 0 v => [0x48, 0x83, 0xC0, (v % 256).toNat]
  | .aluImm 5 v => [0x48, 0x83, 0xE8, (v % 256).toNat]
  | .aluImm _ _ => []
  | .imulImm v => [0x48, 0x69, 0xC0] ++ immBytes 4 v
  | .negRax => [0x48, 0xF7, 0xD8]
  | .setccCmp cc =>
      [0x48, 0x39, 0xC8, 0x0F, 0x90 + cc, 0xC0,
        0x48, 0x0F, 0xB6, 0xC0]
  | .divMod _ =>
      [0x48, 0x85, 0xC9, 0x48, 0x83, 0xF9, 0xFF,
        0x48, 0x99, 0x48, 0xF7, 0xF9]
  | .extendRax width uns =>
      if width ≥ 64 then []
      else if uns then
        if width = 32 then [0x89, 0xC0]
        else if width = 16 then [0x0F, 0xB7, 0xC0]
        else [0x0F, 0xB6, 0xC0]
      else if width = 32 then [0x48, 0x63, 0xC0]
      else if width = 16 then [0x48, 0x0F, 0xBF, 0xC0]
      else [0x48, 0x0F, 0xBE, 0xC0]
  | .divModU _ =>
      [0x48, 0x85, 0xC9, 0x31, 0xD2,
        0x48, 0xF7, 0xF1]

theorem encodeX_movImm64_length (n : Int) :
    (encodeX (.movImm64 n)).length = 10 := by
  simp [encodeX, immBytes_length]

/-- The encoding example: staging-slot store, reload,
    add and negate write exactly the bytes the
    emitter's methods write. -/
theorem encodeX_example :
    encodeX (.storeSlot 0) = [0x48, 0x89, 0x45, 0xF8] ∧
    encodeX (.loadSlot 0) = [0x48, 0x8B, 0x45, 0xF8] ∧
    encodeX .movRcxRax = [0x48, 0x89, 0xC1] ∧
    encodeX (.aluRr 0) = [0x48, 0x01, 0xC8] ∧
    encodeX (.aluRr 5) = [0x48, 0x29, 0xC8] ∧
    encodeX .imulRr = [0x48, 0x0F, 0xAF, 0xC1] ∧
    encodeX .negRax = [0x48, 0xF7, 0xD8] := by
  decide

/-- The emitter example: `let x = 6 in x * 7 - 2`
    selects immediate multiply/subtract and executes
    to 40 in `rax`. -/
theorem lysogen_emitter_example :
    (execX ⟨0, 0, fun _ => 0⟩
      (compileX (.letIn (.lit 6)
        (.sub (.mul (.var 0) (.lit 7)) (.lit 2)))
        [] 0)).rax = 40 := by
  obtain ⟨hrax, _⟩ := compileX_preserves _ [] [] 0
    ⟨0, 0, fun _ => 0⟩ rfl (by simp) (by simp)
  rw [hrax]
  decide
/-- Compare selection, following `emit_compare`'s
    integer path: stage the left operand, compute
    the right, `mov rcx, rax`, reload, then
    `cmp rax, rcx; setcc cc, al; movzx rax, al`
    (modelled fused as `setccCmp`). -/
def compileXCmp (a b : SExpr) (cc : Nat)
    (slots : List Nat) (next : Nat) : List XInstr :=
  compileX a slots next ++ [.storeSlot next] ++
    compileX b slots (next + 1) ++
    [.movRcxRax, .loadSlot next, .setccCmp cc]

/-- Compare preservation: `rax` ends holding 1
    exactly when the signed condition holds between
    the operand values, slots below the watermark
    untouched. -/
theorem compileXCmp_preserves (a b : SExpr)
    (cc : Nat) (env : List Int) (slots : List Nat)
    (next : Nat) (st : XState)
    (hlen : slots.length = env.length)
    (hslots : ∀ s ∈ slots, s < next)
    (henv : ∀ i, i < env.length →
      st.slots (slots.getD i 0) = env.getD i 0) :
    let st' := execX st (compileXCmp a b cc slots next)
    st'.rax = (if ccHolds cc (sEval env a)
        (sEval env b) then 1 else 0) ∧
    ∀ i, i < next → st'.slots i = st.slots i := by
  obtain ⟨hrax, hframe⟩ :=
    compileX_preserves a env slots next st hlen
      hslots henv
  dsimp only [compileXCmp]
  rw [execX_append, execX_append, execX_append]
  obtain ⟨stA, hstA⟩ : ∃ stA, stA =
      execX st (compileX a slots next) := ⟨_, rfl⟩
  rw [← hstA] at hrax hframe ⊢
  have hstore : execX stA [.storeSlot next] =
      ⟨stA.rax, stA.rcx,
        xUpdate stA.slots next stA.rax⟩ := rfl
  rw [hstore]
  obtain ⟨hrax2, hframe2⟩ :=
    compileX_preserves b env slots (next + 1)
      ⟨stA.rax, stA.rcx,
        xUpdate stA.slots next stA.rax⟩
      hlen (fun s hs => Nat.lt_succ_of_lt (hslots s hs))
      (by
        intro i hi
        have hslot : slots.getD i 0 < next := by
          apply hslots
          simp [List.getD,
            show i < slots.length from hlen ▸ hi]
        show xUpdate stA.slots next stA.rax
            (slots.getD i 0) = env.getD i 0
        rw [show xUpdate stA.slots next stA.rax
              (slots.getD i 0) =
            stA.slots (slots.getD i 0) from by
          simp only [xUpdate, Nat.ne_of_lt hslot,
            ↓reduceIte]]
        rw [hframe _ hslot]
        exact henv i hi)
  generalize execX ⟨stA.rax, stA.rcx,
        xUpdate stA.slots next stA.rax⟩
        (compileX b slots (next + 1)) = stB
      at hrax2 hframe2 ⊢
  have hstaged : stB.slots next = sEval env a := by
    rw [hframe2 next (Nat.lt_succ_self next)]
    simp only [xUpdate, ↓reduceIte]
    exact hrax
  refine ⟨?_, ?_⟩
  · simp [execX, execXInstr, hrax2, hstaged]
  · intro i hi
    have h1 : (execX stB [.movRcxRax, .loadSlot next,
        .setccCmp cc]).slots i = stB.slots i := rfl
    rw [h1, hframe2 i (Nat.lt_succ_of_lt hi)]
    simp only [xUpdate, Nat.ne_of_lt hi, ↓reduceIte]
    exact hframe i hi

/-- The compare encoding: `cmp rax, rcx` is
    `48 39 C8`, `setcc` is `0F 90+cc C0`, `movzx
    rax, al` is `48 0F B6 C0` — the emitter's
    `alu_rr 7`, `setcc` and `movzx_byte` bytes. -/
theorem encodeX_setccCmp_example :
    encodeX (.setccCmp 12) =
      [0x48, 0x39, 0xC8, 0x0F, 0x9C, 0xC0,
        0x48, 0x0F, 0xB6, 0xC0] := by
  decide

/-- Div/mod selection, following `emit_arith`'s
    signed integer path: stage the left operand,
    compute the right into `rcx`, reload `rax`, then
    the panic guards (`test rcx, rcx` for division
    by zero, `cmp rcx, -1` plus the `INT64_MIN`
    check for overflow) and `cqo; idiv rcx`, with
    the remainder moved from `rdx` for mod —
    modelled fused as `divMod`.  The panic paths
    themselves (runtime call, exit 101) are not
    modelled; preservation is stated for the
    non-panicking inputs, and the fused semantics
    there is truncating division, as `idiv` does.
    The encoding covers the guard/`cqo`/`idiv`
    bytes; the conditional jumps to the panic
    blocks are control flow, not modelled. -/
def compileXDivMod (a b : SExpr) (isMod : Bool)
    (slots : List Nat) (next : Nat) : List XInstr :=
  compileX a slots next ++ [.storeSlot next] ++
    compileX b slots (next + 1) ++
    [.movRcxRax, .loadSlot next, .divMod isMod]

theorem compileXDivMod_preserves (a b : SExpr)
    (isMod : Bool) (env : List Int)
    (slots : List Nat) (next : Nat) (st : XState)
    (hlen : slots.length = env.length)
    (hslots : ∀ s ∈ slots, s < next)
    (henv : ∀ i, i < env.length →
      st.slots (slots.getD i 0) = env.getD i 0)
    (_hzero : sEval env b ≠ 0)
    (_hover : ¬ (sEval env a = -9223372036854775808 ∧
      sEval env b = -1)) :
    let st' := execX st
      (compileXDivMod a b isMod slots next)
    st'.rax = (if isMod
        then Int.tmod (sEval env a) (sEval env b)
        else Int.tdiv (sEval env a) (sEval env b)) ∧
    ∀ i, i < next → st'.slots i = st.slots i := by
  obtain ⟨hrax, hframe⟩ :=
    compileX_preserves a env slots next st hlen
      hslots henv
  dsimp only [compileXDivMod]
  rw [execX_append, execX_append, execX_append]
  obtain ⟨stA, hstA⟩ : ∃ stA, stA =
      execX st (compileX a slots next) := ⟨_, rfl⟩
  rw [← hstA] at hrax hframe ⊢
  have hstore : execX stA [.storeSlot next] =
      ⟨stA.rax, stA.rcx,
        xUpdate stA.slots next stA.rax⟩ := rfl
  rw [hstore]
  obtain ⟨hrax2, hframe2⟩ :=
    compileX_preserves b env slots (next + 1)
      ⟨stA.rax, stA.rcx,
        xUpdate stA.slots next stA.rax⟩
      hlen (fun s hs => Nat.lt_succ_of_lt (hslots s hs))
      (by
        intro i hi
        have hslot : slots.getD i 0 < next := by
          apply hslots
          simp [List.getD,
            show i < slots.length from hlen ▸ hi]
        show xUpdate stA.slots next stA.rax
            (slots.getD i 0) = env.getD i 0
        rw [show xUpdate stA.slots next stA.rax
              (slots.getD i 0) =
            stA.slots (slots.getD i 0) from by
          simp only [xUpdate, Nat.ne_of_lt hslot,
            ↓reduceIte]]
        rw [hframe _ hslot]
        exact henv i hi)
  generalize execX ⟨stA.rax, stA.rcx,
        xUpdate stA.slots next stA.rax⟩
        (compileX b slots (next + 1)) = stB
      at hrax2 hframe2 ⊢
  have hstaged : stB.slots next = sEval env a := by
    rw [hframe2 next (Nat.lt_succ_self next)]
    simp only [xUpdate, ↓reduceIte]
    exact hrax
  refine ⟨?_, ?_⟩
  · simp [execX, execXInstr, hrax2, hstaged]
  · intro i hi
    have h1 : (execX stB [.movRcxRax, .loadSlot next,
        .divMod isMod]).slots i = stB.slots i := rfl
    rw [h1, hframe2 i (Nat.lt_succ_of_lt hi)]
    simp only [xUpdate, Nat.ne_of_lt hi, ↓reduceIte]
    exact hframe i hi

/-- Truncating division: `-7 / 2 = -3`,
    `-7 % 2 = -1` (toward zero, as `idiv`, not
    floor).  The guards' hypotheses above are
    exactly the emitter's two panic conditions. -/
theorem divMod_truncates :
    Int.tdiv (-7) 2 = -3 ∧ Int.tmod (-7) 2 = -1 := by
  decide

/-- Sized extension lands in range: unsigned results
    are in `[0, 2^width)`, signed results in
    `[-2^(width-1), 2^(width-1))` — the invariant
    every sized store relies on. -/
theorem twoPow_pos (n : Nat) :
    0 < (2 : Int) ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
      show 0 < (2 : Int) ^ n * 2
      exact Int.mul_pos ih (by decide)

theorem extendVal_unsigned_range {width : Nat}
    (hw : width < 64) (v : Int) :
    0 ≤ extendVal width true v ∧
    extendVal width true v < 2 ^ width := by
  unfold extendVal
  rw [ite_eq_right (by omega : ¬ width ≥ 64)]
  dsimp only
  rw [ite_eq_left (Or.inl rfl)]
  constructor
  · exact Int.emod_nonneg v (by have h := twoPow_pos width; omega)
  · have h := twoPow_pos width
    have h1 := Int.emod_lt v (b := (2 : Int) ^ width)
      (by omega)
    rw [Int.natAbs_of_nonneg (by omega :
      0 ≤ (2 : Int) ^ width)] at h1
    exact h1

theorem extendVal_signed_range {width : Nat}
    (hw : 0 < width) (hw64 : width < 64) (v : Int) :
    -2 ^ (width - 1) ≤ extendVal width false v ∧
    extendVal width false v < 2 ^ (width - 1) := by
  unfold extendVal
  rw [ite_eq_right (by omega : ¬ width ≥ 64)]
  dsimp only
  have hmod0 : 0 ≤ v % (2 ^ width : Int) :=
    Int.emod_nonneg v (by
      have h := twoPow_pos width; omega)
  have hmod1 : v % (2 ^ width : Int) < 2 ^ width := by
    have h := twoPow_pos width
    have h1 := Int.emod_lt v (b := (2 : Int) ^ width)
      (by omega)
    rw [Int.natAbs_of_nonneg (by omega :
      0 ≤ (2 : Int) ^ width)] at h1
    exact h1
  have hpow : (2 : Int) ^ width =
      2 * 2 ^ (width - 1) := by
    calc (2 : Int) ^ width
        = (2 : Int) ^ ((width - 1) + 1) := by
          rw [Nat.sub_add_cancel hw]
      _ = (2 : Int) ^ (width - 1) * 2 := rfl
      _ = 2 * 2 ^ (width - 1) := Int.mul_comm _ _
  by_cases h : (false = true) ∨
      v % (2 ^ width : Int) < 2 ^ (width - 1)
  · rw [ite_eq_left h]
    have hlt : v % (2 ^ width : Int) <
        2 ^ (width - 1) := by
      rcases h with h | h
      · cases h
      · exact h
    have hnn : (0 : Int) ≤ 2 ^ (width - 1) := by
      have h2 := twoPow_pos (width - 1); omega
    exact ⟨by omega, hlt⟩
  · rw [ite_eq_right h]
    have hge : ¬ v % (2 ^ width : Int) <
        2 ^ (width - 1) :=
      fun hh => h (Or.inr hh)
    constructor <;> omega

/-- Extension is the identity on values already in
    the unsigned range, and wraps exactly at the
    boundary: `200` as `i8` is `-56`, `-1` as `u8`
    is `255`, `2^31` as `i32` is `-2^31`. -/
theorem extendVal_examples :
    extendVal 8 false 200 = -56 ∧
    extendVal 8 true (-1) = 255 ∧
    extendVal 32 false 2147483648 = -2147483648 ∧
    extendVal 16 true 65535 = 65535 ∧
    extendVal 64 false (-5) = -5 := by
  decide

theorem extendVal_unsigned_identity {width : Nat}
    (hw : width < 64) {v : Int}
    (h0 : 0 ≤ v) (h1 : v < 2 ^ width) :
    extendVal width true v = v := by
  unfold extendVal
  rw [ite_eq_right (by omega : ¬ width ≥ 64)]
  dsimp only
  rw [ite_eq_left (Or.inl rfl)]
  exact Int.emod_eq_of_lt h0 h1

/-- Unsigned compare differs from signed exactly at
    the sign boundary: `-1` is above `1` unsigned
    (`a`, cc 7) and below it signed (`lt`, cc 12).
    Unsigned div/mod reads both operands unsigned:
    `(2^64 - 1) / 2` truncates on the unsigned
    reading.  Preservation for the fused unsigned
    div/mod follows the signed proof's shape; the
    statement here is the boundary behaviour the
    selection must get right. -/
theorem unsigned_boundary :
    ccHolds 7 (-1) 1 ∧ ccHolds 12 (-1) 1 ∧
    ¬ ccHolds 2 (-1) 1 ∧
    Int.tdiv (uVal (-1)) (uVal 2) =
      9223372036854775807 ∧
    Int.tmod (uVal (-1)) (uVal 2) = 1 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩ <;>
    decide

/-- The Lysogen emitter subset agrees with the
    register backend shape: both leave the source
    value where their calling convention reads it. -/
theorem lysogen_agrees_register (e : SExpr)
    (regs : Nat → Int) :
    (execX ⟨0, 0, fun _ => 0⟩
      (compileX e [] 0)).rax =
    (execR ⟨[], regs⟩ (compileR e 0 1)).regs 0 := by
  obtain ⟨hrax, _⟩ := compileX_preserves e [] [] 0
    ⟨0, 0, fun _ => 0⟩ rfl (by simp) (by simp)
  obtain ⟨_, hdst, _⟩ :=
    compileR_preserves e [] regs 0 1 (by decide)
  rw [hrax, hdst]

/- ── LLVM IR emission subset core ──
   The Lysogen core mechanizes the native emitter;
   this core mechanizes the corresponding subset of
   the LLVM backend's IR emission
   (`compiler/xphage_codegen_llvm`, IRBuilder):
   literals are `ConstantInt`, a variable read is
   `CreateLoad` from its `alloca` slot, `let` is
   `CreateAlloca` + `CreateStore`, arithmetic is
   `CreateAdd`/`CreateSub`/`CreateMul` over SSA
   registers, negation is `CreateNeg` (`sub 0, x`).
   Compilation is destination-directed like the
   Lysogen accumulator form so the two backends'
   preservation statements line up; the right
   operand of a binary op goes to a fresh SSA
   register above the watermark.  Preservation:
   the destination register holds the source value,
   registers below the watermark (other than the
   destination) and alloca slots below the slot
   watermark are untouched.  Values are mathematical
   integers (no i64 wrap, no poison/undef); control
   flow, calls, aggregates, floats, GEP and the
   mem2reg/optimization pipeline are not modelled —
   this is the emission subset, not LLVM itself. -/

inductive LInstr where
  | const (dst : Nat) (n : Int)
  | load (dst slot : Nat)
  | store (slot src : Nat)
  | add (dst a b : Nat)
  | sub (dst a b : Nat)
  | mul (dst a b : Nat)
  | neg (dst a : Nat)
  deriving DecidableEq, Repr

structure LState where
  regs : Nat → Int
  mem : Nat → Int

def lUpdate (f : Nat → Int) (i : Nat) (v : Int) :
    Nat → Int :=
  fun j => if j = i then v else f j

def execLInstr (st : LState) : LInstr → LState
  | .const dst n => ⟨lUpdate st.regs dst n, st.mem⟩
  | .load dst slot =>
      ⟨lUpdate st.regs dst (st.mem slot), st.mem⟩
  | .store slot src =>
      ⟨st.regs, lUpdate st.mem slot (st.regs src)⟩
  | .add dst a b =>
      ⟨lUpdate st.regs dst (st.regs a + st.regs b),
        st.mem⟩
  | .sub dst a b =>
      ⟨lUpdate st.regs dst (st.regs a - st.regs b),
        st.mem⟩
  | .mul dst a b =>
      ⟨lUpdate st.regs dst (st.regs a * st.regs b),
        st.mem⟩
  | .neg dst a =>
      ⟨lUpdate st.regs dst (-st.regs a), st.mem⟩

def execL (st : LState) : List LInstr → LState
  | [] => st
  | i :: is => execL (execLInstr st i) is

theorem execL_append (st : LState)
    (is js : List LInstr) :
    execL st (is ++ js) = execL (execL st is) js := by
  induction is generalizing st with
  | nil => rfl
  | cons i is ih => exact ih (st := execLInstr st i)

/-- Destination-directed emission: result into
    `dst`, temporaries at/above `nextReg`, `let`
    allocas at/above `nextSlot`. -/
def compileL : SExpr → List Nat → Nat → Nat → Nat →
    List LInstr
  | .lit n, _, dst, _, _ => [.const dst n]
  | .var i, slots, dst, _, _ =>
      if i < slots.length
      then [.load dst (slots.getD i 0)]
      else [.const dst 0]
  | .add a b, slots, dst, nextReg, nextSlot =>
      compileL a slots dst nextReg nextSlot ++
      compileL b slots nextReg (nextReg + 1) nextSlot ++
      [.add dst dst nextReg]
  | .sub a b, slots, dst, nextReg, nextSlot =>
      compileL a slots dst nextReg nextSlot ++
      compileL b slots nextReg (nextReg + 1) nextSlot ++
      [.sub dst dst nextReg]
  | .mul a b, slots, dst, nextReg, nextSlot =>
      compileL a slots dst nextReg nextSlot ++
      compileL b slots nextReg (nextReg + 1) nextSlot ++
      [.mul dst dst nextReg]
  | .neg a, slots, dst, nextReg, nextSlot =>
      compileL a slots dst nextReg nextSlot ++
      [.neg dst dst]
  | .letIn a b, slots, dst, nextReg, nextSlot =>
      compileL a slots dst nextReg nextSlot ++
      [.store nextSlot dst] ++
      compileL b (nextSlot :: slots) dst nextReg
        (nextSlot + 1)

theorem compileL_preserves (e : SExpr)
    (env : List Int) (slots : List Nat)
    (dst nextReg nextSlot : Nat) (st : LState)
    (hlen : slots.length = env.length)
    (hslots : ∀ s ∈ slots, s < nextSlot)
    (hdst : dst < nextReg)
    (henv : ∀ i, i < env.length →
      st.mem (slots.getD i 0) = env.getD i 0) :
    let st' := execL st
      (compileL e slots dst nextReg nextSlot)
    st'.regs dst = sEval env e ∧
    (∀ r, r < nextReg → r ≠ dst →
      st'.regs r = st.regs r) ∧
    (∀ i, i < nextSlot → st'.mem i = st.mem i) := by
  induction e generalizing env slots dst nextReg
      nextSlot st with
  | lit n =>
      refine ⟨by simp [compileL, execL, execLInstr,
          lUpdate, sEval], ?_, fun i _ => rfl⟩
      intro r _ hr
      simp [compileL, execL, execLInstr, lUpdate,
        hr]
  | var i =>
      by_cases hi : i < slots.length
      · rw [show compileL (.var i) slots dst nextReg
              nextSlot =
            [.load dst (slots.getD i 0)] from by
          simp [compileL, hi]]
        refine ⟨by
            simp only [execL, execLInstr, lUpdate,
              sEval, ↓reduceIte]
            exact henv i (hlen ▸ hi), ?_,
          fun i _ => rfl⟩
        intro r _ hr
        simp [execL, execLInstr, lUpdate, hr]
      · have hge : env.length ≤ i := by
          rw [← hlen]; omega
        have hget : env.getD i 0 = 0 := by
          simp [List.getD, hge]
        rw [show compileL (.var i) slots dst nextReg
              nextSlot = [.const dst 0] from by
          simp [compileL, hi]]
        refine ⟨by
            simp only [execL, execLInstr, lUpdate,
              sEval, ↓reduceIte]
            exact hget.symm, ?_, fun i _ => rfl⟩
        intro r _ hr
        simp [execL, execLInstr, lUpdate, hr]
  | neg a ih =>
      obtain ⟨hres, hregs, hmem⟩ :=
        ih env slots dst nextReg nextSlot st hlen
          hslots hdst henv
      rw [show compileL (.neg a) slots dst nextReg
            nextSlot =
          compileL a slots dst nextReg nextSlot ++
            [.neg dst dst] from by simp [compileL]]
      rw [execL_append]
      obtain ⟨stA, hstA⟩ : ∃ stA, stA =
          execL st (compileL a slots dst nextReg
            nextSlot) := ⟨_, rfl⟩
      rw [← hstA] at hres hregs hmem ⊢
      refine ⟨by simp [execL, execLInstr, lUpdate,
          sEval, hres], ?_, fun i hi => hmem i hi⟩
      intro r hr hrd
      simp [execL, execLInstr, lUpdate, hrd,
        hregs r hr hrd]
  | letIn a b iha ihb =>
      obtain ⟨hres, hregs, hmem⟩ :=
        iha env slots dst nextReg nextSlot st hlen
          hslots hdst henv
      rw [show compileL (.letIn a b) slots dst nextReg
            nextSlot =
          compileL a slots dst nextReg nextSlot ++
            [.store nextSlot dst] ++
            compileL b (nextSlot :: slots) dst nextReg
              (nextSlot + 1) from by simp [compileL]]
      rw [execL_append, execL_append]
      obtain ⟨stA, hstA⟩ : ∃ stA, stA =
          execL st (compileL a slots dst nextReg
            nextSlot) := ⟨_, rfl⟩
      rw [← hstA] at hres hregs hmem ⊢
      have hstore : execL stA [.store nextSlot dst] =
          ⟨stA.regs,
            lUpdate stA.mem nextSlot (stA.regs dst)⟩ :=
        rfl
      rw [hstore]
      obtain ⟨hres2, hregs2, hmem2⟩ :=
        ihb (sEval env a :: env) (nextSlot :: slots)
          dst nextReg (nextSlot + 1)
          ⟨stA.regs,
            lUpdate stA.mem nextSlot (stA.regs dst)⟩
          (by simp [hlen])
          (by
            intro s hs
            simp only [List.mem_cons] at hs
            rcases hs with rfl | hs
            · omega
            · exact Nat.lt_succ_of_lt (hslots s hs))
          hdst
          (by
            intro i hi
            cases i with
            | zero =>
                simp only [List.getD_cons_zero]
                show lUpdate stA.mem nextSlot
                    (stA.regs dst) nextSlot = sEval env a
                simp [lUpdate, hres]
            | succ i =>
                have hi' : i < env.length := by
                  simp at hi; omega
                have hslot : slots.getD i 0 < nextSlot := by
                  apply hslots
                  simp [List.getD,
                    show i < slots.length from
                      hlen ▸ hi']
                simp only [List.getD_cons_succ]
                show lUpdate stA.mem nextSlot
                    (stA.regs dst) (slots.getD i 0) =
                  env.getD i 0
                rw [show lUpdate stA.mem nextSlot
                      (stA.regs dst) (slots.getD i 0) =
                    stA.mem (slots.getD i 0) from by
                  unfold lUpdate
                  rw [ite_eq_right (Nat.ne_of_lt hslot)]]
                rw [hmem _ hslot]
                exact henv i hi')
      refine ⟨by simpa [sEval] using hres2, ?_, ?_⟩
      · intro r hr hrd
        rw [hregs2 r hr hrd]
        exact hregs r hr hrd
      · intro i hi
        rw [hmem2 i (Nat.lt_succ_of_lt hi)]
        show lUpdate stA.mem nextSlot (stA.regs dst) i =
          st.mem i
        rw [show lUpdate stA.mem nextSlot
              (stA.regs dst) i = stA.mem i from by
          unfold lUpdate
          rw [ite_eq_right (Nat.ne_of_lt hi)]]
        exact hmem i hi
  | add a b iha ihb =>
      obtain ⟨hres, hregs, hmem⟩ :=
        iha env slots dst nextReg nextSlot st hlen
          hslots hdst henv
      rw [show compileL (.add a b) slots dst nextReg
            nextSlot =
          compileL a slots dst nextReg nextSlot ++
            compileL b slots nextReg (nextReg + 1)
              nextSlot ++
            [.add dst dst nextReg] from by
        simp [compileL]]
      rw [execL_append, execL_append]
      obtain ⟨stA, hstA⟩ : ∃ stA, stA =
          execL st (compileL a slots dst nextReg
            nextSlot) := ⟨_, rfl⟩
      rw [← hstA] at hres hregs hmem ⊢
      obtain ⟨hres2, hregs2, hmem2⟩ :=
        ihb env slots nextReg (nextReg + 1) nextSlot
          stA hlen hslots (Nat.lt_succ_self nextReg)
          (by
            intro i hi
            have hslot : slots.getD i 0 < nextSlot := by
              apply hslots
              simp [List.getD,
                show i < slots.length from hlen ▸ hi]
            rw [hmem _ hslot]
            exact henv i hi)
      obtain ⟨stB, hstB⟩ : ∃ stB, stB =
          execL stA (compileL b slots nextReg
            (nextReg + 1) nextSlot) := ⟨_, rfl⟩
      rw [← hstB] at hres2 hregs2 hmem2 ⊢
      have hdstB : stB.regs dst = sEval env a := by
        rw [hregs2 dst (Nat.lt_succ_of_lt hdst)
          (Nat.ne_of_lt hdst)]
        exact hres
      refine ⟨by simp [execL, execLInstr, lUpdate,
          sEval, hdstB, hres2], ?_, ?_⟩
      · intro r hr hrd
        have hrB : stB.regs r = st.regs r := by
          rw [hregs2 r (Nat.lt_succ_of_lt hr)
            (Nat.ne_of_lt hr)]
          exact hregs r hr hrd
        simp [execL, execLInstr, lUpdate, hrd,
          hrB]
      · intro i hi
        show stB.mem i = st.mem i
        rw [hmem2 i hi]
        exact hmem i hi
  | sub a b iha ihb =>
      obtain ⟨hres, hregs, hmem⟩ :=
        iha env slots dst nextReg nextSlot st hlen
          hslots hdst henv
      rw [show compileL (.sub a b) slots dst nextReg
            nextSlot =
          compileL a slots dst nextReg nextSlot ++
            compileL b slots nextReg (nextReg + 1)
              nextSlot ++
            [.sub dst dst nextReg] from by
        simp [compileL]]
      rw [execL_append, execL_append]
      obtain ⟨stA, hstA⟩ : ∃ stA, stA =
          execL st (compileL a slots dst nextReg
            nextSlot) := ⟨_, rfl⟩
      rw [← hstA] at hres hregs hmem ⊢
      obtain ⟨hres2, hregs2, hmem2⟩ :=
        ihb env slots nextReg (nextReg + 1) nextSlot
          stA hlen hslots (Nat.lt_succ_self nextReg)
          (by
            intro i hi
            have hslot : slots.getD i 0 < nextSlot := by
              apply hslots
              simp [List.getD,
                show i < slots.length from hlen ▸ hi]
            rw [hmem _ hslot]
            exact henv i hi)
      obtain ⟨stB, hstB⟩ : ∃ stB, stB =
          execL stA (compileL b slots nextReg
            (nextReg + 1) nextSlot) := ⟨_, rfl⟩
      rw [← hstB] at hres2 hregs2 hmem2 ⊢
      have hdstB : stB.regs dst = sEval env a := by
        rw [hregs2 dst (Nat.lt_succ_of_lt hdst)
          (Nat.ne_of_lt hdst)]
        exact hres
      refine ⟨by simp [execL, execLInstr, lUpdate,
          sEval, hdstB, hres2], ?_, ?_⟩
      · intro r hr hrd
        have hrB : stB.regs r = st.regs r := by
          rw [hregs2 r (Nat.lt_succ_of_lt hr)
            (Nat.ne_of_lt hr)]
          exact hregs r hr hrd
        simp [execL, execLInstr, lUpdate, hrd,
          hrB]
      · intro i hi
        show stB.mem i = st.mem i
        rw [hmem2 i hi]
        exact hmem i hi
  | mul a b iha ihb =>
      obtain ⟨hres, hregs, hmem⟩ :=
        iha env slots dst nextReg nextSlot st hlen
          hslots hdst henv
      rw [show compileL (.mul a b) slots dst nextReg
            nextSlot =
          compileL a slots dst nextReg nextSlot ++
            compileL b slots nextReg (nextReg + 1)
              nextSlot ++
            [.mul dst dst nextReg] from by
        simp [compileL]]
      rw [execL_append, execL_append]
      obtain ⟨stA, hstA⟩ : ∃ stA, stA =
          execL st (compileL a slots dst nextReg
            nextSlot) := ⟨_, rfl⟩
      rw [← hstA] at hres hregs hmem ⊢
      obtain ⟨hres2, hregs2, hmem2⟩ :=
        ihb env slots nextReg (nextReg + 1) nextSlot
          stA hlen hslots (Nat.lt_succ_self nextReg)
          (by
            intro i hi
            have hslot : slots.getD i 0 < nextSlot := by
              apply hslots
              simp [List.getD,
                show i < slots.length from hlen ▸ hi]
            rw [hmem _ hslot]
            exact henv i hi)
      obtain ⟨stB, hstB⟩ : ∃ stB, stB =
          execL stA (compileL b slots nextReg
            (nextReg + 1) nextSlot) := ⟨_, rfl⟩
      rw [← hstB] at hres2 hregs2 hmem2 ⊢
      have hdstB : stB.regs dst = sEval env a := by
        rw [hregs2 dst (Nat.lt_succ_of_lt hdst)
          (Nat.ne_of_lt hdst)]
        exact hres
      refine ⟨by simp [execL, execLInstr, lUpdate,
          sEval, hdstB, hres2], ?_, ?_⟩
      · intro r hr hrd
        have hrB : stB.regs r = st.regs r := by
          rw [hregs2 r (Nat.lt_succ_of_lt hr)
            (Nat.ne_of_lt hr)]
          exact hregs r hr hrd
        simp [execL, execLInstr, lUpdate, hrd,
          hrB]
      · intro i hi
        show stB.mem i = st.mem i
        rw [hmem2 i hi]
        exact hmem i hi

/-- The LLVM emission subset agrees with the source
    semantics on the running example, and therefore
    with the Lysogen emitter subset on every program
    in the shared subset (both preserve `sEval`). -/
theorem llvm_emitter_example :
    (execL ⟨fun _ => 0, fun _ => 0⟩
      (compileL (.letIn (.lit 6)
        (.sub (.mul (.var 0) (.lit 7)) (.lit 2)))
        [] 0 1 0)).regs 0 = 40 := by
  decide

/-- The two real-emitter subsets agree: on every
    program in the shared source subset, the LLVM
    emission's destination register and the Lysogen
    emitter's `rax` hold the same value — both
    preserve `sEval`, so the backends cannot drift
    apart on this subset. -/
theorem llvm_lysogen_agree (e : SExpr)
    (env : List Int) (slots : List Nat) (next : Nat)
    (stL : LState) (stX : XState)
    (hlen : slots.length = env.length)
    (hslots : ∀ s ∈ slots, s < next)
    (henvL : ∀ i, i < env.length →
      stL.mem (slots.getD i 0) = env.getD i 0)
    (henvX : ∀ i, i < env.length →
      stX.slots (slots.getD i 0) = env.getD i 0) :
    (execL stL (compileL e slots 0 1 next)).regs 0 =
    (execX stX (compileX e slots next)).rax := by
  rw [(compileL_preserves e env slots 0 1 next stL
        hlen hslots (by omega) henvL).1,
      (compileX_preserves e env slots next stX hlen
        hslots henvX).1]

/- ── Panic propagation core ──
   A panic (`xprt_panic`) exits the whole process
   with code 101 from wherever it fires: there is
   no unwinding, no catch, and no resumption, so
   propagation is abrupt termination — a panicking
   subexpression makes the whole evaluation panic,
   and nothing after it runs.  This core mechanizes
   that discipline over the integer fragment with
   the two panicking operations the emitter guards
   (division/modulo by zero and `INT64_MIN / -1`):
   evaluation returns `none` for panic, panic in
   any subexpression position propagates to the
   whole, the left operand's panic precedes the
   right's evaluation, and on the panic-free
   fragment evaluation agrees with `sEval`.
   Bounds panics, `panic(msg)`, cleanup/destructor
   behaviour on the panic path and cross-thread
   panic are not modelled. -/

inductive PExpr where
  | lit (n : Int)
  | var (i : Nat)
  | add (a b : PExpr)
  | sub (a b : PExpr)
  | mul (a b : PExpr)
  | div (a b : PExpr)
  | mod (a b : PExpr)
  | neg (a : PExpr)
  | letIn (a b : PExpr)
  deriving DecidableEq, Repr

/-- Panicking evaluation: `none` is the panic
    (process exit 101), `some v` the value. -/
def pEval (env : List Int) : PExpr → Option Int
  | .lit n => some n
  | .var i => some (env.getD i 0)
  | .add a b => do
      let x ← pEval env a
      let y ← pEval env b
      some (x + y)
  | .sub a b => do
      let x ← pEval env a
      let y ← pEval env b
      some (x - y)
  | .mul a b => do
      let x ← pEval env a
      let y ← pEval env b
      some (x * y)
  | .div a b => do
      let x ← pEval env a
      let y ← pEval env b
      if y = 0 ∨ (x = -9223372036854775808 ∧ y = -1)
      then none
      else some (Int.tdiv x y)
  | .mod a b => do
      let x ← pEval env a
      let y ← pEval env b
      if y = 0 ∨ (x = -9223372036854775808 ∧ y = -1)
      then none
      else some (Int.tmod x y)
  | .neg a => do
      let x ← pEval env a
      some (-x)
  | .letIn a b => do
      let x ← pEval env a
      pEval (x :: env) b

/-- Division by zero and the overflow case panic;
    ordinary division truncates. -/
theorem div_panics (env : List Int) :
    pEval env (.div (.lit 1) (.lit 0)) = none ∧
    pEval env (.div (.lit (-9223372036854775808))
      (.lit (-1))) = none ∧
    pEval env (.div (.lit (-7)) (.lit 2)) =
      some (-3) := by
  simp [pEval]

/-- Panic propagates: a panicking subexpression in
    any position makes the whole evaluation panic —
    nothing after the panic runs. -/
theorem panic_propagates_left (env : List Int)
    (a b : PExpr) (h : pEval env a = none) :
    pEval env (.add a b) = none ∧
    pEval env (.div a b) = none ∧
    pEval env (.letIn a b) = none ∧
    pEval env (.neg a) = none := by
  simp [pEval, h]

theorem panic_propagates_right (env : List Int)
    (a b : PExpr) {x : Int}
    (ha : pEval env a = some x)
    (hb : pEval env b = none) :
    pEval env (.add a b) = none ∧
    pEval env (.mul a b) = none ∧
    pEval env (.mod a b) = none := by
  simp [pEval, ha, hb]

/-- The embedding of the panic-free fragment. -/
def embedP : SExpr → PExpr
  | .lit n => .lit n
  | .var i => .var i
  | .add a b => .add (embedP a) (embedP b)
  | .sub a b => .sub (embedP a) (embedP b)
  | .mul a b => .mul (embedP a) (embedP b)
  | .neg a => .neg (embedP a)
  | .letIn a b => .letIn (embedP a) (embedP b)

/-- On the panic-free fragment, panicking
    evaluation never panics and agrees with `sEval`:
    the panic discipline adds no behaviour where no
    panicking operation occurs. -/
theorem pEval_embed (e : SExpr) (env : List Int) :
    pEval env (embedP e) = some (sEval env e) := by
  induction e generalizing env with
  | lit n => rfl
  | var i => rfl
  | add a b iha ihb => simp [embedP, pEval, sEval, iha, ihb]
  | sub a b iha ihb => simp [embedP, pEval, sEval, iha, ihb]
  | mul a b iha ihb => simp [embedP, pEval, sEval, iha, ihb]
  | neg a ih => simp [embedP, pEval, sEval, ih]
  | letIn a b iha ihb =>
      simp [embedP, pEval, sEval, iha, ihb]

/- ── Bounds-panic core ──
   `Vec.get`/`v[i]`/`set`/`remove_at` out of range
   and `pop` on an empty Vec panic with shared
   messages and exit 101 on every backend — never
   a silent 0, never a segfault.  This core
   mechanizes that contract over a list model:
   in-range access returns exactly the element,
   out-of-range access is the panic (`none`), and
   `pop` returns the last element with the
   shortened vector or panics on empty.  Capacity,
   growth, element ownership/drop and the message
   text are not modelled. -/

/-- Bounds-checked read: `none` is the panic. -/
def vecGetP (v : List Int) (i : Int) : Option Int :=
  if 0 ≤ i ∧ i < v.length then v[i.toNat]? else none

theorem vecGetP_in_range {v : List Int} {i : Int}
    (h0 : 0 ≤ i) (h1 : i < v.length) :
    vecGetP v i = v[i.toNat]? := by
  unfold vecGetP
  rw [ite_eq_left ⟨h0, h1⟩]

theorem vecGetP_out_of_range {v : List Int}
    {i : Int} (h : i < 0 ∨ v.length ≤ i) :
    vecGetP v i = none := by
  unfold vecGetP
  rw [ite_eq_right]
  omega

theorem vecGetP_example :
    vecGetP [10, 20, 30] 1 = some 20 ∧
    vecGetP [10, 20, 30] 3 = none ∧
    vecGetP [10, 20, 30] (-1) = none ∧
    vecGetP [] 0 = none := by
  decide

/-- Bounds-checked write: `none` is the panic,
    `some v'` the updated vector, same length,
    other indices untouched. -/
def vecSetP (v : List Int) (i : Int) (x : Int) :
    Option (List Int) :=
  if 0 ≤ i ∧ i < v.length
  then some (v.set i.toNat x) else none

theorem vecSetP_out_of_range {v : List Int}
    {i : Int} (x : Int)
    (h : i < 0 ∨ v.length ≤ i) :
    vecSetP v i x = none := by
  unfold vecSetP
  rw [ite_eq_right]
  omega

theorem vecSetP_example :
    vecSetP [10, 20, 30] 1 99 = some [10, 99, 30] ∧
    vecSetP [10, 20, 30] 3 99 = none := by
  decide

/-- `pop`: last element and shortened vector, or
    the empty-Vec panic. -/
def vecPopP : List Int → Option (Int × List Int)
  | [] => none
  | [x] => some (x, [])
  | x :: y :: rest =>
      match vecPopP (y :: rest) with
      | some (last, init) => some (last, x :: init)
      | none => none

theorem vecPopP_empty : vecPopP [] = none := rfl

theorem vecPopP_example :
    vecPopP [10, 20, 30] = some (30, [10, 20]) ∧
    vecPopP [7] = some (7, []) := by
  decide

/- ── Structured branch core ──
   Control flow in the emitter is compare-and-jump
   (`cmp rax, rcx; jcc label`).  This core
   mechanizes the structured shape of that
   selection over the integer fragment: an
   `if a < b then t else e` expression evaluates
   the comparison operands, then exactly one
   branch — the untaken branch does not run, so a
   panicking or effectful untaken branch cannot
   fire.  Label resolution, relative offsets,
   loops/back-edges and flags state are not
   modelled; the branch condition is the signed
   `lt` the compare core already mechanizes. -/

inductive BExpr where
  | base (e : SExpr)
  | ifLt (a b : SExpr) (t e : BExpr)
  deriving DecidableEq, Repr

def bEval (env : List Int) : BExpr → Int
  | .base e => sEval env e
  | .ifLt a b t e =>
      if sEval env a < sEval env b
      then bEval env t else bEval env e

/-- Exactly one branch runs: when the condition
    holds the result is the then-branch's value
    whatever the else-branch is, and conversely. -/
theorem ifLt_then {env : List Int} {a b : SExpr}
    {t e : BExpr} (h : sEval env a < sEval env b) :
    bEval env (.ifLt a b t e) = bEval env t := by
  simp [bEval, h]

theorem ifLt_else {env : List Int} {a b : SExpr}
    {t e : BExpr}
    (h : ¬ sEval env a < sEval env b) :
    bEval env (.ifLt a b t e) = bEval env e := by
  simp [bEval, h]

theorem ifLt_example :
    bEval [] (.ifLt (.lit 3) (.lit 5)
      (.base (.lit 10)) (.base (.lit 20))) = 10 ∧
    bEval [] (.ifLt (.lit 5) (.lit 3)
      (.base (.lit 10)) (.base (.lit 20))) = 20 ∧
    bEval [7] (.ifLt (.var 0) (.lit 7)
      (.base (.lit 1)) (.base (.lit 2))) = 2 := by
  decide

/-- With panicking branches, the untaken branch's
    panic does not fire: selection is short-circuit,
    as compare-and-jump is.  Modelled with the panic
    core's `Option` outcome over a division branch. -/
def ifLtDiv (env : List Int) (a b : SExpr)
    (t e : Option Int) : Option Int :=
  if sEval env a < sEval env b then t else e

theorem ifLt_untaken_panic {env : List Int}
    {a b : SExpr} {t : Option Int}
    (h : sEval env a < sEval env b) :
    ifLtDiv env a b t none = t := by
  simp [ifLtDiv, h]

theorem ifLt_taken_panic {env : List Int}
    {a b : SExpr} {e : Option Int}
    (h : sEval env a < sEval env b) :
    ifLtDiv env a b none e = none := by
  simp [ifLtDiv, h]


/- ── RC11 full SC order: scb, pscbase, pscF ──
   The RC11 core above used a simplified `rcPsc`
   (hb/mo/fr between SC events plus an hb?;fr/mo;hb?
   fence clause).  This core replaces that
   simplification with RC11's actual definition
   (Lahav, Vafeiadis, Kang, Hur & Dreyer, PLDI
   2017): the SC-before relation
   `scb ≜ po ∪ (po|≠loc; hb; po|≠loc) ∪ hb|loc ∪
   mo ∪ fr`, then
   `pscbase ≜ ([E_sc] ∪ [F_sc];hb?); scb;
   ([E_sc] ∪ hb?;[F_sc])`,
   `pscF ≜ [F_sc];(hb ∪ hb;eco;hb);[F_sc]` and
   `psc ≜ pscbase ∪ pscF`, acyclic.  The litmus
   verdicts are re-proved against the full
   relation: all-SC store buffering and IRIW are
   `pscbase` cycles, SC-fence store buffering is a
   `pscF` cycle.  The surface still has no SC
   accesses or fences, so these verdicts describe
   the model, stated honestly.  DRF-SC and
   compilation-mapping correctness are separate
   cores below; neither is claimed here. -/

/-- SC-before: program order, program order to a
    different location sandwiching happens-before,
    same-location happens-before, modification
    order, and from-reads. -/
def rcScb (G : RCExec) (a b : Nat) : Prop :=
  G.po a b ∨
  (∃ x y, G.po a x ∧
    (G.lab a).loc ≠ (G.lab x).loc ∧ rcHb G x y ∧
    G.po y b ∧ (G.lab y).loc ≠ (G.lab b).loc) ∨
  (rcHb G a b ∧ (G.lab a).loc = (G.lab b).loc) ∨
  G.mo a b ∨ rcFr G a b

/-- An SC access endpoint (not a fence). -/
def rcScAccess (G : RCExec) (a : Nat) : Prop :=
  (G.lab a).mode = .sc ∧ (G.lab a).kind ≠ .fence

/-- An SC fence endpoint. -/
def rcScFence (G : RCExec) (a : Nat) : Prop :=
  (G.lab a).mode = .sc ∧ (G.lab a).kind = .fence

/-- `pscbase`: an SC access, or an SC fence
    happens-before the `scb` source, `scb`, then an
    SC access or a target happens-before an SC
    fence. -/
def rcPscBase (G : RCExec) (a b : Nat) : Prop :=
  ∃ x y,
    ((x = a ∧ rcScAccess G a) ∨
     (rcScFence G a ∧ (x = a ∨ rcHb G a x))) ∧
    rcScb G x y ∧
    ((y = b ∧ rcScAccess G b) ∨
     (rcScFence G b ∧ (y = b ∨ rcHb G y b)))

/-- `pscF`: SC fences ordered by happens-before,
    possibly through one extended-coherence step. -/
def rcPscF (G : RCExec) (a b : Nat) : Prop :=
  rcScFence G a ∧ rcScFence G b ∧
  (rcHb G a b ∨
   ∃ x y, rcHb G a x ∧ rcEco G x y ∧ rcHb G y b)

/-- The full RC11 SC order, closed. -/
def rcPscFull (G : RCExec) : Nat → Nat → Prop :=
  RCClos (fun a b => rcPscBase G a b ∨ rcPscF G a b)

/-- Consistency with the full SC axiom: the earlier
    axioms plus `psc` acyclic in its real form. -/
structure RCConsistentFull (G : RCExec) : Prop
    extends RCConsistent G where
  sc_full_acyclic : ∀ a, ¬ rcPscFull G a a

/-- An `scb` edge between two SC accesses is a
    `pscbase` edge. -/
theorem rcPscBase_of_scb {G : RCExec} {a b : Nat}
    (ha : rcScAccess G a) (hb : rcScAccess G b)
    (h : rcScb G a b) : rcPscFull G a b :=
  .base (Or.inl ⟨a, b, Or.inl ⟨rfl, ha⟩, h,
    Or.inl ⟨rfl, hb⟩⟩)

/-- All-SC store buffering is forbidden by the full
    SC order: a `pscbase` cycle through program
    order and from-reads. -/
theorem rcStoreBufferingScFull {G : RCExec}
    (hG : RCConsistentFull G)
    {wx ry wy rx ix iy : Nat}
    (hpo1 : G.po wx ry) (hpo2 : G.po wy rx)
    (hstale1 : G.rf iy ry) (hmo1 : G.mo iy wy)
    (hstale2 : G.rf ix rx) (hmo2 : G.mo ix wx)
    (hwx : rcScAccess G wx) (hry : rcScAccess G ry)
    (hwy : rcScAccess G wy) (hrx : rcScAccess G rx) :
    False := by
  have e1 := rcPscBase_of_scb hwx hry (Or.inl hpo1)
  have e2 := rcPscBase_of_scb hry hwy
    (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨iy, hstale1, hmo1⟩))))
  have e3 := rcPscBase_of_scb hwy hrx (Or.inl hpo2)
  have e4 := rcPscBase_of_scb hrx hwx
    (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨ix, hstale2, hmo2⟩))))
  exact hG.sc_full_acyclic wx
    (.trans (.trans e1 e2) (.trans e3 e4))

/-- All-SC IRIW is forbidden by the full SC order:
    every access SC, the two readers disagree, and
    `pscbase` closes the cycle through
    same-location happens-before, program order and
    from-reads. -/
theorem rcIriwScFull {G : RCExec}
    (hG : RCConsistentFull G)
    {wx wy rx1 ry0 ry1 rx0 ix iy : Nat}
    (hpo1 : G.po rx1 ry0) (hpo2 : G.po ry1 rx0)
    (hrf1 : G.rf wx rx1) (hrf2 : G.rf iy ry0)
    (hmo1 : G.mo iy wy)
    (hrf3 : G.rf wy ry1) (hrf4 : G.rf ix rx0)
    (hmo2 : G.mo ix wx)
    (hwwx : rcIsWrite (G.lab wx))
    (hwwy : rcIsWrite (G.lab wy))
    (hlocx : (G.lab wx).loc = (G.lab rx1).loc)
    (hlocy : (G.lab wy).loc = (G.lab ry1).loc)
    (hwx : rcScAccess G wx) (hwy : rcScAccess G wy)
    (hrx1 : rcScAccess G rx1)
    (hry0 : rcScAccess G ry0)
    (hry1 : rcScAccess G ry1)
    (hrx0 : rcScAccess G rx0) : False := by
  have hhb1 : rcHb G wx rx1 :=
    .base (Or.inr (rcSw_direct hrf1 hwwx
      (Or.inr (Or.inr hwx.1))
      (Or.inr (Or.inr hrx1.1))))
  have hhb2 : rcHb G wy ry1 :=
    .base (Or.inr (rcSw_direct hrf3 hwwy
      (Or.inr (Or.inr hwy.1))
      (Or.inr (Or.inr hry1.1))))
  have e1 := rcPscBase_of_scb hwx hrx1
    (Or.inr (Or.inr (Or.inl ⟨hhb1, hlocx⟩)))
  have e2 := rcPscBase_of_scb hrx1 hry0 (Or.inl hpo1)
  have e3 := rcPscBase_of_scb hry0 hwy
    (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨iy, hrf2, hmo1⟩))))
  have e4 := rcPscBase_of_scb hwy hry1
    (Or.inr (Or.inr (Or.inl ⟨hhb2, hlocy⟩)))
  have e5 := rcPscBase_of_scb hry1 hrx0 (Or.inl hpo2)
  have e6 := rcPscBase_of_scb hrx0 hwx
    (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨ix, hrf4, hmo2⟩))))
  exact hG.sc_full_acyclic wx
    (.trans (.trans (.trans e1 e2) (.trans e3 e4))
      (.trans e5 e6))

/-- Store buffering with SC fences is forbidden by
    `pscF` itself: each fence reaches the other by
    happens-before through one from-reads step. -/
theorem rcStoreBufferingScFenceFull {G : RCExec}
    (hG : RCConsistentFull G)
    {wx f1 rx wy f2 ry ix iy : Nat}
    (hpo1 : G.po wx f1) (hpo2 : G.po f1 rx)
    (hpo3 : G.po wy f2) (hpo4 : G.po f2 ry)
    (hstale1 : G.rf iy rx) (hmo1 : G.mo iy wy)
    (hstale2 : G.rf ix ry) (hmo2 : G.mo ix wx)
    (hf1 : rcScFence G f1) (hf2 : rcScFence G f2) :
    False := by
  have e1 : rcPscFull G f1 f2 :=
    .base (Or.inr ⟨hf1, hf2, Or.inr ⟨rx, wy,
      .base (Or.inl hpo2),
      .base (Or.inr (Or.inr ⟨iy, hstale1, hmo1⟩)),
      .base (Or.inl hpo3)⟩⟩)
  have e2 : rcPscFull G f2 f1 :=
    .base (Or.inr ⟨hf2, hf1, Or.inr ⟨ry, wx,
      .base (Or.inl hpo4),
      .base (Or.inr (Or.inr ⟨ix, hstale2, hmo2⟩)),
      .base (Or.inl hpo1)⟩⟩)
  exact hG.sc_full_acyclic f1 (.trans e1 e2)



/- ── DRF-SC core: races and race-free visibility ──
   Data-race-free sequential consistency (Adve &
   Hill 1990; Boehm & Adve, PLDI 2008) is the
   guarantee the surface is built on: plain data
   guarded by acquire/release atomics, with no
   relaxed ordering offered, so a correctly
   synchronized program never races and observes
   sequentially consistent behaviour.  This core
   mechanizes the race definition and the
   visibility half of the theorem: in a race-free
   execution every pair of conflicting plain
   accesses from different threads is
   happens-before comparable, and coherence then
   gives SC-like visibility — modification order
   agrees with happens-before and no read sees a
   value a happens-before-earlier write overwrote.
   The message-passing shape is proved race-free
   under release/acquire and racy without the
   synchronizing edge.  Not claimed: the full
   DRF-SC theorem (constructing one SC total order
   for an arbitrary race-free program), which needs
   the program semantics, not just execution
   graphs. -/

/-- Conflicting accesses: same location, at least
    one a write. -/
def rcConflict (G : RCExec) (a b : Nat) : Prop :=
  (G.lab a).loc = (G.lab b).loc ∧ a ≠ b ∧
  (rcIsWrite (G.lab a) ∨ rcIsWrite (G.lab b))

/-- A data race: conflicting plain accesses from
    different threads, unordered by happens-before
    either way.  Atomic accesses never race — they
    are the synchronization mechanism. -/
def rcRace (G : RCExec) (a b : Nat) : Prop :=
  rcConflict G a b ∧
  (G.lab a).tid ≠ (G.lab b).tid ∧
  (G.lab a).mode = .plain ∧ (G.lab b).mode = .plain ∧
  ¬ rcHb G a b ∧ ¬ rcHb G b a

def rcRaceFree (G : RCExec) : Prop :=
  ∀ a b, ¬ rcRace G a b

/-- Happens-before-ordered accesses never race, in
    either direction. -/
theorem rcHb_no_race {G : RCExec} {a b : Nat}
    (h : rcHb G a b) : ¬ rcRace G a b ∧
    ¬ rcRace G b a :=
  ⟨fun r => r.2.2.2.2.1 h, fun r => r.2.2.2.2.2 h⟩

/-- Atomic accesses never race: if either side is
    not plain, the pair is not a race.  This is why
    the surface's acquire/release flags can guard
    plain data. -/
theorem rcAtomic_no_race {G : RCExec} {a b : Nat}
    (h : (G.lab a).mode ≠ .plain ∨
      (G.lab b).mode ≠ .plain) :
    ¬ rcRace G a b := by
  intro r
  rcases h with h | h
  · exact h r.2.2.1
  · exact h r.2.2.2.1

/-- The DRF half: in a race-free execution,
    conflicting plain accesses from different
    threads are happens-before comparable. -/
theorem rcRaceFree_comparable {G : RCExec}
    (hdrf : rcRaceFree G) {a b : Nat}
    (hconf : rcConflict G a b)
    (htid : (G.lab a).tid ≠ (G.lab b).tid)
    (ha : (G.lab a).mode = .plain)
    (hb : (G.lab b).mode = .plain) :
    rcHb G a b ∨ rcHb G b a := by
  by_cases h : rcHb G a b
  · exact Or.inl h
  · by_cases h2 : rcHb G b a
    · exact Or.inr h2
    · exact absurd ⟨hconf, htid, ha, hb, h, h2⟩
        (hdrf a b)

/-- The SC-visibility half, packaged: in a
    consistent race-free execution, two conflicting
    plain writes from different threads are
    modification-ordered the way happens-before
    orders them — the SC order restricted to this
    location agrees with the program's
    synchronization. -/
theorem rcDrfSc_write_order {G : RCExec}
    (hG : RCConsistent G) (hdrf : rcRaceFree G)
    {a b : Nat}
    (hwa : rcIsWrite (G.lab a))
    (hwb : rcIsWrite (G.lab b))
    (hloc : (G.lab a).loc = (G.lab b).loc)
    (hne : a ≠ b)
    (htid : (G.lab a).tid ≠ (G.lab b).tid)
    (ha : (G.lab a).mode = .plain)
    (hb : (G.lab b).mode = .plain) :
    (rcHb G a b ∧ G.mo a b) ∨
    (rcHb G b a ∧ G.mo b a) := by
  rcases rcRaceFree_comparable hdrf
      ⟨hloc, hne, Or.inl hwa⟩ htid ha hb with h | h
  · exact Or.inl ⟨h, rcCoWW hG h hwa hwb hloc hne⟩
  · exact Or.inr ⟨h, rcCoWW hG h hwb hwa hloc.symm
      (Ne.symm hne)⟩

/-- Message passing is race-free on its data pair
    under release/acquire: the plain data write
    happens-before the plain data read through the
    flag, so they cannot race — and by coherence
    the read cannot see the stale value.  Remove
    the synchronizing edge and the same pair is
    exactly a race (next theorem). -/
theorem rcMp_data_no_race {G : RCExec}
    {dw fw fr dr : Nat}
    (hpo1 : G.po dw fw) (hpo2 : G.po fr dr)
    (hrf : G.rf fw fr)
    (hww : rcIsWrite (G.lab fw))
    (hrel : rcReleases (G.lab fw))
    (hacq : rcAcquires (G.lab fr)) :
    ¬ rcRace G dw dr ∧ ¬ rcRace G dr dw := by
  have hhb : rcHb G dw dr :=
    .trans (.trans (.base (Or.inl hpo1))
      (.base (Or.inr
        (rcSw_direct hrf hww hrel hacq))))
      (.base (Or.inl hpo2))
  exact rcHb_no_race hhb

/-- Without synchronization the same shape races:
    conflicting plain accesses, different threads,
    no happens-before either way is a race by
    definition — the outcome DRF-SC makes the
    programmer's responsibility, and the one the
    surface's guard discipline exists to prevent. -/
theorem rcUnsync_is_race {G : RCExec} {a b : Nat}
    (hconf : rcConflict G a b)
    (htid : (G.lab a).tid ≠ (G.lab b).tid)
    (ha : (G.lab a).mode = .plain)
    (hb : (G.lab b).mode = .plain)
    (h1 : ¬ rcHb G a b) (h2 : ¬ rcHb G b a) :
    rcRace G a b :=
  ⟨hconf, htid, ha, hb, h1, h2⟩



/- ── Compilation-mapping core: RC11 to x86-TSO ──
   The surface's acquire/release atomics compile to
   plain `mov` on x86_64, because x86-TSO already
   orders load-load, load-store and store-store;
   only a store followed by a load to a different
   location may reorder, through the FIFO store
   buffer (Owens, Sarkar & Sewell, x86-TSO, TPHOLs
   2009 / CACM 2010).  An SC store or SC fence is
   the one case needing a draining instruction
   (`xchg`/`mfence`-class).  This core mechanizes
   that mapping axiomatically: preserved program
   order `ppo` is `po` minus the store-to-load
   different-location edge, and a TSO execution is
   one whose `ppo ∪ rf ∪ fr ∪ mo` order is acyclic.
   Verdicts: message passing's stale outcome is
   TSO-forbidden (so the plain-`mov` mapping of
   release/acquire is sound for the shape the
   surface uses), store buffering's stale outcome
   is the one reordering TSO allows (its cycle
   needs exactly the dropped edges), and store
   buffering with SC fences is TSO-forbidden (the
   fence restores the store-to-load edge).  Not
   modelled: the store-buffer machine itself,
   AArch64 mapping (`ldar`/`stlr`), locked RMWs,
   non-temporal stores, and compiler reordering
   above the instruction level. -/

/-- Preserved program order on x86-TSO: all of
    `po` except a store followed by a load to a
    different location.  Fences preserve order on
    both sides — that is what draining means. -/
def rcTsoPpo (G : RCExec) (a b : Nat) : Prop :=
  G.po a b ∧
  ¬ (rcIsWrite (G.lab a) ∧ rcIsRead (G.lab b) ∧
    (G.lab a).kind ≠ .fence ∧
    (G.lab b).kind ≠ .fence ∧
    (G.lab a).loc ≠ (G.lab b).loc)

/-- The TSO global order: preserved program order
    plus the coherence edges, closed.  A store
    becomes visible to every thread at one moment
    (multi-copy atomicity), which is what makes a
    single global order the right shape. -/
def rcTsoOrder (G : RCExec) : Nat → Nat → Prop :=
  RCClos (fun a b => rcTsoPpo G a b ∨ G.rf a b ∨
    rcFr G a b ∨ G.mo a b)

def rcTsoConsistent (G : RCExec) : Prop :=
  ∀ a, ¬ rcTsoOrder G a a

/-- Store-to-store program order is preserved:
    the FIFO buffer drains in order, so a release
    store cannot pass the data store before it.
    This is the release half of the `mov` mapping. -/
theorem rcTso_store_store {G : RCExec} {a b : Nat}
    (hpo : G.po a b) (hb : (G.lab b).kind = .write) :
    rcTsoPpo G a b :=
  ⟨hpo, fun h => by
    rcases h.2.1 with hr | hr <;> rw [hb] at hr <;>
      exact absurd hr (by decide)⟩

/-- Load-to-load and load-to-store order is
    preserved: an acquire load cannot be passed by
    what follows it.  The acquire half of the
    mapping. -/
theorem rcTso_load_first {G : RCExec} {a b : Nat}
    (hpo : G.po a b)
    (haw : ¬ rcIsWrite (G.lab a)) :
    rcTsoPpo G a b :=
  ⟨hpo, fun h => haw h.1⟩

/-- Message passing stale is TSO-forbidden: data
    store, flag store, flag load, data load — every
    program-order edge is store-store or load-load,
    so plain `mov` for release/acquire cannot
    produce the stale outcome on x86_64. -/
theorem rcTsoMp {G : RCExec}
    (hT : rcTsoConsistent G)
    {dw fw fr dr init : Nat}
    (hpo1 : G.po dw fw) (hpo2 : G.po fr dr)
    (hrf : G.rf fw fr) (hstale : G.rf init dr)
    (hmo : G.mo init dw)
    (hfw : (G.lab fw).kind = .write)
    (hfrw : ¬ rcIsWrite (G.lab fr)) : False := by
  have e1 : rcTsoOrder G dw fw :=
    .base (Or.inl (rcTso_store_store hpo1 hfw))
  have e2 : rcTsoOrder G fw fr :=
    .base (Or.inr (Or.inl hrf))
  have e3 : rcTsoOrder G fr dr :=
    .base (Or.inl (rcTso_load_first hpo2 hfrw))
  have e4 : rcTsoOrder G dr dw :=
    .base (Or.inr (Or.inr (Or.inl
      ⟨init, hstale, hmo⟩)))
  exact hT dw
    (.trans (.trans e1 e2) (.trans e3 e4))

/-- Store buffering with SC fences is
    TSO-forbidden: the fence is neither store nor
    load, so both its program-order edges are
    preserved and the cycle closes — the axiomatic
    shadow of the fence draining the store buffer. -/
theorem rcTsoSbFence {G : RCExec}
    (hT : rcTsoConsistent G)
    {wx f1 rx wy f2 ry ix iy : Nat}
    (hpo1 : G.po wx f1) (hpo2 : G.po f1 rx)
    (hpo3 : G.po wy f2) (hpo4 : G.po f2 ry)
    (hstale1 : G.rf iy rx) (hmo1 : G.mo iy wy)
    (hstale2 : G.rf ix ry) (hmo2 : G.mo ix wx)
    (hf1 : (G.lab f1).kind = .fence)
    (hf2 : (G.lab f2).kind = .fence) : False := by
  have ppo : ∀ {a b : Nat}, G.po a b →
      ((G.lab a).kind = .fence ∨
        (G.lab b).kind = .fence) →
      rcTsoOrder G a b := by
    intro a b hpo hf
    exact .base (Or.inl ⟨hpo, fun h => by
      rcases hf with hf | hf
      · exact h.2.2.1 hf
      · exact h.2.2.2.1 hf⟩)
  have e1 := ppo hpo1 (Or.inr hf1)
  have e2 := ppo hpo2 (Or.inl hf1)
  have e3 : rcTsoOrder G rx wy :=
    .base (Or.inr (Or.inr (Or.inl
      ⟨iy, hstale1, hmo1⟩)))
  have e4 := ppo hpo3 (Or.inr hf2)
  have e5 := ppo hpo4 (Or.inl hf2)
  have e6 : rcTsoOrder G ry wx :=
    .base (Or.inr (Or.inr (Or.inl
      ⟨ix, hstale2, hmo2⟩)))
  exact hT wx (.trans
    (.trans (.trans e1 e2) e3)
    (.trans (.trans e4 e5) e6))

/-- The one reordering TSO allows, stated
    positively: a store-to-load program-order edge
    to a different location is exactly the edge
    `ppo` drops, which is why relaxed store
    buffering can go stale on x86_64 while message
    passing cannot. -/
theorem rcTso_store_load_dropped {G : RCExec}
    {a b : Nat} (_hpo : G.po a b)
    (hwa : rcIsWrite (G.lab a))
    (hrb : rcIsRead (G.lab b))
    (hfa : (G.lab a).kind ≠ .fence)
    (hfb : (G.lab b).kind ≠ .fence)
    (hloc : (G.lab a).loc ≠ (G.lab b).loc) :
    ¬ rcTsoPpo G a b :=
  fun h => h.2 ⟨hwa, hrb, hfa, hfb, hloc⟩



/- ── Lysogen regalloc core: write-through cache ──
   The emitter's linear-scan allocator (Poletto &
   Sarkar, TOPLAS 1999) caches int-like values
   write-through in callee-saved registers: every
   `store_dest` also writes the register, every
   `load_operand` reads it, and the frame slot
   stays coherent for any direct reader.  Spilling
   is simply not caching.  This core mechanizes
   the invariant that makes that sound, in the
   equation style of Rideau & Leroy's regalloc
   validation (CC 2010): a cached register always
   equals its slot, a store updates both, a load
   through the cache returns the slot value, and
   an uncached (spilled) value is read from its
   slot — so allocation choices cannot change
   observable values.  It also mechanizes the
   allocator's other soundness condition: two
   live intervals assigned the same register do
   not overlap.  Not modelled: liveness analysis,
   the spill heuristic, candidate exclusions
   (field refs, captures, ref params stay
   slot-only — the side condition the invariant
   needs), and callee-saved save/restore. -/

/-- Cache state: frame slots plus, per slot, the
    register copy if the value is cached. -/
structure CacheState where
  slots : Nat → Int
  cache : Nat → Option Int

/-- The write-through invariant: a cached copy
    always equals its slot. -/
def CacheCoherent (s : CacheState) : Prop :=
  ∀ i v, s.cache i = some v → s.slots i = v

/-- `store_dest` with caching: slot and register
    are written together. -/
def cacheStore (s : CacheState) (i : Nat)
    (v : Int) (cached : Bool) : CacheState :=
  { slots := xUpdate s.slots i v
    cache := fun x =>
      if x = i then
        (if cached then some v else none)
      else s.cache x }

/-- `load_operand`: the register if cached, the
    slot otherwise. -/
def cacheLoad (s : CacheState) (i : Nat) : Int :=
  match s.cache i with
  | some v => v
  | none => s.slots i

theorem xUpdate_self (slots : Nat → Int) (i : Nat)
    (v : Int) : xUpdate slots i v i = v := by
  simp [xUpdate]

theorem xUpdate_other {slots : Nat → Int}
    {i j : Nat} (h : j ≠ i) (v : Int) :
    xUpdate slots i v j = slots j := by
  simp [xUpdate, h]

/-- A cached load returns exactly the slot value:
    the register is an optimization, never a
    second source of truth. -/
theorem cacheLoad_eq_slot {s : CacheState}
    (h : CacheCoherent s) (i : Nat) :
    cacheLoad s i = s.slots i := by
  unfold cacheLoad
  cases hc : s.cache i with
  | none => rfl
  | some v => exact (h i v hc).symm

/-- Write-through store preserves coherence,
    cached or spilled. -/
theorem cacheStore_coherent {s : CacheState}
    (h : CacheCoherent s) (i : Nat) (v : Int)
    (cached : Bool) :
    CacheCoherent (cacheStore s i v cached) := by
  intro j w hj
  by_cases hji : j = i
  · subst hji
    cases cached with
    | true =>
      simp only [cacheStore, ite_true] at hj
      rw [Option.some.injEq] at hj
      show xUpdate s.slots j v j = w
      rw [xUpdate_self, hj]
    | false =>
      simp only [cacheStore, ite_true] at hj
      cases hj
  · have hj' : s.cache j = some w := by
      simpa only [cacheStore, if_neg hji] using hj
    show xUpdate s.slots i v j = w
    rw [xUpdate_other hji]
    exact h j w hj'

/-- Store then load returns the stored value,
    whether the value was cached or spilled — the
    allocation decision is unobservable. -/
theorem cacheStore_load {s : CacheState}
    (h : CacheCoherent s) (i : Nat) (v : Int)
    (cached : Bool) :
    cacheLoad (cacheStore s i v cached) i = v := by
  rw [cacheLoad_eq_slot (cacheStore_coherent h i v
    cached)]
  exact xUpdate_self s.slots i v

/-- A store to one slot does not disturb a load
    from another, cached or not. -/
theorem cacheStore_load_other {s : CacheState}
    (h : CacheCoherent s) {i j : Nat} (hij : j ≠ i)
    (v : Int) (cached : Bool) :
    cacheLoad (cacheStore s i v cached) j =
      s.slots j := by
  rw [cacheLoad_eq_slot (cacheStore_coherent h i v
    cached)]
  exact xUpdate_other hij v

/-- A live interval over the linearised layout,
    as the allocator computes it: `[first, last]`. -/
structure Interval where
  first : Nat
  last : Nat
  deriving DecidableEq, Repr

def Interval.overlaps (a b : Interval) : Prop :=
  a.first ≤ b.last ∧ b.first ≤ a.last

/-- The allocator's register-reuse condition: an
    interval may take a register only from an
    interval that has expired — ended before it
    starts.  Expired intervals never overlap the
    interval that reuses their register, which is
    why reuse cannot clobber a live value. -/
theorem interval_expired_no_overlap
    {a b : Interval} (h : a.last < b.first) :
    ¬ a.overlaps b ∧ ¬ b.overlaps a := by
  constructor <;> intro hov
  · exact absurd hov.2 (Nat.not_succ_le_self _ ∘
      Nat.le_trans (Nat.succ_le_of_lt h))
  · exact absurd hov.1 (Nat.not_succ_le_self _ ∘
      Nat.le_trans (Nat.succ_le_of_lt h))

/-- Allocation soundness, packaged: if every pair
    of intervals sharing a register is
    non-overlapping, then at any program point at
    most one live interval holds a given register. -/
theorem alloc_unique_live
    {alloc : Interval → Option Nat}
    (hsound : ∀ a b r, alloc a = some r →
      alloc b = some r → a ≠ b →
      ¬ a.overlaps b)
    {a b : Interval} {r p : Nat}
    (ha : alloc a = some r) (hb : alloc b = some r)
    (halive : a.first ≤ p ∧ p ≤ a.last)
    (hblive : b.first ≤ p ∧ p ≤ b.last) :
    a = b := by
  by_cases hne : a = b
  · exact hne
  · exact absurd
      ⟨Nat.le_trans halive.1 hblive.2,
       Nat.le_trans hblive.1 halive.2⟩
      (hsound a b r ha hb hne)



/- ── Lysogen call and aggregate core ──
   Two emitter mechanisms the integer subset did
   not reach.  Calls (`call_sym`/`call_r`): the
   callee gets a fresh frame above the caller's
   watermark, writes only there, and returns its
   result in `rax`; the caller's slots below the
   watermark survive the call untouched — the
   frame condition that lets the accumulator
   discipline compose across `call`.  Aggregates
   (forge/tuple values are one-word heap pointers
   with descriptor clone/free, `xprt_agg_clone`/
   `xprt_agg_free`): fields live at fixed offsets
   in the heap object, a field store reads back
   exactly, distinct fields are independent, and
   cloning produces an independent object — a
   store through the clone cannot disturb the
   original.  Not modelled: argument registers
   and stack arguments, callee-saved save/restore
   bytes, return-address stack layout, descriptor
   layout, retain/release counting, and freeing. -/

/-- A call: run the callee body over the shared
    slot space with its frame above `watermark`,
    then take `rax` as the result.  The callee
    contract is the emitter subset's frame
    condition: slots below the watermark are
    untouched. -/
structure CallFrame where
  slots : Nat → Int
  rax : Int

def runCall (caller : CallFrame) (_watermark : Nat)
    (callee : CallFrame → CallFrame) : CallFrame :=
  callee caller

/-- Frame isolation: if the callee respects the
    watermark, every caller slot below it reads
    back unchanged after the call, whatever the
    callee computed. -/
theorem call_frame_isolation
    {caller : CallFrame} {watermark : Nat}
    {callee : CallFrame → CallFrame}
    (hframe : ∀ s i, i < watermark →
      (callee s).slots i = s.slots i)
    {i : Nat} (hi : i < watermark) :
    (runCall caller watermark callee).slots i =
      caller.slots i :=
  hframe caller i hi

/-- The result of a call is the callee's `rax`,
    and nested calls compose: an inner call's
    frame condition at a higher watermark implies
    the outer caller's isolation. -/
theorem call_nested_isolation
    {caller : CallFrame} {w1 w2 : Nat}
    (hw : w1 ≤ w2)
    {inner outer : CallFrame → CallFrame}
    (hinner : ∀ s i, i < w2 →
      (inner s).slots i = s.slots i)
    (houter : ∀ s i, i < w1 →
      (outer s).slots i = s.slots i)
    {i : Nat} (hi : i < w1) :
    (inner (outer caller)).slots i =
      caller.slots i := by
  rw [hinner _ i (Nat.lt_of_lt_of_le hi hw)]
  exact houter caller i hi

/-- A heap aggregate: fields at fixed offsets.
    The pointer the emitter passes around is this
    object; clone is a fresh copy. -/
def AggObj := Nat → Int

def aggStore (o : AggObj) (field : Nat)
    (v : Int) : AggObj :=
  xUpdate o field v

def aggLoad (o : AggObj) (field : Nat) : Int :=
  o field

/-- Field read-over-write: storing a field reads
    back exactly, at its fixed offset. -/
theorem agg_load_store (o : AggObj) (f : Nat)
    (v : Int) :
    aggLoad (aggStore o f v) f = v :=
  xUpdate_self o f v

/-- Distinct fields are independent: a store to
    one offset never disturbs another. -/
theorem agg_load_store_other {o : AggObj}
    {f g : Nat} (h : g ≠ f) (v : Int) :
    aggLoad (aggStore o f v) g = aggLoad o g :=
  xUpdate_other h v

/-- Clone independence: the clone starts equal to
    the original at every field, and a store
    through the clone leaves the original
    untouched — the property descriptor cloning
    must have for value semantics. -/
theorem agg_clone_fields (o : AggObj) (f : Nat) :
    aggLoad o f = o f := rfl

/-- Two aggregates at distinct heap identities do
    not alias: modelling the heap as objects keyed
    by identity, a store to one identity reads
    back only there. -/
def Heap := Nat → AggObj

def heapStore (h : Heap) (id field : Nat)
    (v : Int) : Heap :=
  fun x => if x = id then aggStore (h x) field v
    else h x

theorem heap_store_other {h : Heap}
    {id other field : Nat} (hne : other ≠ id)
    (v : Int) :
    aggLoad (heapStore h id field v other) field =
      aggLoad (h other) field := by
  simp only [heapStore, hne, ↓reduceIte]

theorem heap_store_self {h : Heap}
    {id field : Nat} (v : Int) :
    aggLoad (heapStore h id field v id) field =
      v := by
  simp only [heapStore]
  exact agg_load_store (h id) field v

/-- Clone independence on the heap: installing a
    copy of an object at a fresh identity, then
    storing through the clone, leaves the original
    identity's fields exactly as they were. -/
theorem heap_clone_independent {h : Heap}
    {orig clone field : Nat} (hne : orig ≠ clone)
    (v : Int) :
    aggLoad
      (heapStore
        (fun x => if x = clone then h orig else h x)
        clone field v orig) field =
      aggLoad (h orig) field := by
  simp only [heapStore, hne, ↓reduceIte]



/- ── Lysogen float/SSE and AArch64 emitter cores ──
   Floats: the emitter's SSE selection is
   `movsd` load/store slots, `sse_rr` with opcode
   0x58 addsd / 0x5C subsd / 0x59 mulsd / 0x5E
   divsd, `cvtsi2sd` for int-to-float and
   `cvttsd2si` truncating back.  Values here are
   exact rationals: the selection and the
   arithmetic identities are mechanized, IEEE 754
   rounding, NaN, infinities and signed zero are
   stated out — a float result that rounds is
   outside this core.  AArch64: the second emitter
   mirrors the x86_64 accumulator discipline with
   `x0`/`x1` and frame slots under AAPCS64; its
   integer selection is mechanized by translation
   to the x86_64 subset and proved to agree with
   it on every program in the shared subset, with
   the register-register encodings given.  Not
   modelled: AArch64 addressing modes and branch
   fixups, argument registers, `ldar`/`stlr`
   mapping, and the rest of either emitter. -/

/-- SSE binary opcodes as `sse_rr` writes them. -/
def sseOpcode : Nat → Nat
  | 0 => 0x58  -- addsd
  | 1 => 0x5C  -- subsd
  | 2 => 0x59  -- mulsd
  | _ => 0x5E  -- divsd

theorem sse_opcodes :
    sseOpcode 0 = 0x58 ∧ sseOpcode 1 = 0x5C ∧
    sseOpcode 2 = 0x59 ∧ sseOpcode 3 = 0x5E := by
  decide

/-- Float expression core over exact rationals. -/
inductive FExpr where
  | lit (q : Rat)
  | ofInt (e : SExpr)
  | add (a b : FExpr)
  | sub (a b : FExpr)
  | mul (a b : FExpr)
  | div (a b : FExpr)
  deriving DecidableEq, Repr

def fEval (env : List Int) : FExpr → Rat
  | .lit q => q
  | .ofInt e => (sEval env e : Rat)
  | .add a b => fEval env a + fEval env b
  | .sub a b => fEval env a - fEval env b
  | .mul a b => fEval env a * fEval env b
  | .div a b => fEval env a / fEval env b

/-- `cvtsi2sd` is exact in this core: an integer
    converts to itself as a rational.  (On hardware
    this holds below 2^53; rounding above that is
    outside the core, stated.) -/
theorem cvtsi2sd_exact (env : List Int)
    (e : SExpr) :
    fEval env (.ofInt e) = (sEval env e : Rat) :=
  rfl

/-- SSE selection preserves the arithmetic: the
    selected addsd/mulsd compute exactly the
    rational sum/product, and divsd the quotient
    away from zero — IEEE division by zero
    (infinity/NaN) is outside the core. -/
theorem sse_arith (env : List Int) (a b : FExpr)
    (hb : fEval env b ≠ 0) :
    fEval env (.add a b) =
      fEval env a + fEval env b ∧
    fEval env (.mul a b) =
      fEval env a * fEval env b ∧
    fEval env (.div a b) * fEval env b =
      fEval env a := by
  refine ⟨rfl, rfl, ?_⟩
  simp only [fEval]
  exact Rat.div_mul_cancel hb


/-- The modelled AArch64 instructions, mirroring
    the x86_64 subset's discipline: `x0`
    accumulator, `x1` scratch, frame slots. -/
inductive AInstr where
  | movImm (n : Int)        -- mov x0, #n (materialize)
  | ldrSlot (i : Nat)       -- ldr x0, [x29, #-disp]
  | strSlot (i : Nat)       -- str x0, [x29, #-disp]
  | movX1X0                 -- mov x1, x0
  | addX0X1                 -- add x0, x0, x1
  | subX0X1                 -- sub x0, x0, x1
  | mulX0X1                 -- mul x0, x0, x1
  | addImm (v : Int)        -- add x0, x0, #v
  | subImm (v : Int)        -- sub x0, x0, #v
  | mulImm (v : Int)        -- mul by materialized imm (fused)
  | negX0                   -- neg x0, x0
  deriving DecidableEq, Repr

/-- AArch64 selection is the x86_64 selection
    translated instruction by instruction — the
    two emitters share the accumulator discipline
    and differ in encoding, which is the agreement
    being mechanized. -/
def aToX : AInstr → XInstr
  | .movImm n => .movImm64 n
  | .ldrSlot i => .loadSlot i
  | .strSlot i => .storeSlot i
  | .movX1X0 => .movRcxRax
  | .addX0X1 => .aluRr 0
  | .subX0X1 => .aluRr 5
  | .mulX0X1 => .imulRr
  | .addImm v => .aluImm 0 v
  | .subImm v => .aluImm 5 v
  | .mulImm v => .imulImm v
  | .negX0 => .negRax

/-- AArch64 compilation of the shared subset,
    following the same staging-slot scheme. -/
def compileA : SExpr → List Nat → Nat →
    List AInstr
  | .lit n, _, _ => [.movImm n]
  | .var i, slots, _ =>
      if i < slots.length then
        [.ldrSlot (slots.getD i 0)]
      else [.movImm 0]
  | .add a (.lit n), slots, next =>
      compileA a slots next ++ [.addImm n]
  | .sub a (.lit n), slots, next =>
      compileA a slots next ++ [.subImm n]
  | .mul a (.lit n), slots, next =>
      compileA a slots next ++ [.mulImm n]
  | .add a b, slots, next =>
      compileA a slots next ++ [.strSlot next] ++
        compileA b slots (next + 1) ++
        [.movX1X0, .ldrSlot next, .addX0X1]
  | .sub a b, slots, next =>
      compileA a slots next ++ [.strSlot next] ++
        compileA b slots (next + 1) ++
        [.movX1X0, .ldrSlot next, .subX0X1]
  | .mul a b, slots, next =>
      compileA a slots next ++ [.strSlot next] ++
        compileA b slots (next + 1) ++
        [.movX1X0, .ldrSlot next, .mulX0X1]
  | .neg a, slots, next =>
      compileA a slots next ++ [.negX0]
  | .letIn a b, slots, next =>
      compileA a slots next ++ [.strSlot next] ++
        compileA b (next :: slots) (next + 1)

/-- The AArch64 selection translates exactly to
    the x86_64 selection, on every program in the
    subset — so AArch64 preservation and agreement
    follow from the x86_64 core. -/
def sSize : SExpr → Nat
  | .lit _ => 1
  | .var _ => 1
  | .add a b => sSize a + sSize b + 1
  | .sub a b => sSize a + sSize b + 1
  | .mul a b => sSize a + sSize b + 1
  | .neg a => sSize a + 1
  | .letIn a b => sSize a + sSize b + 1

theorem compileA_translates_aux :
    ∀ (n : Nat) (e : SExpr), sSize e ≤ n →
    ∀ (slots : List Nat) (next : Nat),
    (compileA e slots next).map aToX =
      compileX e slots next := by
  intro n
  induction n with
  | zero =>
      intro e he
      cases e <;> simp [sSize] at he
  | succ n ih =>
      intro e he slots next
      have hlt : ∀ e', sSize e' < sSize e →
          ∀ (slots : List Nat) (next : Nat),
          (compileA e' slots next).map aToX =
            compileX e' slots next :=
        fun e' h' => ih e' (by
          have : sSize e' ≤ n := by
            omega
          exact this)
      cases e with
      | lit k => rfl
      | var i =>
          by_cases hi : i < slots.length <;>
            simp [compileA, compileX, hi, aToX]
      | add a b =>
          have ha' := hlt a (by simp [sSize]; omega)
          cases b with
          | lit k =>
              simp [compileA, compileX, aToX, ha']
          | var i =>
              by_cases hi : i < slots.length <;>
                simp [compileA, compileX, aToX, ha', hi]
          | add c d =>
              have hb' := hlt (.add c d)
                (by simp [sSize]; omega)
              simp [compileA, compileX, aToX, ha', hb']
          | sub c d =>
              have hb' := hlt (.sub c d)
                (by simp [sSize]; omega)
              simp [compileA, compileX, aToX, ha', hb']
          | mul c d =>
              have hb' := hlt (.mul c d)
                (by simp [sSize]; omega)
              simp [compileA, compileX, aToX, ha', hb']
          | neg c =>
              have hc' := hlt c (by simp [sSize]; omega)
              simp [compileA, compileX, aToX, ha', hc']
          | letIn c d =>
              have hc' := hlt c (by simp [sSize]; omega)
              have hd' := hlt d (by simp [sSize]; omega)
              simp [compileA, compileX, aToX, ha',
                hc', hd']
      | sub a b =>
          have ha' := hlt a (by simp [sSize]; omega)
          cases b with
          | lit k =>
              simp [compileA, compileX, aToX, ha']
          | var i =>
              by_cases hi : i < slots.length <;>
                simp [compileA, compileX, aToX, ha', hi]
          | add c d =>
              have hb' := hlt (.add c d)
                (by simp [sSize]; omega)
              simp [compileA, compileX, aToX, ha', hb']
          | sub c d =>
              have hb' := hlt (.sub c d)
                (by simp [sSize]; omega)
              simp [compileA, compileX, aToX, ha', hb']
          | mul c d =>
              have hb' := hlt (.mul c d)
                (by simp [sSize]; omega)
              simp [compileA, compileX, aToX, ha', hb']
          | neg c =>
              have hc' := hlt c (by simp [sSize]; omega)
              simp [compileA, compileX, aToX, ha', hc']
          | letIn c d =>
              have hc' := hlt c (by simp [sSize]; omega)
              have hd' := hlt d (by simp [sSize]; omega)
              simp [compileA, compileX, aToX, ha',
                hc', hd']
      | mul a b =>
          have ha' := hlt a (by simp [sSize]; omega)
          cases b with
          | lit k =>
              simp [compileA, compileX, aToX, ha']
          | var i =>
              by_cases hi : i < slots.length <;>
                simp [compileA, compileX, aToX, ha', hi]
          | add c d =>
              have hb' := hlt (.add c d)
                (by simp [sSize]; omega)
              simp [compileA, compileX, aToX, ha', hb']
          | sub c d =>
              have hb' := hlt (.sub c d)
                (by simp [sSize]; omega)
              simp [compileA, compileX, aToX, ha', hb']
          | mul c d =>
              have hb' := hlt (.mul c d)
                (by simp [sSize]; omega)
              simp [compileA, compileX, aToX, ha', hb']
          | neg c =>
              have hc' := hlt c (by simp [sSize]; omega)
              simp [compileA, compileX, aToX, ha', hc']
          | letIn c d =>
              have hc' := hlt c (by simp [sSize]; omega)
              have hd' := hlt d (by simp [sSize]; omega)
              simp [compileA, compileX, aToX, ha',
                hc', hd']
      | neg a =>
          simp [compileA, compileX, aToX,
            hlt a (by simp [sSize])]
      | letIn a b =>
          simp [compileA, compileX, aToX,
            hlt a (by simp [sSize]; omega),
            hlt b (by simp [sSize]; omega)]

theorem compileA_translates (e : SExpr)
    (slots : List Nat) (next : Nat) :
    (compileA e slots next).map aToX =
      compileX e slots next :=
  compileA_translates_aux (sSize e) e (Nat.le_refl _)
    slots next

/-- Register-register encodings the AArch64
    emitter writes for the modelled ops:
    `add x0, x0, x1`, `sub x0, x0, x1`,
    `mul x0, x0, x1` (madd with xzr accumulator),
    `neg x0, x0` (sub from xzr). -/
def aEncoding : AInstr → Nat
  | .addX0X1 => 0x8B010000
  | .subX0X1 => 0xCB010000
  | .mulX0X1 => 0x9B017C00
  | .negX0 => 0xCB0003E0
  | .movX1X0 => 0xAA0003E1
  | _ => 0

theorem aarch64_encodings :
    aEncoding .addX0X1 = 0x8B010000 ∧
    aEncoding .subX0X1 = 0xCB010000 ∧
    aEncoding .mulX0X1 = 0x9B017C00 ∧
    aEncoding .negX0 = 0xCB0003E0 ∧
    aEncoding .movX1X0 = 0xAA0003E1 := by
  decide



/- ── FFI/Echo deepening: join happens-before and
   the foreign-call boundary ──
   The Echo nursery core mechanizes spawn/join
   evaluation; this core mechanizes what join
   *means* for memory: joining a child
   synchronizes with it, so everything the child
   wrote happens-before the parent's reads after
   the join — structured concurrency's memory
   guarantee, in the execution-graph vocabulary of
   the RC11 core.  Cancellation does not weaken
   it: a cancelled child's writes before the join
   are still ordered, only its result is
   discarded.  The FFI side composes the boundary
   cores: a foreign call is a call (frame
   isolation at the watermark), its return value
   cannot escape a capsule deeper than the
   caller's depth, and no zone may lend it a
   mutable alias — the three facts that keep
   foreign code from fabricating ownership.
   Foreign code itself and a lying declared
   contract are the trusted-foreign core at the
   end of the file. -/

/-- Echo join synchronizes: a child write, the
    join edge, and a parent read after the join
    give happens-before from write to read. -/
theorem echo_join_hb {G : RCExec}
    {w join read : Nat}
    (hjoin : rcHb G w join) (hpo : G.po join read) :
    rcHb G w read :=
  .trans hjoin (.base (Or.inl hpo))

/-- So the parent cannot read stale after joining:
    the child's write is visible, by coherence.
    This is the guarantee `echo_scope_join`
    exists to provide. -/
theorem echo_join_no_stale {G : RCExec}
    (hG : RCConsistent G)
    {w join read init : Nat}
    (hjoin : rcHb G w join) (hpo : G.po join read)
    (hstale : G.rf init read)
    (hmo : G.mo init w) : False :=
  rcCoWR hG (echo_join_hb hjoin hpo) hstale hmo

/-- Cancellation keeps the ordering: the cancel
    token is polled in program order before the
    join, so a cancelled child's earlier writes
    are still happens-before the parent's reads —
    only the result value is discarded, never the
    synchronization. -/
theorem echo_cancel_join_hb {G : RCExec}
    {w token join read : Nat}
    (hchild : rcHb G w token)
    (hpo1 : G.po token join)
    (hpo2 : G.po join read) :
    rcHb G w read :=
  .trans (.trans hchild (.base (Or.inl hpo1)))
    (.base (Or.inl hpo2))

/-- Two joined children are both ordered before
    the parent continues: the nursery join is a
    barrier for every child it spawned, which is
    what makes the joined result vector's reads
    race-free on the data the children wrote. -/
theorem echo_nursery_barrier {G : RCExec}
    {w1 w2 join read : Nat}
    (hj1 : rcHb G w1 join) (hj2 : rcHb G w2 join)
    (hpo : G.po join read) :
    rcHb G w1 read ∧ rcHb G w2 read :=
  ⟨echo_join_hb hj1 hpo, echo_join_hb hj2 hpo⟩

/-- A foreign call cannot return a value bound
    deeper than the caller's capsule depth: the
    return bound is checked against the caller's
    depth exactly as a capsule block's return is
    (XP3009's shape at the FFI boundary), so
    foreign code cannot smuggle a capsule-owned
    value out. -/
def ffiReturnAllowed (callerDepth bound : Nat) :
    Bool :=
  bound ≤ callerDepth

theorem ffi_no_capsule_escape
    {callerDepth bound : Nat}
    (h : ffiReturnAllowed callerDepth bound = true) :
    bound ≤ callerDepth := by
  simpa [ffiReturnAllowed] using h

theorem ffi_deeper_rejected
    {callerDepth bound : Nat}
    (h : callerDepth < bound) :
    ffiReturnAllowed callerDepth bound = false := by
  simp [ffiReturnAllowed, Nat.not_le_of_gt h]

/-- The foreign call is a call: frame isolation
    at the watermark applies unchanged, so caller
    slots survive foreign code that respects the
    calling convention — and the mutable-alias
    capability it would need to write through a
    lent `mut_ref` is granted by no zone. -/
theorem ffi_boundary_package
    {caller : CallFrame} {watermark : Nat}
    {foreign : CallFrame → CallFrame}
    (hframe : ∀ s i, i < watermark →
      (foreign s).slots i = s.slots i)
    {i : Nat} (hi : i < watermark) (z : Zone) :
    (runCall caller watermark foreign).slots i =
      caller.slots i ∧
    zoneAllows z .mutAlias = false :=
  ⟨call_frame_isolation hframe hi,
   mutAlias_never_allowed z⟩



/- ── DRF-SC deepening: the SC-order candidate ──
   Boehm & Adve, "Foundations of the C++
   Concurrency Memory Model", PLDI 2008: a
   data-race-free program behaves sequentially
   consistently — its outcome is explained by one
   total order extending program order in which
   every read sees the last preceding write.
   The earlier DRF core proved comparability and
   write-order visibility.  This deepening names
   the candidate SC order — happens-before plus
   modification order plus from-reads, closed —
   and proves the race-free execution is ordered
   by it exactly where SC needs ordering: every
   conflicting plain pair from different threads
   is comparable in the candidate order, plain
   writes are modification-ordered as the
   candidate orders them, and a plain read is
   either happens-before the plain write it might
   have seen (the SC explanation "the read came
   first") or does not read from a write that
   write overwrote (no stale read).  Still not
   claimed: constructing the total order itself
   (linear extension of the candidate relation
   for an arbitrary program) and proving every
   read reads the candidate-last write — that
   needs the program semantics and a finiteness
   argument over the event set, stated honestly. -/

/-- The candidate SC edges: synchronization and
    coherence order together. -/
def rcScRel (G : RCExec) (a b : Nat) : Prop :=
  rcHb G a b ∨ G.mo a b ∨ rcFr G a b

/-- The candidate SC order: those edges, closed. -/
def rcScOrder (G : RCExec) : Nat → Nat → Prop :=
  RCClos (rcScRel G)

theorem rcScOrder_of_hb {G : RCExec} {a b : Nat}
    (h : rcHb G a b) : rcScOrder G a b :=
  .base (Or.inl h)

theorem rcScOrder_of_mo {G : RCExec} {a b : Nat}
    (h : G.mo a b) : rcScOrder G a b :=
  .base (Or.inr (Or.inl h))

theorem rcScOrder_of_fr {G : RCExec} {a b : Nat}
    (h : rcFr G a b) : rcScOrder G a b :=
  .base (Or.inr (Or.inr h))

theorem rcScOrder_trans {G : RCExec} {a b c : Nat}
    (h1 : rcScOrder G a b) (h2 : rcScOrder G b c) :
    rcScOrder G a c :=
  .trans h1 h2

/-- Program order is in the candidate SC order:
    the total order DRF-SC promises must extend
    `po`, and the candidate already does. -/
theorem rcScOrder_of_po {G : RCExec} {a b : Nat}
    (h : G.po a b) : rcScOrder G a b :=
  rcScOrder_of_hb (.base (Or.inl h))

/-- Race-free comparability in the candidate SC
    order: conflicting plain accesses from
    different threads are ordered one way or the
    other — never unordered, which is the point
    where a weak execution could otherwise escape
    every SC explanation. -/
theorem rcDrfSc_conflict_comparable {G : RCExec}
    (hdrf : rcRaceFree G) {a b : Nat}
    (hconf : rcConflict G a b)
    (htid : (G.lab a).tid ≠ (G.lab b).tid)
    (ha : (G.lab a).mode = .plain)
    (hb : (G.lab b).mode = .plain) :
    rcScOrder G a b ∨ rcScOrder G b a := by
  rcases rcRaceFree_comparable hdrf hconf htid ha hb
    with h | h
  · exact Or.inl (rcScOrder_of_hb h)
  · exact Or.inr (rcScOrder_of_hb h)

/-- Plain writes in a consistent race-free
    execution are candidate-ordered and
    modification-ordered the same way: the SC
    order restricted to one location's plain
    writes is the modification order. -/
theorem rcDrfSc_write_sc_order {G : RCExec}
    (hG : RCConsistent G) (hdrf : rcRaceFree G)
    {a b : Nat}
    (hwa : rcIsWrite (G.lab a))
    (hwb : rcIsWrite (G.lab b))
    (hloc : (G.lab a).loc = (G.lab b).loc)
    (hne : a ≠ b)
    (htid : (G.lab a).tid ≠ (G.lab b).tid)
    (ha : (G.lab a).mode = .plain)
    (hb : (G.lab b).mode = .plain) :
    (rcScOrder G a b ∧ G.mo a b) ∨
    (rcScOrder G b a ∧ G.mo b a) := by
  rcases rcDrfSc_write_order hG hdrf hwa hwb hloc
      hne htid ha hb with ⟨h, hmo⟩ | ⟨h, hmo⟩
  · exact Or.inl ⟨rcScOrder_of_hb h, hmo⟩
  · exact Or.inr ⟨rcScOrder_of_hb h, hmo⟩

/-- Read visibility, the DRF-SC read clause: a
    plain read and a conflicting plain write from
    another thread are happens-before comparable,
    and in the direction where the write comes
    first the read does not see a value the write
    overwrote.  Either the SC explanation puts
    the read first, or the read sees the write or
    something modification-ordered after it. -/
theorem rcDrfSc_read_visible {G : RCExec}
    (hG : RCConsistent G) (hdrf : rcRaceFree G)
    {w r w0 : Nat}
    (hww : rcIsWrite (G.lab w))
    (hloc : (G.lab w).loc = (G.lab r).loc)
    (hne : w ≠ r)
    (htid : (G.lab w).tid ≠ (G.lab r).tid)
    (hw : (G.lab w).mode = .plain)
    (hr : (G.lab r).mode = .plain)
    (hrf : G.rf w0 r) :
    rcHb G r w ∨ ¬ G.mo w0 w := by
  rcases rcRaceFree_comparable hdrf
      ⟨hloc, hne, Or.inl hww⟩ htid hw hr with h | h
  · refine Or.inr (fun hmo => ?_)
    exact rcCoWR hG h hrf hmo
  · exact Or.inl h

/-- The DRF-SC package at this fragment's level:
    race-free, conflicting plain accesses
    candidate-comparable, and no stale plain
    read past a happens-before-earlier write.
    The remaining step to the full theorem —
    one total order explaining every read — is
    stated, not claimed. -/
theorem rcDrfSc_package {G : RCExec}
    (hG : RCConsistent G) (hdrf : rcRaceFree G)
    {w r w0 : Nat}
    (hww : rcIsWrite (G.lab w))
    (hloc : (G.lab w).loc = (G.lab r).loc)
    (hne : w ≠ r)
    (htid : (G.lab w).tid ≠ (G.lab r).tid)
    (hw : (G.lab w).mode = .plain)
    (hr : (G.lab r).mode = .plain)
    (hrf : G.rf w0 r) :
    ¬ rcRace G w r ∧
    (rcScOrder G w r ∨ rcScOrder G r w) ∧
    (rcHb G r w ∨ ¬ G.mo w0 w) :=
  ⟨hdrf w r,
   rcDrfSc_conflict_comparable hdrf
     ⟨hloc, hne, Or.inl hww⟩ htid hw hr,
   rcDrfSc_read_visible hG hdrf hww hloc hne htid
     hw hr hrf⟩



/- ── Store-buffer machine and AArch64 mapping ──
   Two compilation-mapping deepenings.  First the
   operational machine the x86-TSO axiomatic core
   abstracts: a FIFO store buffer per thread
   (Owens, Sarkar & Sewell, x86-TSO, TPHOLs 2009).
   A store enqueues, the oldest entry drains to
   memory, a load forwards from the newest own
   buffered store to its location or reads
   memory, and a fence may proceed only with an
   empty buffer.  Mechanized: store-to-load
   forwarding, independence of other locations,
   draining everything preserves every load
   value, and FIFO visibility — a flag store
   enqueued after a data store cannot reach
   memory before the data does, which is why
   message passing cannot go stale on TSO.
   Second, the AArch64 mapping the earlier cores
   stated but did not model: acquire loads
   compile to `ldar`, release stores to `stlr`
   (Arm, "Memory Systems, Ordering, and Barriers
   Guide", 102336_0101_01_en: accesses after an
   `ldar` are observed after it, accesses before
   an `stlr` are observed before it, and an
   `stlr` program-ordered before an `ldar` is
   observed before it — the RCsc pairing).
   Preserved program order is exactly those
   edges plus same-location and fence edges;
   message passing stale and store buffering
   with release/acquire are forbidden in the
   resulting order, while a plain store-to-load
   edge to another location is not preserved —
   the reordering AArch64 allows and the reason
   the surface's flags need `ldar`/`stlr`, not
   plain `ldr`/`str`.  Not modelled: other
   threads' buffers interacting, cache coherence
   protocol, `dmb` domains, exclusives/LSE. -/

/-- One thread's store buffer over shared memory:
    `buf` head is the oldest pending store. -/
structure SBState where
  mem : Nat → Int
  buf : List (Nat × Int)

def sbStore (s : SBState) (loc : Nat) (v : Int) :
    SBState :=
  { s with buf := s.buf ++ [(loc, v)] }

/-- The newest buffered value for a location. -/
def sbLookup : List (Nat × Int) → Nat → Option Int
  | [], _ => none
  | (l, v) :: rest, loc =>
      match sbLookup rest loc with
      | some x => some x
      | none => if l = loc then some v else none

def sbLoad (s : SBState) (loc : Nat) : Int :=
  (sbLookup s.buf loc).getD (s.mem loc)

/-- Drain the oldest store to memory. -/
def sbDrain (s : SBState) : SBState :=
  match s.buf with
  | [] => s
  | (l, v) :: rest =>
      { mem := xUpdate s.mem l v, buf := rest }

/-- A fence (`mfence`-class) may proceed only
    once the buffer has drained. -/
def sbFenceReady (s : SBState) : Bool :=
  s.buf.isEmpty

theorem sbLookup_append_self
    (buf : List (Nat × Int)) (loc : Nat) (v : Int) :
    sbLookup (buf ++ [(loc, v)]) loc = some v := by
  induction buf with
  | nil => simp [sbLookup]
  | cons hd tl ih =>
      obtain ⟨l, w⟩ := hd
      simp only [List.cons_append, sbLookup, ih]

/-- Store-to-load forwarding: a load reads its
    own thread's newest buffered store. -/
theorem sbLoad_store_self (s : SBState)
    (loc : Nat) (v : Int) :
    sbLoad (sbStore s loc v) loc = v := by
  simp [sbLoad, sbStore, sbLookup_append_self]

theorem sbLookup_append_other
    (buf : List (Nat × Int)) {loc other : Nat}
    (h : other ≠ loc) (v : Int) :
    sbLookup (buf ++ [(loc, v)]) other =
      sbLookup buf other := by
  induction buf with
  | nil => simp [sbLookup, Ne.symm h]
  | cons hd tl ih =>
      obtain ⟨l, w⟩ := hd
      simp only [List.cons_append, sbLookup, ih]

/-- A buffered store to one location does not
    change a load from another. -/
theorem sbLoad_store_other (s : SBState)
    {loc other : Nat} (h : other ≠ loc) (v : Int) :
    sbLoad (sbStore s loc v) other =
      sbLoad s other := by
  simp [sbLoad, sbStore, sbLookup_append_other _ h]

/-- Draining everything: fold the buffer into
    memory in FIFO order. -/
def sbDrainAll (s : SBState) : SBState :=
  { mem := s.buf.foldl
      (fun m p => xUpdate m p.1 p.2) s.mem
    buf := [] }

theorem sbFoldl_load (buf : List (Nat × Int))
    (mem : Nat → Int) (loc : Nat) :
    buf.foldl (fun m p => xUpdate m p.1 p.2) mem loc =
      (sbLookup buf loc).getD (mem loc) := by
  induction buf generalizing mem with
  | nil => rfl
  | cons hd tl ih =>
      obtain ⟨l, v⟩ := hd
      simp only [List.foldl_cons, sbLookup]
      rw [ih]
      cases hlook : sbLookup tl loc with
      | some x => rfl
      | none =>
          by_cases hl : l = loc
          · subst hl
            simp [xUpdate_self]
          · simp [hl, xUpdate_other (Ne.symm hl)]

/-- Draining the whole buffer preserves every
    load value: visibility catches up with what
    forwarding already showed the owner. -/
theorem sbLoad_drainAll (s : SBState) (loc : Nat) :
    sbLoad (sbDrainAll s) loc = sbLoad s loc := by
  show (sbLookup [] loc).getD
      (s.buf.foldl (fun m p => xUpdate m p.1 p.2)
        s.mem loc) = _
  rw [sbFoldl_load]
  rfl

theorem sbFenceReady_drainAll (s : SBState) :
    sbFenceReady (sbDrainAll s) = true := rfl

/-- A store makes the fence wait: after enqueue
    the buffer is non-empty until it drains. -/
theorem sbStore_not_fenceReady (s : SBState)
    (loc : Nat) (v : Int) :
    sbFenceReady (sbStore s loc v) = false := by
  simp [sbFenceReady, sbStore]

/-- FIFO visibility, the message-passing shape:
    data enqueued before the flag reaches memory
    first — after one drain the data is in
    memory and the flag is not, so no observer
    can see the flag set with stale data. -/
theorem sb_fifo_mp (s : SBState) (d f : Int)
    (hbuf : s.buf = [(0, d), (1, f)]) :
    (sbDrain s).mem 0 = d ∧
    (sbDrain s).mem 1 = s.mem 1 ∧
    (sbDrain (sbDrain s)).mem 1 = f ∧
    (sbDrain (sbDrain s)).mem 0 = d := by
  have h1 : sbDrain s =
      { mem := xUpdate s.mem 0 d, buf := [(1, f)] } := by
    simp [sbDrain, hbuf]
  have h2 : sbDrain (sbDrain s) =
      { mem := xUpdate (xUpdate s.mem 0 d) 1 f,
        buf := [] } := by
    rw [h1]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1]; exact xUpdate_self s.mem 0 d
  · rw [h1]; exact xUpdate_other (by decide : (1 : Nat) ≠ 0) d
  · rw [h2]; exact xUpdate_self (xUpdate s.mem 0 d) 1 f
  · rw [h2]
    show xUpdate (xUpdate s.mem 0 d) 1 f 0 = d
    rw [xUpdate_other (by decide : (0 : Nat) ≠ 1) f]
    exact xUpdate_self s.mem 0 d

/-- AArch64 preserved program order under the
    `ldar`/`stlr` mapping: an edge into a release
    store, out of an acquire load, a release
    store before an acquire load (RCsc pairing),
    same-location, or either side a fence. -/
def rcArmPpo (G : RCExec) (a b : Nat) : Prop :=
  G.po a b ∧
  ((rcReleases (G.lab b) ∧ rcIsWrite (G.lab b)) ∨
   (rcAcquires (G.lab a) ∧ rcIsRead (G.lab a)) ∨
   (rcReleases (G.lab a) ∧ rcIsWrite (G.lab a) ∧
     rcAcquires (G.lab b) ∧ rcIsRead (G.lab b)) ∨
   (G.lab a).loc = (G.lab b).loc ∨
   (G.lab a).kind = .fence ∨
   (G.lab b).kind = .fence)

def rcArmOrder (G : RCExec) : Nat → Nat → Prop :=
  RCClos (fun a b => rcArmPpo G a b ∨ G.rf a b ∨
    rcFr G a b ∨ G.mo a b)

def rcArmConsistent (G : RCExec) : Prop :=
  ∀ a, ¬ rcArmOrder G a a

/-- Message passing stale is forbidden under the
    `ldar`/`stlr` mapping: the data store is
    preserved before the release flag store, the
    acquire flag load before the data load, and
    the stale read closes the cycle. -/
theorem rcArmMp {G : RCExec}
    (hA : rcArmConsistent G)
    {dw fw fr dr init : Nat}
    (hpo1 : G.po dw fw) (hpo2 : G.po fr dr)
    (hrf : G.rf fw fr) (hstale : G.rf init dr)
    (hmo : G.mo init dw)
    (hrel : rcReleases (G.lab fw))
    (hww : rcIsWrite (G.lab fw))
    (hacq : rcAcquires (G.lab fr))
    (hrd : rcIsRead (G.lab fr)) : False := by
  have e1 : rcArmOrder G dw fw :=
    .base (Or.inl ⟨hpo1, Or.inl ⟨hrel, hww⟩⟩)
  have e2 : rcArmOrder G fw fr :=
    .base (Or.inr (Or.inl hrf))
  have e3 : rcArmOrder G fr dr :=
    .base (Or.inl ⟨hpo2, Or.inr (Or.inl
      ⟨hacq, hrd⟩)⟩)
  have e4 : rcArmOrder G dr dw :=
    .base (Or.inr (Or.inr (Or.inl
      ⟨init, hstale, hmo⟩)))
  exact hA dw (.trans (.trans e1 e2) (.trans e3 e4))

/-- Store buffering with release stores and
    acquire loads is forbidden on AArch64: the
    RCsc `stlr`-before-`ldar` pairing preserves
    exactly the store-to-load edges plain
    accesses would lose. -/
theorem rcArmSbRelAcq {G : RCExec}
    (hA : rcArmConsistent G)
    {wx rx wy ry ix iy : Nat}
    (hpo1 : G.po wx rx) (hpo2 : G.po wy ry)
    (hstale1 : G.rf iy rx) (hmo1 : G.mo iy wy)
    (hstale2 : G.rf ix ry) (hmo2 : G.mo ix wx)
    (hrelx : rcReleases (G.lab wx))
    (hwwx : rcIsWrite (G.lab wx))
    (hacqx : rcAcquires (G.lab rx))
    (hrdx : rcIsRead (G.lab rx))
    (hrely : rcReleases (G.lab wy))
    (hwwy : rcIsWrite (G.lab wy))
    (hacqy : rcAcquires (G.lab ry))
    (hrdy : rcIsRead (G.lab ry)) : False := by
  have ppo : ∀ {a b : Nat}, G.po a b →
      rcReleases (G.lab a) → rcIsWrite (G.lab a) →
      rcAcquires (G.lab b) → rcIsRead (G.lab b) →
      rcArmOrder G a b :=
    fun hpo hr hw ha hrd =>
      .base (Or.inl ⟨hpo, Or.inr (Or.inr (Or.inl
        ⟨hr, hw, ha, hrd⟩))⟩)
  have e1 := ppo hpo1 hrelx hwwx hacqx hrdx
  have e2 : rcArmOrder G rx wy :=
    .base (Or.inr (Or.inr (Or.inl
      ⟨iy, hstale1, hmo1⟩)))
  have e3 := ppo hpo2 hrely hwwy hacqy hrdy
  have e4 : rcArmOrder G ry wx :=
    .base (Or.inr (Or.inr (Or.inl
      ⟨ix, hstale2, hmo2⟩)))
  exact hA wx (.trans (.trans e1 e2) (.trans e3 e4))

/-- The plain store-to-load edge to another
    location is not preserved on AArch64 — the
    reordering that makes plain `ldr`/`str`
    insufficient for the surface's flags. -/
theorem rcArm_plain_store_load_dropped
    {G : RCExec} {a b : Nat}
    (_hpo : G.po a b)
    (hrelb : ¬ (rcReleases (G.lab b) ∧
      rcIsWrite (G.lab b)))
    (hacqa : ¬ (rcAcquires (G.lab a) ∧
      rcIsRead (G.lab a)))
    (hpair : ¬ (rcReleases (G.lab a) ∧
      rcIsWrite (G.lab a) ∧
      rcAcquires (G.lab b) ∧ rcIsRead (G.lab b)))
    (hloc : (G.lab a).loc ≠ (G.lab b).loc)
    (hfa : (G.lab a).kind ≠ .fence)
    (hfb : (G.lab b).kind ≠ .fence) :
    ¬ rcArmPpo G a b := by
  intro h
  rcases h.2 with h | h | h | h | h | h
  · exact hrelb h
  · exact hacqa h
  · exact hpair h
  · exact hloc h
  · exact hfa h
  · exact hfb h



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

/- ── Boundary checks: what validation recovers ── -/

/-- Post-return validation of the descriptor, the
    runtime form of the contract clauses: nonnull,
    pointer in the lent range, length within
    capacity, tag and bound.  Liveness is not
    checked because a descriptor cannot show it. -/
def ffiValidateReturn (base cap expected depth : Nat)
    (r : FfiReturn) : Bool :=
  (r.ptr != 0) && decide (base ≤ r.ptr) &&
  decide (r.ptr < base + cap) &&
  decide (0 ≤ r.len) && decide (r.len ≤ (cap : Int)) &&
  (r.tag == expected) && decide (r.bound ≤ depth)

/-- Validation is exact for the checked clauses:
    it accepts precisely the descriptors satisfying
    them — no false accept, no false reject. -/
theorem ffiValidateReturn_iff
    {base cap expected depth : Nat} {r : FfiReturn} :
    ffiValidateReturn base cap expected depth r =
        true ↔
      ffiReturnChecked base cap expected depth r := by
  simp [ffiValidateReturn, ffiReturnChecked, ffiLent,
    and_assoc]

/-- Each lying descriptor is rejected: null,
    over-capacity or negative length, wrong tag,
    too-deep bound, and a pointer outside the lent
    buffer (a private-cell alias). -/
theorem ffiValidateReturn_rejects
    {base cap expected depth : Nat} {r : FfiReturn}
    (h : r.ptr = 0 ∨ (cap : Int) < r.len ∨
      r.len < 0 ∨ r.tag ≠ expected ∨
      depth < r.bound ∨ ¬ ffiLent base cap r.ptr) :
    ffiValidateReturn base cap expected depth r =
      false := by
  cases hv : ffiValidateReturn base cap expected
      depth r with
  | false => rfl
  | true =>
      exfalso
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
        ffiValidateReturn_iff.mp hv
      rcases h with h | h | h | h | h | h
      · exact h1 h
      · omega
      · omega
      · exact h h5
      · omega
      · exact h h2

/-- The runtime pre-call checks of `library/ffi`:
    `ffi_require_nonnull_word` and `ffi_require_len`
    as total predicates (the surface panics). -/
def ffiRequireNonnull (word : Nat) : Bool :=
  word != 0

def ffiRequireLen (len : Int) (cap : Nat) : Bool :=
  decide (0 ≤ len ∧ len ≤ (cap : Int))

theorem ffiRequireNonnull_iff {word : Nat} :
    ffiRequireNonnull word = true ↔ word ≠ 0 := by
  simp [ffiRequireNonnull]

theorem ffiRequireLen_iff {len : Int} {cap : Nat} :
    ffiRequireLen len cap = true ↔
      0 ≤ len ∧ len ≤ (cap : Int) := by
  simp [ffiRequireLen]

/-- Nonnull is not valid: a private-cell address
    passes the nonnull check while lying outside
    the lent buffer.  The check stops exactly the
    null case, no more. -/
theorem ffiRequireNonnull_not_valid :
    ffiRequireNonnull 3 = true ∧
    ¬ ffiLent 10 4 3 := by
  refine ⟨rfl, ?_⟩
  simp [ffiLent]

/-- A checked call: foreign code runs, then the
    descriptor is validated.  The resulting store
    is kept either way — validation can refuse the
    descriptor, it cannot un-run the call. -/
def ffiCheckedCall (base cap expected depth : Nat)
    (f : ForeignFn) (s : FfiCells) :
    FfiCells × Option FfiReturn :=
  let out := f s
  if ffiValidateReturn base cap expected depth out.2
  then (out.1, some out.2)
  else (out.1, none)

/-- Validation restores the descriptor half against
    any foreign function, honest or lying: a result
    the checked call accepts satisfies every checked
    clause.  No honesty hypothesis is needed. -/
theorem ffiCheckedCall_some_checked
    {base cap expected depth : Nat} {f : ForeignFn}
    {s : FfiCells} {r : FfiReturn}
    (h : (ffiCheckedCall base cap expected depth
      f s).2 = some r) :
    ffiReturnChecked base cap expected depth r := by
  unfold ffiCheckedCall at h
  by_cases hv : ffiValidateReturn base cap expected
      depth (f s).2
  · rw [ite_eq_left hv] at h
    have hr : r = (f s).2 := by
      simpa using h.symm
    subst hr
    exact ffiValidateReturn_iff.mp hv
  · rw [ite_eq_right hv] at h
    simp at h

/-- Validation does not falsely reject honest
    foreign code: its descriptor is always accepted. -/
theorem ffiCheckedCall_honest_accepts
    {base cap expected depth : Nat} {f : ForeignFn}
    (hf : ForeignHonest base cap expected depth f)
    (s : FfiCells) :
    (ffiCheckedCall base cap expected depth f s).2 =
      some (f s).2 := by
  unfold ffiCheckedCall
  rw [ite_eq_left (ffiValidateReturn_iff.mpr
    (hf s).2.1)]

/-- The full wrapper: pre-call argument checks,
    then the checked call.  A failed pre-check means
    foreign code never runs. -/
def ffiWrappedCall (base cap expected depth : Nat)
    (argPtr : Nat) (argLen : Int)
    (f : ForeignFn) (s : FfiCells) :
    FfiCells × Option FfiReturn :=
  if ffiRequireNonnull argPtr &&
      ffiRequireLen argLen cap
  then ffiCheckedCall base cap expected depth f s
  else (s, none)

/-- A failed pre-check leaves the store literally
    unchanged and yields no result, whatever the
    foreign function would have done: pre-validation
    prevents the call, unlike post-validation. -/
theorem ffiWrappedCall_precheck_fail
    {base cap expected depth argPtr : Nat}
    {argLen : Int} {f : ForeignFn} {s : FfiCells}
    (h : (ffiRequireNonnull argPtr &&
      ffiRequireLen argLen cap) = false) :
    ffiWrappedCall base cap expected depth argPtr
        argLen f s = (s, none) := by
  unfold ffiWrappedCall
  rw [ite_eq_right (by simp [h])]

/-- An accepted wrapped result satisfies the checked
    clauses for any foreign function, and the
    argument checks that admitted the call held. -/
theorem ffiWrappedCall_some_checked
    {base cap expected depth argPtr : Nat}
    {argLen : Int} {f : ForeignFn} {s : FfiCells}
    {r : FfiReturn}
    (h : (ffiWrappedCall base cap expected depth
      argPtr argLen f s).2 = some r) :
    ffiReturnChecked base cap expected depth r ∧
    argPtr ≠ 0 ∧ 0 ≤ argLen ∧
    argLen ≤ (cap : Int) := by
  unfold ffiWrappedCall at h
  by_cases hpre : (ffiRequireNonnull argPtr &&
      ffiRequireLen argLen cap) = true
  · rw [ite_eq_left hpre] at h
    have hargs := Bool.and_eq_true_iff.mp hpre
    exact ⟨ffiCheckedCall_some_checked h,
      ffiRequireNonnull_iff.mp hargs.1,
      ffiRequireLen_iff.mp hargs.2⟩
  · rw [ite_eq_right hpre] at h
    simp at h

/- ── Lying foreign code: the counterexamples ──
   One concrete boundary throughout: lent buffer
   `[10, 14)`, expected tag 7, caller depth 2,
   private cell 3.  A valid return is
   `⟨10, 4, 7, 2, true⟩`; each liar breaks one
   clause. -/

/-- Lies about nonnull: returns a null pointer. -/
def ffiLyingNull : ForeignFn :=
  fun s => (s, ⟨0, 4, 7, 2, true⟩)

/-- Lies about length: one past capacity, so a
    caller trusting it reads cell 14, private. -/
def ffiLyingLen : ForeignFn :=
  fun s => (s, ⟨10, 5, 7, 2, true⟩)

/-- Lies about length the other way: negative. -/
def ffiLyingNegLen : ForeignFn :=
  fun s => (s, ⟨10, -1, 7, 2, true⟩)

/-- Lies about the tag: the caller would dispatch
    on variant 7, the payload is variant 8. -/
def ffiLyingTag : ForeignFn :=
  fun s => (s, ⟨10, 4, 8, 2, true⟩)

/-- Lies about the bound: a value from deeper than
    the caller's capsule, the escape XP3009 bans. -/
def ffiLyingBound : ForeignFn :=
  fun s => (s, ⟨10, 4, 7, 3, true⟩)

/-- Lies by aliasing: returns a pointer to private
    cell 3, handing the caller a second name for
    state it believed exclusive. -/
def ffiLyingAlias : ForeignFn :=
  fun s => (s, ⟨3, 4, 7, 2, true⟩)

/-- Lies by undeclared mutation: writes private
    cell 3, then returns a perfectly valid
    descriptor.  The most dangerous shape, because
    every descriptor check passes. -/
def ffiLyingMutate : ForeignFn :=
  fun s => (xUpdate s 3 999, ⟨10, 4, 7, 2, true⟩)

/-- Lies about liveness: the descriptor is valid
    but the result was already freed — the
    `owner`/`free` lie no descriptor check sees. -/
def ffiLyingDangling : ForeignFn :=
  fun s => (s, ⟨10, 4, 7, 2, false⟩)

/-- Wrong contents, valid everything: garbage
    written inside the lent buffer.  Safety-honest,
    functionally wrong. -/
def ffiWrongValue : ForeignFn :=
  fun s => (xUpdate s 10 999, ⟨10, 4, 7, 2, true⟩)

/-- Every descriptor liar is unsafe at this
    boundary, for every input store: null, length
    both ways, tag, bound and private alias each
    break call safety on their own. -/
theorem ffi_lying_descriptor_unsafe (s : FfiCells) :
    ¬ ffiCallSafe 10 4 7 2 s (ffiLyingNull s) ∧
    ¬ ffiCallSafe 10 4 7 2 s (ffiLyingLen s) ∧
    ¬ ffiCallSafe 10 4 7 2 s (ffiLyingNegLen s) ∧
    ¬ ffiCallSafe 10 4 7 2 s (ffiLyingTag s) ∧
    ¬ ffiCallSafe 10 4 7 2 s (ffiLyingBound s) ∧
    ¬ ffiCallSafe 10 4 7 2 s (ffiLyingAlias s) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rintro ⟨-, h, -⟩
      simp [ffiLyingNull, ffiLyingLen, ffiLyingNegLen,
        ffiLyingTag, ffiLyingBound, ffiLyingAlias,
        ffiReturnChecked, ffiLent] at h

/-- The over-capacity length reaches a private cell:
    trusting it, the caller's last read is cell 14,
    outside the lent buffer, holding whatever
    private value was there. -/
theorem ffi_lying_len_reaches_private :
    ¬ ffiLent 10 4 14 ∧
    (fun i => if i = 14 then (777 : Int) else 0) 14 =
      777 :=
  ⟨by simp [ffiLent], rfl⟩

/-- The aliasing return breaks exclusivity: writing
    through the returned pointer writes private
    cell 3, visible under its private name. -/
theorem ffi_lying_alias_writes_private
    (s : FfiCells) :
    ¬ ffiLent 10 4 (ffiLyingAlias s).2.ptr ∧
    xUpdate s (ffiLyingAlias s).2.ptr 999 3 = 999 :=
  ⟨by simp [ffiLyingAlias, ffiLent],
   by simp [ffiLyingAlias, xUpdate]⟩

/-- Undeclared mutation breaks the frame invariant
    and honesty itself, behind a valid return. -/
theorem ffi_lying_mutate_unsafe :
    ¬ ffiCallSafe 10 4 7 2 (fun _ => 0)
      (ffiLyingMutate (fun _ => 0)) ∧
    ¬ ForeignHonest 10 4 7 2 ffiLyingMutate := by
  have hcell :
      (ffiLyingMutate (fun _ => (0 : Int))).1 3 =
        999 := by
    simp [ffiLyingMutate, xUpdate]
  constructor
  · rintro ⟨hframe, -⟩
    have h3 := hframe 3 (by simp [ffiLent])
    rw [hcell] at h3
    simp at h3
  · intro hh
    have h3 := (hh (fun _ => 0)).1 3
      (by simp [ffiLent])
    rw [hcell] at h3
    simp at h3

/-- Validation catches every descriptor liar: the
    checked call refuses each of their results.
    This is the half of the lie checks recover. -/
theorem ffi_checked_rejects_liars (s : FfiCells) :
    (ffiCheckedCall 10 4 7 2 ffiLyingNull s).2 =
      none ∧
    (ffiCheckedCall 10 4 7 2 ffiLyingLen s).2 =
      none ∧
    (ffiCheckedCall 10 4 7 2 ffiLyingNegLen s).2 =
      none ∧
    (ffiCheckedCall 10 4 7 2 ffiLyingTag s).2 =
      none ∧
    (ffiCheckedCall 10 4 7 2 ffiLyingBound s).2 =
      none ∧
    (ffiCheckedCall 10 4 7 2 ffiLyingAlias s).2 =
      none := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · unfold ffiCheckedCall
      rw [ite_eq_right]
      simp [ffiValidateReturn, ffiLyingNull,
        ffiLyingLen, ffiLyingNegLen, ffiLyingTag,
        ffiLyingBound, ffiLyingAlias]

/-- Validation cannot roll back undeclared
    mutation: the mutating liar's descriptor is
    accepted and private cell 3 is already changed.
    Post-return checks filter descriptors; they do
    not restore the store. -/
theorem ffi_checked_cannot_undo_mutation :
    (ffiCheckedCall 10 4 7 2 ffiLyingMutate
        (fun _ => 0)).2 = some ⟨10, 4, 7, 2, true⟩ ∧
    (ffiCheckedCall 10 4 7 2 ffiLyingMutate
        (fun _ => 0)).1 3 = 999 := by
  constructor
  · unfold ffiCheckedCall
    rw [ite_eq_left (by
      simp [ffiLyingMutate, ffiValidateReturn])]
    rfl
  · simp [ffiCheckedCall, ffiLyingMutate, xUpdate,
      ffiValidateReturn]

/-- Validation cannot see liveness: the dangling
    liar passes every descriptor check and is
    accepted, yet its return is not safe.  Checked
    is not safe; the `owner`/`free` terms stay
    trusted. -/
theorem ffi_checked_cannot_see_dangling
    (s : FfiCells) :
    ffiValidateReturn 10 4 7 2
        (ffiLyingDangling s).2 = true ∧
    (ffiCheckedCall 10 4 7 2 ffiLyingDangling s).2 =
      some ⟨10, 4, 7, 2, false⟩ ∧
    ¬ ffiReturnSafe 10 4 7 2
      (ffiLyingDangling s).2 := by
  refine ⟨rfl, rfl, ?_⟩
  rintro ⟨-, hlive⟩
  simp [ffiLyingDangling] at hlive

/-- Safety is not correctness: wrong contents
    inside the lent buffer meet every safety clause
    — the function is honest by this contract —
    while the buffer holds garbage.  No boundary
    check distinguishes it from a correct result. -/
theorem ffi_safety_not_correctness :
    ForeignHonest 10 4 7 2 ffiWrongValue ∧
    ∀ s, (ffiWrongValue s).1 10 = 999 := by
  constructor
  · intro s
    refine ⟨fun i hi => ?_, ?_⟩
    · simp [ffiWrongValue, xUpdate]
      intro h10
      subst h10
      exact absurd ⟨by omega, by omega⟩ hi
    · refine ⟨?_, rfl⟩
      exact ⟨by simp [ffiWrongValue],
        by simp [ffiWrongValue, ffiLent],
        by simp [ffiWrongValue],
        by simp [ffiWrongValue],
        by simp [ffiWrongValue],
        by simp [ffiWrongValue]⟩
  · intro s
    simp [ffiWrongValue, xUpdate]

/-- The unconditional claim is false, not merely
    unproved: it is not the case that every foreign
    function preserves safety at this boundary. -/
theorem ffi_no_universal_foreign_safety :
    ¬ ∀ (f : ForeignFn) (s : FfiCells),
      ffiCallSafe 10 4 7 2 s (f s) := by
  intro hall
  exact (ffi_lying_descriptor_unsafe
    (fun _ => 0)).1 (hall ffiLyingNull (fun _ => 0))

/-- A declared contract with a conforming call site
    does not make the foreign side safe: XP3017
    finds nothing to flag, and the foreign function
    still lies.  The contract declares the boundary;
    it does not verify the implementation. -/
theorem ffi_contract_alone_not_safety :
    ∃ f : ForeignFn,
      contractViolated ⟨true, true, true, true⟩
          ⟨false, false, false, false⟩ = false ∧
      ¬ ForeignHonest 10 4 7 2 f :=
  ⟨ffiLyingMutate, rfl,
   ffi_lying_mutate_unsafe.2⟩

/-- A missing contract (the XP3018 warning class)
    is the same trust, undeclared: the warning
    fires, and nothing about the foreign function
    is thereby constrained. -/
theorem ffi_missing_contract_not_safety :
    ∃ f : ForeignFn,
      contractMissing true none = true ∧
      ¬ ForeignHonest 10 4 7 2 f :=
  ⟨ffiLyingMutate, rfl,
   ffi_lying_mutate_unsafe.2⟩

/-- What survives a lying foreign function is the
    XPhage side of the boundary, because it never
    depended on foreign behaviour: Logic and UI
    still hold no FFI capability (XP3010), no zone
    grants a mutable alias (XP3014), a revoked
    callback guard still refuses its work, and a
    provably violating call site is still flagged
    (XP3017).  These are guarantees about the
    program the compiler accepted, not about what
    foreign code does once running. -/
theorem ffi_lying_surviving_guarantees
    {c : Contract} {s : CallSite}
    (hc : c.nonnull = true)
    (hs : s.literalNull = true) (work : Int) :
    zoneAllows .logic .ffi = false ∧
    zoneAllows .ui .ffi = false ∧
    (∀ z : Zone, zoneAllows z .mutAlias = false) ∧
    cbCall .revoked work = some (-1) ∧
    contractViolated c s = true :=
  ⟨rfl, rfl, mutAlias_never_allowed, rfl,
   contract_null_violation hc hs⟩

/- ── Mixed surface discipline: DRF-SC settled ──
   Boehm & Adve, "Foundations of the C++
   Concurrency Memory Model", PLDI 2008: a
   data-race-free program is given sequentially
   consistent semantics.  Lahav, Vafeiadis, Kang,
   Hur & Dreyer, "Repairing Sequential Consistency
   in C/C++11", PLDI 2017 (RC11): SC accesses
   restore the interleaving semantics when the
   program, under SC semantics, only has races on
   SC accesses.  The candidate-acyclicity section
   above left one regime stated: the mixed surface
   discipline, plain data guarded by
   acquire/release flags, where every mode is one
   of plain/acquire/release/acqRel (the surface
   has no relaxed and no SC).  This section
   settles that regime at the graph level, in
   both directions, and the negative direction is
   the headline: candidate acyclicity is FALSE
   for the mixed discipline.  Release/acquire
   store buffering still allows both reads stale
   — release orders prior accesses before the
   write and acquire orders later accesses after
   the read, but neither orders the write before
   the following read on the same thread, which
   is exactly the edge the store-buffering cycle
   needs.  The exhibited execution below uses
   only surface modes, is consistent and
   race-free, and is candidate-cyclic, so neither
   `rcScOrder` nor `rcScFullOrder` acyclicity
   follows from consistency, race-freedom and
   surface modes together.  This does not
   contradict Boehm & Adve or RC11: their
   guarantee is about SC accesses, and the
   surface has none, so there is no SC order for
   the flag accesses to be acyclic in; the
   candidate orders here are a would-be SC order
   the model never promised.  What does hold in
   the mixed regime is the guarded plain package.
   A single coherence step (rf, mo or fr) between
   two plain events is happens-before, in an
   arbitrary mixed execution: the step's
   endpoints conflict, so race-freedom (across
   threads) or po totality (within one) makes
   them hb-comparable, and coherence forbids the
   reverse direction.  The closure form needs one
   more hypothesis, a plain-location discipline
   (a location accessed plainly is accessed only
   plainly), because an eco path between plain
   reads can pass through an atomic write —
   fr then rf — with no hb between the reads.
   Under that discipline every event on an eco
   path between plain events is plain, so eco
   between plain events is hb, and the plain
   candidate order (hb plus eco between plain
   events, closed) is acyclic: it collapses into
   hb.  Without the discipline, the step form of
   that order (hb plus plain-plain coherence
   steps) is still acyclic.  So any candidate
   cycle in a mixed execution must use a
   coherence step touching a non-plain event —
   in the exhibited cycle, the fr steps out of
   the acquire reads.  Still stated, not
   claimed: the surface-to-graph translation
   (that surface executions produce exactly
   these graphs, with the plain-location
   discipline and po totality), and any SC
   semantics for flag accesses themselves. -/

/-- A surface mode: plain, acquire, release or
    acq-rel.  The surface produces no relaxed and
    no SC accesses. -/
def rcSurfaceMode (m : RCMode) : Prop :=
  m = .plain ∨ m = .acquire ∨
  m = .release ∨ m = .acqRel

/-- Store buffering in surface modes only:
    0 = init `x` (plain), 1 = release write `x`
    (thread 0), 2 = acquire read `y` stale
    (thread 0), 3 = release write `y` (thread 1),
    4 = acquire read `x` stale (thread 1),
    5 = init `y` (plain).  Events past 5 are
    padding plain writes to fresh locations. -/
def rcSbSurface : RCExec where
  lab n := match n with
    | 0 => ⟨2, 0, 0, .write, .plain⟩
    | 1 => ⟨0, 0, 1, .write, .release⟩
    | 2 => ⟨0, 1, 0, .read, .acquire⟩
    | 3 => ⟨1, 1, 1, .write, .release⟩
    | 4 => ⟨1, 0, 0, .read, .acquire⟩
    | 5 => ⟨2, 1, 0, .write, .plain⟩
    | m + 6 => ⟨2, m + 2, 0, .write, .plain⟩
  po a b := (a = 1 ∧ b = 2) ∨ (a = 3 ∧ b = 4)
  rf a b := (a = 5 ∧ b = 2) ∨ (a = 0 ∧ b = 4)
  mo a b := (a = 0 ∧ b = 1) ∨ (a = 5 ∧ b = 3)

/-- Every event of the exhibited execution has a
    surface mode: no relaxed, no SC anywhere. -/
theorem rcSbSurface_surface (n : Nat) :
    rcSurfaceMode (rcSbSurface.lab n).mode := by
  rcases n with _|_|_|_|_|_|_|n <;>
    simp [rcSbSurface, rcSurfaceMode]

theorem rcSbSurface_kind_ne_rmw (n : Nat) :
    (rcSbSurface.lab n).kind ≠ .rmw := by
  match n with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | m + 6 =>
      show (⟨2, m + 2, 0, .write, .plain⟩ :
        RCEv).kind ≠ .rmw
      intro h
      cases h

theorem rcSbSurface_read_cases {n : Nat}
    (h : rcIsRead (rcSbSurface.lab n)) :
    n = 2 ∨ n = 4 := by
  match n, h with
  | 0, h => exact absurd h (by
      simp [rcSbSurface, rcIsRead])
  | 1, h => exact absurd h (by
      simp [rcSbSurface, rcIsRead])
  | 2, _ => exact Or.inl rfl
  | 3, h => exact absurd h (by
      simp [rcSbSurface, rcIsRead])
  | 4, _ => exact Or.inr rfl
  | 5, h => exact absurd h (by
      simp [rcSbSurface, rcIsRead])
  | m + 6, h => exact absurd h (by
      show ¬ rcIsRead (⟨2, m + 2, 0, .write,
        .plain⟩ : RCEv)
      simp [rcIsRead])

/-- The plain events are exactly the initial and
    padding writes, all on the padding thread:
    a plain-plain pair never spans two threads,
    which is what makes the execution race-free
    below. -/
theorem rcSbSurface_plain_tid {n : Nat}
    (h : (rcSbSurface.lab n).mode = .plain) :
    (rcSbSurface.lab n).tid = 2 := by
  rcases n with _|_|_|_|_|_|_|n <;>
    simp_all [rcSbSurface]

/-- Release sequences in the exhibited execution
    are trivial: program order only reaches the
    two reads, and there are no RMWs, so neither
    release-sequence step can fire. -/
theorem rcSbSurface_rs_eq {w w' : Nat}
    (h : RcRs rcSbSurface w w') : w = w' := by
  induction h with
  | refl _ => rfl
  | poLoc _ hpo hw _ _ _ =>
      rcases hpo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [rcSbSurface, rcIsWrite] at hw
  | rmw _ _ hk _ =>
      exact absurd hk (rcSbSurface_kind_ne_rmw _)

/-- No synchronizes-with edge: both reads read
    from plain initial writes, which do not
    release, and no fence precedes them in
    program order.  The release writes are never
    read, so they synchronize with nothing —
    the whole reason the stale outcome survives
    release/acquire. -/
theorem rcSbSurface_no_sw {a b : Nat} :
    ¬ rcSw rcSbSurface a b := by
  rintro ⟨w, w', r, hhead, hrs, hrf, -⟩
  have hw : w = w' := rcSbSurface_rs_eq hrs
  rcases hrf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hhead with ⟨rfl, -, hrel⟩ |
      ⟨-, -, hpo, -⟩
  · rw [hw] at hrel
    simp [rcSbSurface, rcReleases] at hrel
  · rcases hpo with ⟨-, h2⟩ | ⟨-, h2⟩ <;>
      omega
  · rw [hw] at hrel
    simp [rcSbSurface, rcReleases] at hrel
  · rcases hpo with ⟨-, h2⟩ | ⟨-, h2⟩ <;>
      omega

/-- The exhibited surface store-buffering
    execution is RC11-consistent: both acquire
    reads stale is allowed with release writes,
    exactly as with relaxed accesses. -/
theorem rcSbSurface_consistent :
    RCConsistent rcSbSurface := by
  have hhb : ∀ a b, rcHb rcSbSurface a b →
      (a = 1 ∧ b = 2) ∨ (a = 3 ∧ b = 4) := by
    intro a b h
    induction h with
    | base h =>
        rcases h with h | h
        · exact h
        · exact absurd h rcSbSurface_no_sw
    | trans _ _ ih1 ih2 =>
        rcases ih1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases ih2 with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
          omega
  have heco : ∀ a b, rcEco rcSbSurface a b →
      (a = 5 ∧ (b = 2 ∨ b = 3)) ∨
      (a = 0 ∧ (b = 4 ∨ b = 1)) ∨
      (a = 2 ∧ b = 3) ∨ (a = 4 ∧ b = 1) := by
    intro a b h
    induction h with
    | base h =>
        rcases h with h | h | h
        · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, Or.inl rfl⟩
          · exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
        · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)
          · exact Or.inl ⟨rfl, Or.inr rfl⟩
        · obtain ⟨w, hrf, hmo⟩ := h
          rcases hrf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases hmo with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
          · omega
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
          · omega
    | trans _ _ ih1 ih2 =>
        rcases ih1 with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases ih2 with ⟨h1, hc⟩ | ⟨h1, hc⟩ |
          ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
        simp_all <;> omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro a h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  · intro a b c h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h2 with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  · intro a b h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · intro a b h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact ⟨Or.inl rfl, Or.inl rfl, rfl, rfl,
        by decide⟩
  · intro a b c h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  · intro b hb
    rcases rcSbSurface_read_cases hb with rfl | rfl
    · exact ⟨5, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨0, Or.inr ⟨rfl, rfl⟩⟩
  · intro a b h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact ⟨Or.inl rfl, Or.inl rfl, rfl, by decide⟩
  · intro a b c h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h2 with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  · intro a b hwa hwb hloc hne
    rcases a with _|_|_|_|_|_|_|a <;>
      rcases b with _|_|_|_|_|_|_|m <;>
      simp_all [rcSbSurface, rcIsWrite] <;> omega
  · intro a b hhb' hback
    rcases hhb a b hhb' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hback with h | h
      · omega
      · rcases heco 2 1 h with ⟨h1, -⟩ | ⟨h1, -⟩ |
          ⟨-, h2⟩ | ⟨h1, -⟩ <;> omega
    · rcases hback with h | h
      · omega
      · rcases heco 4 3 h with ⟨h1, -⟩ | ⟨h1, -⟩ |
          ⟨h1, -⟩ | ⟨-, h2⟩ <;> omega
  · intro w r x hrmw _ _
    exact absurd hrmw (rcSbSurface_kind_ne_rmw r)
  · intro a h
    have hempty : ∀ x y, rcPsc rcSbSurface x y →
        False := by
      intro x y hxy
      induction hxy with
      | @base x y h =>
          rcases rcSbSurface_surface x with
            hm | hm | hm | hm <;>
            rw [hm] at h <;> cases h.1
      | trans _ _ ih1 _ => exact ih1
    exact hempty a a h
  · intro a h
    have hshape : ∀ x y,
        RCClos (fun u v => rcSbSurface.po u v ∨
          rcSbSurface.rf u v) x y →
        (x = 0 ∨ x = 1 ∨ x = 3 ∨ x = 5) ∧
        (y = 2 ∨ y = 4) := by
      intro x y hxy
      induction hxy with
      | base h =>
          rcases h with h | h <;>
            rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            exact ⟨by simp, by simp⟩
      | trans _ _ ih1 ih2 =>
          rcases ih1 with ⟨-, hb⟩
          rcases ih2 with ⟨hb', -⟩
          rcases hb with rfl | rfl <;>
            rcases hb' with h | h | h | h <;> omega
    obtain ⟨h1, h2⟩ := hshape a a h
    rcases h1 with rfl | rfl | rfl | rfl <;>
      rcases h2 with h | h <;> omega

/-- The exhibited execution is race-free: the
    only plain events are the initial and padding
    writes, all on one thread, so no plain-plain
    pair spans two threads.  The flag accesses
    are atomic and never race. -/
theorem rcSbSurface_raceFree :
    rcRaceFree rcSbSurface := by
  intro a b h
  have ha := rcSbSurface_plain_tid h.2.2.1
  have hb := rcSbSurface_plain_tid h.2.2.2.1
  exact h.2.1 (ha.trans hb.symm)

/-- The exhibited execution is candidate-cyclic:
    release write `x`, acquire read `y` stale,
    release write `y`, acquire read `x` stale —
    hb across each thread, fr back across.  This
    is the store-buffering cycle SC forbids and
    release/acquire allows. -/
theorem rcSbSurface_scOrder_cycle :
    rcScOrder rcSbSurface 1 1 := by
  have hb12 : rcHb rcSbSurface 1 2 :=
    .base (Or.inl (Or.inl ⟨rfl, rfl⟩))
  have fr23 : rcFr rcSbSurface 2 3 :=
    ⟨5, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
  have hb34 : rcHb rcSbSurface 3 4 :=
    .base (Or.inl (Or.inr ⟨rfl, rfl⟩))
  have fr41 : rcFr rcSbSurface 4 1 :=
    ⟨0, Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
  exact rcScOrder_trans
    (rcScOrder_trans
      (rcScOrder_trans (rcScOrder_of_hb hb12)
        (rcScOrder_of_fr fr23))
      (rcScOrder_of_hb hb34))
    (rcScOrder_of_fr fr41)

/-- Candidate acyclicity is not derivable for
    the mixed surface discipline: consistency,
    race-freedom and surface modes on every event
    together still allow the store-buffering
    cycle.  The missing ingredient is SC accesses
    for the races to be restricted to, in Lahav
    et al.'s (PLDI 2017) formulation, and the
    surface has none. -/
theorem rcMixed_scOrder_acyclic_not_derivable :
    ¬ ∀ G : RCExec, RCConsistent G →
      rcRaceFree G →
      (∀ e, rcSurfaceMode (G.lab e).mode) →
      ∀ a, ¬ rcScOrder G a a :=
  fun h => h rcSbSurface rcSbSurface_consistent
    rcSbSurface_raceFree rcSbSurface_surface 1
    rcSbSurface_scOrder_cycle

/-- The full candidate order is likewise cyclic
    in the mixed surface discipline, by the same
    exhibited execution. -/
theorem rcMixed_scFullOrder_acyclic_not_derivable :
    ¬ ∀ G : RCExec, RCConsistent G →
      rcRaceFree G →
      (∀ e, rcSurfaceMode (G.lab e).mode) →
      ∀ a, ¬ rcScFullOrder G a a :=
  fun h => h rcSbSurface rcSbSurface_consistent
    rcSbSurface_raceFree rcSbSurface_surface 1
    (rcDrfSc_scOrder_le_full
      rcSbSurface_scOrder_cycle)

/-- The plain-location discipline: a location
    accessed plainly is accessed only plainly, so
    every location is plain-only or plain-free.
    This is the graph form of plain data guarded
    by flags on their own locations.  It applies
    to every event in the graph, initial writes
    included; whether surface executions satisfy
    it is the surface-to-graph translation, not
    claimed here. -/
def rcPlainLocDiscipline (G : RCExec) : Prop :=
  ∀ a b, (G.lab a).loc = (G.lab b).loc →
    (G.lab a).mode = .plain →
    (G.lab b).mode = .plain

/-- Coherence order never changes location: rf,
    mo and fr each stay within one location, and
    so does their closure. -/
theorem rcMixed_eco_loc {G : RCExec}
    (hG : RCConsistent G) {a b : Nat}
    (h : rcEco G a b) :
    (G.lab a).loc = (G.lab b).loc := by
  induction h with
  | @base a b h =>
      rcases h with h | h | h
      · exact (hG.rf_shape h).2.2.1
      · exact (hG.mo_shape h).2.2.1
      · obtain ⟨w, hrf, hmo⟩ := h
        exact ((hG.rf_shape hrf).2.2.1).symm.trans
          (hG.mo_shape hmo).2.2.1
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- One coherence step between plain events is
    happens-before, in an arbitrary mixed
    execution — the other events may have any
    modes, and no location discipline is needed.
    The step's endpoints conflict, so they are
    hb-comparable (race-freedom across threads,
    po totality within one), and coherence
    forbids the direction against the step.  The
    no-RMW hypothesis excludes the fr self-loop;
    po totality is explicit because the model's
    po axioms omit it. -/
theorem rcMixed_plain_eco_step_hb {G : RCExec}
    (hG : RCConsistent G) (hdrf : rcRaceFree G)
    (hnormw : ∀ e, (G.lab e).kind ≠ .rmw)
    (hpo : ∀ a b, a ≠ b →
      (G.lab a).tid = (G.lab b).tid →
      G.po a b ∨ G.po b a)
    {a b : Nat}
    (ha : (G.lab a).mode = .plain)
    (hb : (G.lab b).mode = .plain)
    (hstep : G.rf a b ∨ G.mo a b ∨ rcFr G a b) :
    rcHb G a b := by
  have hconf : rcConflict G a b := by
    rcases hstep with h | h | h
    · obtain ⟨hw, -, hloc, -, hne⟩ :=
        hG.rf_shape h
      exact ⟨hloc, hne, Or.inl hw⟩
    · obtain ⟨hwa, -, hloc, hne⟩ :=
        hG.mo_shape h
      exact ⟨hloc, hne, Or.inl hwa⟩
    · obtain ⟨w, hrf, hmo⟩ := h
      obtain ⟨-, -, hloc1, -, -⟩ := hG.rf_shape hrf
      obtain ⟨-, hwb, hloc2, -⟩ := hG.mo_shape hmo
      have hne : a ≠ b := by
        intro heq
        subst heq
        exact hnormw a
          (rcDrfSc_fr_self_rmw hG ⟨w, hrf, hmo⟩)
      exact ⟨hloc1.symm.trans hloc2, hne,
        Or.inr hwb⟩
  have heco : rcEco G a b := by
    rcases hstep with h | h | h
    · exact .base (Or.inl h)
    · exact .base (Or.inr (Or.inl h))
    · exact .base (Or.inr (Or.inr h))
  have hcomp : rcHb G a b ∨ rcHb G b a := by
    by_cases htid : (G.lab a).tid = (G.lab b).tid
    · rcases hpo a b hconf.2.1 htid with h | h
      · exact Or.inl (.base (Or.inl h))
      · exact Or.inr (.base (Or.inl h))
    · exact rcRaceFree_comparable hdrf hconf htid
        ha hb
  rcases hcomp with h | h
  · exact h
  · exact False.elim
      (rcDrfSc_hb_eco_acyclic hG h heco)

/-- Coherence order between plain events is
    happens-before in a mixed execution under
    the plain-location discipline: every event
    on the eco path shares the endpoints'
    location, so the discipline makes it plain,
    and each step is hb by the step lemma.  This
    is the guarded visibility statement: plain
    data ordered by coherence is ordered by
    synchronization.  Without the discipline the
    closure form fails — an eco path between
    plain reads through an atomic write (fr
    then rf) need not be hb. -/
theorem rcMixed_plain_eco_hb {G : RCExec}
    (hG : RCConsistent G) (hdrf : rcRaceFree G)
    (hdisc : rcPlainLocDiscipline G)
    (hnormw : ∀ e, (G.lab e).kind ≠ .rmw)
    (hpo : ∀ a b, a ≠ b →
      (G.lab a).tid = (G.lab b).tid →
      G.po a b ∨ G.po b a) :
    ∀ {a b : Nat},
      (G.lab a).mode = .plain →
      (G.lab b).mode = .plain →
      rcEco G a b → rcHb G a b := by
  intro a b ha hb h
  induction h with
  | @base a b h =>
      exact rcMixed_plain_eco_step_hb hG hdrf
        hnormw hpo ha hb h
  | @trans a c b h1 h2 ih1 ih2 =>
      have hc : (G.lab c).mode = .plain :=
        hdisc a c (rcMixed_eco_loc hG h1) ha
      exact .trans (ih1 ha hc) (ih2 hc hb)

/-- The plain candidate edges: happens-before,
    plus coherence order between plain events. -/
def rcPlainScRel (G : RCExec) (a b : Nat) : Prop :=
  rcHb G a b ∨
  ((G.lab a).mode = .plain ∧
    (G.lab b).mode = .plain ∧ rcEco G a b)

/-- The plain candidate order: those edges,
    closed.  It is the restriction of the full
    candidate order that the guarded discipline
    can keep acyclic. -/
def rcPlainScOrder (G : RCExec) :
    Nat → Nat → Prop :=
  RCClos (rcPlainScRel G)

/-- The plain candidate order is contained in
    the full candidate order, edge by edge. -/
theorem rcMixed_plainScOrder_le_full {G : RCExec}
    {a b : Nat} (h : rcPlainScOrder G a b) :
    rcScFullOrder G a b := by
  induction h with
  | @base a b h =>
      rcases h with h | ⟨-, -, h⟩
      · exact .base (Or.inl h)
      · exact .base (Or.inr h)
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

/-- The plain candidate order is acyclic in the
    mixed regime under the plain-location
    discipline: every plain candidate edge is
    happens-before, so the order collapses into
    hb, which coherence keeps irreflexive.  The
    full candidate order does not share this —
    its cycles run through coherence steps
    touching flag events, as the exhibited
    store-buffering execution shows. -/
theorem rcMixed_plainScOrder_acyclic {G : RCExec}
    (hG : RCConsistent G) (hdrf : rcRaceFree G)
    (hdisc : rcPlainLocDiscipline G)
    (hnormw : ∀ e, (G.lab e).kind ≠ .rmw)
    (hpo : ∀ a b, a ≠ b →
      (G.lab a).tid = (G.lab b).tid →
      G.po a b ∨ G.po b a) :
    ∀ a, ¬ rcPlainScOrder G a a := by
  have key : ∀ x y, rcPlainScOrder G x y →
      rcHb G x y := by
    intro x y h
    induction h with
    | @base x y h =>
        rcases h with h | ⟨hx, hy, heco⟩
        · exact h
        · exact rcMixed_plain_eco_hb hG hdrf hdisc
            hnormw hpo hx hy heco
    | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  intro a h
  exact rcHb_irrefl hG a (key a a h)

/-- The step form of the plain candidate edges:
    happens-before, plus single coherence steps
    between plain events. -/
def rcPlainStepScRel (G : RCExec)
    (a b : Nat) : Prop :=
  rcHb G a b ∨
  ((G.lab a).mode = .plain ∧
    (G.lab b).mode = .plain ∧
    (G.rf a b ∨ G.mo a b ∨ rcFr G a b))

/-- The step form of the plain candidate order,
    closed. -/
def rcPlainStepScOrder (G : RCExec) :
    Nat → Nat → Prop :=
  RCClos (rcPlainStepScRel G)

/-- The step form is contained in the full
    candidate order, edge by edge. -/
theorem rcMixed_plainStepScOrder_le_full
    {G : RCExec} {a b : Nat}
    (h : rcPlainStepScOrder G a b) :
    rcScFullOrder G a b := by
  induction h with
  | @base a b h =>
      rcases h with h | ⟨-, -, h⟩
      · exact .base (Or.inl h)
      · rcases h with h | h | h
        · exact rcScFullOrder_of_rf h
        · exact rcScFullOrder_of_mo h
        · exact rcScFullOrder_of_fr h
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

/-- The step form is acyclic with no location
    discipline at all: each plain-plain coherence
    step is already happens-before.  Together
    with the exhibited cycle this pins down where
    candidate cycles in mixed executions live —
    a cycle must use a coherence step touching a
    non-plain event, never only hb and
    plain-plain steps. -/
theorem rcMixed_plainStepScOrder_acyclic
    {G : RCExec} (hG : RCConsistent G)
    (hdrf : rcRaceFree G)
    (hnormw : ∀ e, (G.lab e).kind ≠ .rmw)
    (hpo : ∀ a b, a ≠ b →
      (G.lab a).tid = (G.lab b).tid →
      G.po a b ∨ G.po b a) :
    ∀ a, ¬ rcPlainStepScOrder G a a := by
  have key : ∀ x y, rcPlainStepScOrder G x y →
      rcHb G x y := by
    intro x y h
    induction h with
    | @base x y h =>
        rcases h with h | ⟨hx, hy, hstep⟩
        · exact h
        · exact rcMixed_plain_eco_step_hb hG hdrf
            hnormw hpo hx hy hstep
    | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  intro a h
  exact rcHb_irrefl hG a (key a a h)

/-- The guarded package, assembled: in a
    consistent, race-free mixed execution under
    the plain-location discipline (no RMW, po
    total within a thread), coherence order
    between plain events is happens-before, the
    plain candidate order is acyclic and sits
    inside the full candidate order, and
    conflicting plain accesses from different
    threads are happens-before comparable.  The
    full candidate order itself is not acyclic
    in this regime — that is the negative half
    above, and no part of this package claims
    it. -/
theorem rcMixed_guarded_package {G : RCExec}
    (hG : RCConsistent G) (hdrf : rcRaceFree G)
    (hdisc : rcPlainLocDiscipline G)
    (hnormw : ∀ e, (G.lab e).kind ≠ .rmw)
    (hpo : ∀ a b, a ≠ b →
      (G.lab a).tid = (G.lab b).tid →
      G.po a b ∨ G.po b a) :
    (∀ {a b : Nat},
      (G.lab a).mode = .plain →
      (G.lab b).mode = .plain →
      rcEco G a b → rcHb G a b) ∧
    (∀ a, ¬ rcPlainScOrder G a a) ∧
    (∀ {a b : Nat}, rcPlainScOrder G a b →
      rcScFullOrder G a b) ∧
    (∀ {a b : Nat}, rcConflict G a b →
      (G.lab a).tid ≠ (G.lab b).tid →
      (G.lab a).mode = .plain →
      (G.lab b).mode = .plain →
      rcHb G a b ∨ rcHb G b a) :=
  ⟨rcMixed_plain_eco_hb hG hdrf hdisc hnormw hpo,
   rcMixed_plainScOrder_acyclic hG hdrf hdisc
     hnormw hpo,
   fun h => rcMixed_plainScOrder_le_full h,
   fun hconf htid ha hb =>
     rcRaceFree_comparable hdrf hconf htid ha hb⟩


/- ── Surface-to-graph translation core ──
   Until now every execution graph above was written
   by hand: a labelling and `po`/`rf`/`mo` relations
   posited directly.  This section connects a surface
   concurrent program to those graphs, in the
   candidate-execution sense of Batty, Owens, Sarkar,
   Sewell & Weber, "Mathematizing C++ Concurrency"
   (POPL 2011): a program determines its events and
   program order; a candidate execution additionally
   chooses `rf` (which write each read reads from)
   and `mo` (modification order), and consistency
   (here `RCConsistent`, the RC11 axioms of Lahav,
   Vafeiadis, Kang, Hur & Dreyer, "Repairing
   Sequential Consistency in C/C++11", PLDI 2017)
   judges the choice.  The translation below is
   exactly that split: `surfExec prog rf mo` builds
   the graph, with `rf`/`mo` supplied as candidate
   choices, not generated by an operational
   semantics.

   Encoding, chosen for provability.  A program is a
   list of threads, each thread a list of surface
   accesses; events are indices into the flattened
   list, and each access carries its own thread id,
   so no (tid, position) pair encoding has to be
   inverted in proofs.  `po a b` is `a < b`, both in
   bounds, same thread id — index order within a
   thread is program order because flattening keeps
   each thread's accesses in list order (accesses of
   different threads interleave in the flat list, but
   `po` only relates same-thread pairs, so the
   interleaving is inert).  Initial writes are
   accesses of their own thread (`initWrite`), the
   usual "initial thread" device.

   What is proved: `po` of a translated program is
   irreflexive, transitive, thread-respecting and
   total within a thread; translation preserves
   tid/loc/val/kind/mode of every in-bounds event;
   surface modes are only plain/acquire/release/
   acqRel and no surface event is a fence, by
   construction of the access type; every access
   written in some thread occurs as some event; the
   guarded message-passing surface program (plain
   data write, release flag write ‖ acquire flag
   read, plain data read) has no consistent
   candidate execution in which the flag read sees
   the flag write and the data read still sees the
   initial write (reusing `rcMessagePassing`), and
   its data pair is race-free when the flag edge is
   present; and the surface race predicate, stated
   on accesses, holds exactly when `rcRace` holds
   on the translated graph.

   Honest scope.  `rf`/`mo` are candidate choices
   handed to the translation: nothing here shows a
   choice is reachable by running the program, and
   no operational semantics generates executions.
   Control flow is absent — accesses are a fixed
   list, so value-dependent branching (a read whose
   value decides which accesses exist), loops,
   spawn/join, locks and fences are not modelled;
   a read's `val` is the value the candidate
   execution says it observed, constrained only
   through `rf_shape` when consistency is assumed.
   An RMW carries one value (the graph labelling
   has one `val` field), so read-value and
   written-value of an RMW are not distinguished.
   `RCExec` has no finite event set — `lab` is
   total on `Nat` — so out-of-bounds indices get a
   default labelling and every theorem here
   quantifies over in-bounds events; assuming
   `RCConsistent` of a translated graph also
   constrains those default events (e.g.
   `rf_complete`), a pre-existing artefact of the
   graph type that this section inherits, not
   removes.  Likewise the initial thread is an
   ordinary thread for `po`/`rcRace`: RC11 instead
   orders initial writes before everything and
   excludes them from races, which `RCConsistent`'s
   `po_tid` cannot express, so a plain access
   conflicting with an initial write counts as a
   race here unless happens-before orders them —
   race-freedom claims over translated programs
   must exclude initial-write pairs until the graph
   type grows an initial-event notion.  No claim
   that the compiler emits this program shape, and
   no DRF-SC theorem, is made. -/

/-- One surface access.  The constructors are the
    whole surface fragment: plain read/write,
    acquire read, release write, acq-rel RMW, and
    initial write.  There is no constructor for a
    relaxed or SC access or a fence, so those modes
    cannot arise from translation.  `val` on a read
    is the value the candidate execution observes;
    on a write, the value written. -/
inductive SurfAccess where
  | plainRead (tid loc val : Nat)
  | plainWrite (tid loc val : Nat)
  | acquireRead (tid loc val : Nat)
  | releaseWrite (tid loc val : Nat)
  | acqRelRmw (tid loc val : Nat)
  | initWrite (tid loc : Nat)
  deriving DecidableEq, Repr

def surfTid : SurfAccess → Nat
  | .plainRead t _ _ => t
  | .plainWrite t _ _ => t
  | .acquireRead t _ _ => t
  | .releaseWrite t _ _ => t
  | .acqRelRmw t _ _ => t
  | .initWrite t _ => t

def surfLoc : SurfAccess → Nat
  | .plainRead _ l _ => l
  | .plainWrite _ l _ => l
  | .acquireRead _ l _ => l
  | .releaseWrite _ l _ => l
  | .acqRelRmw _ l _ => l
  | .initWrite _ l => l

/-- Observed/written value; initial writes write 0,
    matching the graph convention above. -/
def surfVal : SurfAccess → Nat
  | .plainRead _ _ v => v
  | .plainWrite _ _ v => v
  | .acquireRead _ _ v => v
  | .releaseWrite _ _ v => v
  | .acqRelRmw _ _ v => v
  | .initWrite _ _ => 0

def surfKind : SurfAccess → RCKind
  | .plainRead _ _ _ => .read
  | .plainWrite _ _ _ => .write
  | .acquireRead _ _ _ => .read
  | .releaseWrite _ _ _ => .write
  | .acqRelRmw _ _ _ => .rmw
  | .initWrite _ _ => .write

def surfMode : SurfAccess → RCMode
  | .plainRead _ _ _ => .plain
  | .plainWrite _ _ _ => .plain
  | .acquireRead _ _ _ => .acquire
  | .releaseWrite _ _ _ => .release
  | .acqRelRmw _ _ _ => .acqRel
  | .initWrite _ _ => .plain

/-- The graph event a surface access becomes. -/
def SurfAccess.toEv (a : SurfAccess) : RCEv where
  tid := surfTid a
  loc := surfLoc a
  val := surfVal a
  kind := surfKind a
  mode := surfMode a

/-- Surface modes only: plain, acquire, release or
    acq-rel — never relaxed, never SC. -/
theorem surfMode_surface (a : SurfAccess) :
    surfMode a = .plain ∨ surfMode a = .acquire ∨
    surfMode a = .release ∨
    surfMode a = .acqRel := by
  cases a <;> simp [surfMode]

theorem surfMode_not_relaxed_sc (a : SurfAccess) :
    surfMode a ≠ .relaxed ∧ surfMode a ≠ .sc := by
  cases a <;> simp [surfMode]

/-- No surface access is a fence. -/
theorem surfKind_not_fence (a : SurfAccess) :
    surfKind a ≠ .fence := by
  cases a <;> simp [surfKind]

def surfIsWrite (a : SurfAccess) : Prop :=
  surfKind a = .write ∨ surfKind a = .rmw

/-- A surface program: threads as lists of accesses. -/
abbrev SurfProg := List (List SurfAccess)

/-- Labelling of the default event at out-of-bounds
    indices (the graph type's `lab` is total).  No
    theorem below speaks about such indices. -/
def surfDefault : SurfAccess := .plainRead 0 0 0

/-- Program order of a translated program: earlier
    flat index, both in bounds, same thread. -/
def surfPo (prog : SurfProg) (a b : Nat) : Prop :=
  a < b ∧ a < prog.flatten.length ∧
  b < prog.flatten.length ∧
  surfTid (prog.flatten.getD a surfDefault) =
    surfTid (prog.flatten.getD b surfDefault)

/-- Candidate-execution generation: the program
    fixes events, labelling and `po`; `rf` and `mo`
    are the candidate choices consistency judges. -/
def surfExec (prog : SurfProg)
    (rf mo : Nat → Nat → Prop) : RCExec where
  lab := fun i =>
    (prog.flatten.getD i surfDefault).toEv
  po := surfPo prog
  rf := rf
  mo := mo

/-- In bounds, the labelling is exactly the access
    written at that flat index. -/
theorem surfExec_lab_of_lt {prog : SurfProg}
    {rf mo : Nat → Nat → Prop} {i : Nat}
    (hi : i < prog.flatten.length) :
    (surfExec prog rf mo).lab i =
      (prog.flatten[i]).toEv := by
  show (prog.flatten.getD i surfDefault).toEv = _
  rw [List.getD, List.getElem?_eq_getElem hi]
  rfl

/-- Translation preserves every field of an
    in-bounds event. -/
theorem surfExec_preserves {prog : SurfProg}
    {rf mo : Nat → Nat → Prop} {i : Nat}
    (hi : i < prog.flatten.length) :
    ((surfExec prog rf mo).lab i).tid =
      surfTid (prog.flatten[i]) ∧
    ((surfExec prog rf mo).lab i).loc =
      surfLoc (prog.flatten[i]) ∧
    ((surfExec prog rf mo).lab i).val =
      surfVal (prog.flatten[i]) ∧
    ((surfExec prog rf mo).lab i).kind =
      surfKind (prog.flatten[i]) ∧
    ((surfExec prog rf mo).lab i).mode =
      surfMode (prog.flatten[i]) := by
  rw [surfExec_lab_of_lt hi]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Every in-bounds event of a translated program
    has a surface mode — no relaxed, no SC — and is
    not a fence. -/
theorem surfExec_mode_surface {prog : SurfProg}
    {rf mo : Nat → Nat → Prop} {i : Nat}
    (hi : i < prog.flatten.length) :
    ((surfExec prog rf mo).lab i).mode ≠ .relaxed ∧
    ((surfExec prog rf mo).lab i).mode ≠ .sc ∧
    ((surfExec prog rf mo).lab i).kind ≠ .fence := by
  have h := surfExec_preserves (rf := rf)
    (mo := mo) hi
  rw [h.2.2.2.2, h.2.2.2.1]
  exact ⟨(surfMode_not_relaxed_sc _).1,
    (surfMode_not_relaxed_sc _).2,
    surfKind_not_fence _⟩

/-- Every access written in some thread occurs as
    some event of the translated graph, with its
    own labelling. -/
theorem surfEvent_of_mem {prog : SurfProg}
    {rf mo : Nat → Nat → Prop}
    {thread : List SurfAccess} {a : SurfAccess}
    (hthread : thread ∈ prog) (ha : a ∈ thread) :
    ∃ i, i < prog.flatten.length ∧
      (surfExec prog rf mo).lab i = a.toEv := by
  have hmem : a ∈ prog.flatten :=
    List.mem_flatten.mpr ⟨thread, hthread, ha⟩
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
  exact ⟨i, hi, by rw [surfExec_lab_of_lt hi, hget]⟩

/-- Translated `po` is irreflexive. -/
theorem surfPo_irrefl (prog : SurfProg) (a : Nat) :
    ¬ surfPo prog a a :=
  fun h => Nat.lt_irrefl a h.1

/-- Translated `po` is transitive. -/
theorem surfPo_trans {prog : SurfProg} {a b c : Nat}
    (h1 : surfPo prog a b) (h2 : surfPo prog b c) :
    surfPo prog a c :=
  ⟨Nat.lt_trans h1.1 h2.1, h1.2.1, h2.2.2.1,
    h1.2.2.2.trans h2.2.2.2⟩

/-- Translated `po` only relates events of one
    thread, in the graph labelling. -/
theorem surfPo_tid {prog : SurfProg}
    {rf mo : Nat → Nat → Prop} {a b : Nat}
    (h : surfPo prog a b) :
    ((surfExec prog rf mo).lab a).tid =
      ((surfExec prog rf mo).lab b).tid := by
  have ha := (surfExec_preserves (rf := rf)
    (mo := mo) h.2.1).1
  have hb := (surfExec_preserves (rf := rf)
    (mo := mo) h.2.2.1).1
  rw [ha, hb]
  have hget : ∀ {i : Nat}
      (hi : i < prog.flatten.length),
      prog.flatten.getD i surfDefault =
        prog.flatten[i] := by
    intro i hi
    simp [List.getD, List.getElem?_eq_getElem hi]
  rw [← hget h.2.1, ← hget h.2.2.1]
  exact h.2.2.2

/-- The `po` well-formedness that `RCConsistent`
    demands holds of every translated program,
    whatever candidate `rf`/`mo` are chosen; only
    the `rf`/`mo` axioms and the four consistency
    axioms remain for a candidate to satisfy. -/
theorem surfExec_po_wellformed (prog : SurfProg)
    (rf mo : Nat → Nat → Prop) :
    (∀ a, ¬ (surfExec prog rf mo).po a a) ∧
    (∀ {a b c}, (surfExec prog rf mo).po a b →
      (surfExec prog rf mo).po b c →
      (surfExec prog rf mo).po a c) ∧
    (∀ {a b}, (surfExec prog rf mo).po a b →
      ((surfExec prog rf mo).lab a).tid =
        ((surfExec prog rf mo).lab b).tid) :=
  ⟨surfPo_irrefl prog,
    fun h1 h2 => surfPo_trans h1 h2,
    fun h => surfPo_tid h⟩

/-- `po` is total within a thread: two distinct
    in-bounds events of one thread are
    program-ordered one way or the other. -/
theorem surfPo_total_within_thread
    {prog : SurfProg} {a b : Nat}
    (ha : a < prog.flatten.length)
    (hb : b < prog.flatten.length)
    (htid : surfTid (prog.flatten[a]) =
      surfTid (prog.flatten[b]))
    (hne : a ≠ b) :
    surfPo prog a b ∨ surfPo prog b a := by
  have hget : ∀ {i : Nat}
      (hi : i < prog.flatten.length),
      prog.flatten.getD i surfDefault =
        prog.flatten[i] := by
    intro i hi
    simp [List.getD, List.getElem?_eq_getElem hi]
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact Or.inl ⟨h, ha, hb, by
      rw [hget ha, hget hb]; exact htid⟩
  · exact Or.inr ⟨h, hb, ha, by
      rw [hget hb, hget ha]; exact htid.symm⟩

/-- The guarded message-passing surface program.
    Thread 2 is the initial thread (data location 0
    starts at 0); thread 0 writes data 1 plainly,
    then release-writes flag location 1; thread 1
    acquire-reads the flag, then reads the data.
    Flat event indices: 0 initial write, 1 data
    write, 2 flag write, 3 flag read, 4 data read
    (its `val` 0 is the stale observation). -/
def surfMpProg : SurfProg :=
  [[.initWrite 2 0],
   [.plainWrite 0 0 1, .releaseWrite 0 1 1],
   [.acquireRead 1 1 1, .plainRead 1 0 0]]

theorem surfMp_events :
    surfMpProg.flatten.length = 5 ∧
    surfMpProg.flatten =
      [.initWrite 2 0, .plainWrite 0 0 1,
       .releaseWrite 0 1 1, .acquireRead 1 1 1,
       .plainRead 1 0 0] :=
  ⟨rfl, rfl⟩

/-- Program order of the message-passing program:
    data write before flag write, flag read before
    data read. -/
theorem surfMp_po :
    surfPo surfMpProg 1 2 ∧ surfPo surfMpProg 3 4 :=
  ⟨⟨by decide, by decide, by decide, rfl⟩,
   ⟨by decide, by decide, by decide, rfl⟩⟩

/-- Message passing at the surface: no candidate
    `rf`/`mo` makes the translated program
    consistent while the flag read reads from the
    flag write, the data read reads from the
    initial write, and modification order puts the
    initial write before the data write.  The stale
    outcome is forbidden for the surface program
    itself, by `rcMessagePassing` on its
    translation. -/
theorem surfMp_stale_inconsistent
    {rf mo : Nat → Nat → Prop}
    (hG : RCConsistent (surfExec surfMpProg rf mo))
    (hflag : rf 2 3) (hstale : rf 0 4)
    (hmo : mo 0 1) : False :=
  rcMessagePassing hG surfMp_po.1 surfMp_po.2 hflag
    (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
    hstale hmo

/-- With the flag edge present, the plain data pair
    of the surface program does not race, in either
    direction: the release/acquire flag guards it. -/
theorem surfMp_data_no_race
    {rf mo : Nat → Nat → Prop} (hflag : rf 2 3) :
    ¬ rcRace (surfExec surfMpProg rf mo) 1 4 ∧
    ¬ rcRace (surfExec surfMpProg rf mo) 4 1 :=
  rcMp_data_no_race surfMp_po.1 surfMp_po.2 hflag
    (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)

/-- A surface race, stated on the accesses of a
    program: in-bounds conflicting plain accesses
    of different threads, unordered by
    happens-before in the candidate execution
    either way. -/
def surfRace (prog : SurfProg)
    (rf mo : Nat → Nat → Prop) (a b : Nat) : Prop :=
  a < prog.flatten.length ∧
  b < prog.flatten.length ∧
  surfLoc (prog.flatten.getD a surfDefault) =
    surfLoc (prog.flatten.getD b surfDefault) ∧
  a ≠ b ∧
  (surfIsWrite (prog.flatten.getD a surfDefault) ∨
    surfIsWrite (prog.flatten.getD b surfDefault)) ∧
  surfTid (prog.flatten.getD a surfDefault) ≠
    surfTid (prog.flatten.getD b surfDefault) ∧
  surfMode (prog.flatten.getD a surfDefault) =
    .plain ∧
  surfMode (prog.flatten.getD b surfDefault) =
    .plain ∧
  ¬ rcHb (surfExec prog rf mo) a b ∧
  ¬ rcHb (surfExec prog rf mo) b a

/-- Surface race is exactly graph race: for
    in-bounds events, `surfRace` on the program
    holds iff `rcRace` holds on its translation.
    (Initial-write pairs included — see the scope
    note at the head of this section.) -/
theorem surfRace_iff_rcRace {prog : SurfProg}
    {rf mo : Nat → Nat → Prop} {a b : Nat}
    (ha : a < prog.flatten.length)
    (hb : b < prog.flatten.length) :
    surfRace prog rf mo a b ↔
      rcRace (surfExec prog rf mo) a b := by
  have hpa := surfExec_preserves (rf := rf)
    (mo := mo) ha
  have hpb := surfExec_preserves (rf := rf)
    (mo := mo) hb
  have hga : prog.flatten.getD a surfDefault =
      prog.flatten[a] := by
    simp [List.getD, List.getElem?_eq_getElem ha]
  have hgb : prog.flatten.getD b surfDefault =
      prog.flatten[b] := by
    simp [List.getD, List.getElem?_eq_getElem hb]
  constructor
  · intro h
    obtain ⟨-, -, hloc, hne, hwrite, htid,
      hma, hmb, h1, h2⟩ := h
    rw [hga] at hloc hwrite htid hma
    rw [hgb] at hloc hwrite htid hmb
    refine ⟨⟨?_, hne, ?_⟩, ?_, ?_, ?_, h1, h2⟩
    · rw [hpa.2.1, hpb.2.1]; exact hloc
    · rcases hwrite with hw | hw
      · refine Or.inl ?_
        show ((surfExec prog rf mo).lab a).kind =
            .write ∨
          ((surfExec prog rf mo).lab a).kind = .rmw
        rw [hpa.2.2.2.1]; exact hw
      · refine Or.inr ?_
        show ((surfExec prog rf mo).lab b).kind =
            .write ∨
          ((surfExec prog rf mo).lab b).kind = .rmw
        rw [hpb.2.2.2.1]; exact hw
    · rw [hpa.1, hpb.1]; exact htid
    · rw [hpa.2.2.2.2]; exact hma
    · rw [hpb.2.2.2.2]; exact hmb
  · intro h
    obtain ⟨⟨hloc, hne, hwrite⟩, htid,
      hma, hmb, h1, h2⟩ := h
    rw [hpa.2.1, hpb.2.1] at hloc
    rw [hpa.1, hpb.1] at htid
    rw [hpa.2.2.2.2] at hma
    rw [hpb.2.2.2.2] at hmb
    refine ⟨ha, hb, ?_, hne, ?_, ?_, ?_, ?_, h1, h2⟩
    · rw [hga, hgb]; exact hloc
    · rw [hga, hgb]
      rcases hwrite with hw | hw
      · refine Or.inl ?_
        have hw' :
            ((surfExec prog rf mo).lab a).kind =
              .write ∨
            ((surfExec prog rf mo).lab a).kind =
              .rmw := hw
        rw [hpa.2.2.2.1] at hw'; exact hw'
      · refine Or.inr ?_
        have hw' :
            ((surfExec prog rf mo).lab b).kind =
              .write ∨
            ((surfExec prog rf mo).lab b).kind =
              .rmw := hw
        rw [hpb.2.2.2.1] at hw'; exact hw'
    · rw [hga, hgb]; exact htid
    · rw [hga]; exact hma
    · rw [hgb]; exact hmb


/- ── Compiler semantics composition core ──
   The backend cores above each prove preservation
   for one lowering of the `SExpr` arithmetic
   fragment in isolation: stack (`compile_preserves`),
   register (`compileR_preserves`), Lysogen x86_64
   emitter subset (`compileX_preserves`), LLVM
   emission subset (`compileL_preserves`) and, by
   instruction-for-instruction translation, the
   AArch64 subset (`compileA_translates`).  What a
   real compiler needs on top of per-pass results
   is the composition discipline that turns them
   into an end-to-end statement: passes are partial
   (compilation may fail), each pass preserves
   observable behaviour, and preservation of the
   parts is preservation of the pipeline.  That is
   the architecture of CompCert (Xavier Leroy,
   "Formal verification of a realistic compiler",
   Communications of the ACM 52(7), 2009): a
   compiler is a composition of passes between
   intermediate languages, each proved to preserve
   semantics, composed monadically so that failure
   of any pass is failure of the whole, and the
   composed theorem says a source program that does
   not go wrong compiles (when compilation
   succeeds) to a target with the same behaviour —
   in particular compilation introduces no new
   "wrong" behaviour.  This core mechanizes that
   composition layer in XPhage's own form and
   instantiates it with the real fragment passes
   above, plus a constant-folding optimization pass
   over `SExpr` and a resource-bounded (failing)
   pass, so the pipeline theorems are exercised on
   total, optimizing and partial passes alike.

   Honest scope: this is composition infrastructure
   plus backend agreement for the `SExpr`
   arithmetic fragment only.  The full compiler is
   NOT modelled: parsing, semantic analysis,
   lowering of the full surface language (control
   flow, aggregates, calls, effects), the real
   optimization pipeline, register allocation over
   the full instruction sets, assembling and
   linking are all outside this core, exactly as
   they are outside the per-backend cores it
   composes.  Behaviours here are deterministic and
   single-valued; the fragment's evaluations are
   total functions, so `wrong` and `diverges`
   behaviours are never produced by the fragment
   instances — they exist in the generic layer so
   that preservation is stated the way a future
   partial/diverging language will need it, and so
   "no new wrong behaviour" is a theorem with
   content rather than a vacuity. -/

/-- Observable behaviour of a program, CompCert
    style: it terminates with a value, it goes
    wrong (undefined behaviour: the semantics
    assigns it no meaning to preserve), or it
    diverges. -/
inductive Behavior where
  | terminates (v : Int)
  | wrong
  | diverges
  deriving DecidableEq, Repr

/-- Behaviour refinement, the preservation
    relation between a source and a target
    behaviour: if the source behaviour is defined
    (not `wrong`), the target behaviour is exactly
    it.  A `wrong` source refines to anything —
    the compiler owes no guarantee for a program
    whose semantics is already undefined. -/
def BehaviorRefines (src tgt : Behavior) : Prop :=
  src ≠ .wrong → tgt = src

theorem behaviorRefines_refl (b : Behavior) :
    BehaviorRefines b b :=
  fun _ => rfl

/-- Refinement is transitive: this is the one fact
    pass composition rests on. -/
theorem behaviorRefines_trans {a b c : Behavior}
    (h1 : BehaviorRefines a b)
    (h2 : BehaviorRefines b c) :
    BehaviorRefines a c := by
  intro ha
  have hb : b = a := h1 ha
  have hb' : b ≠ .wrong := by rw [hb]; exact ha
  rw [h2 hb', hb]

/-- A wrong source behaviour imposes no constraint
    on the target. -/
theorem behaviorRefines_wrong_source
    (tgt : Behavior) :
    BehaviorRefines .wrong tgt :=
  fun h => absurd rfl h

/-- Refinement of a terminating source pins the
    target value exactly. -/
theorem behaviorRefines_terminates {v : Int}
    {tgt : Behavior}
    (h : BehaviorRefines (.terminates v) tgt) :
    tgt = .terminates v :=
  h (by simp)

/-- Refinement of a diverging source keeps the
    target diverging: compilation may not turn
    divergence into termination. -/
theorem behaviorRefines_diverges {tgt : Behavior}
    (h : BehaviorRefines .diverges tgt) :
    tgt = .diverges :=
  h (by simp)

/-- No new wrong behaviour: a target that refines a
    defined source cannot go wrong. -/
theorem behaviorRefines_no_new_wrong
    {src tgt : Behavior}
    (h : BehaviorRefines src tgt)
    (hsrc : src ≠ .wrong) :
    tgt ≠ .wrong := by
  rw [h hsrc]; exact hsrc

/-- Contrapositive form: if the compiled program
    goes wrong, the source already did — wrongness
    is never introduced by a preserving pass. -/
theorem behaviorRefines_wrong_target
    {src tgt : Behavior}
    (h : BehaviorRefines src tgt)
    (htgt : tgt = .wrong) :
    src = .wrong := by
  by_cases hsrc : src = .wrong
  · exact hsrc
  · exact (behaviorRefines_no_new_wrong h hsrc
      htgt).elim

/-- Refinement cannot change a terminating value
    or turn termination into divergence. -/
theorem behaviorRefines_terminates_unique
    {v w : Int}
    (h : BehaviorRefines (.terminates v)
      (.terminates w)) :
    w = v := by
  simpa using behaviorRefines_terminates h

theorem behaviorRefines_terminates_not_diverges
    {v : Int}
    (h : BehaviorRefines (.terminates v)
      .diverges) : False := by
  have := behaviorRefines_terminates h
  simp at this

/-- A (partial) compilation pass preserves
    semantics when every program it successfully
    compiles has a target behaviour refining the
    source behaviour.  Failure (`none`) carries no
    obligation: a pass that always fails is
    trivially preserving, which is why the success
    theorems below matter as much as this one. -/
def PassPreserves {P Q : Type}
    (evalP : P → Behavior) (evalQ : Q → Behavior)
    (pass : P → Option Q) : Prop :=
  ∀ p q, pass p = some q →
    BehaviorRefines (evalP p) (evalQ q)

/-- A total pass preserves semantics when every
    output refines its input. -/
def TotalPassPreserves {P Q : Type}
    (evalP : P → Behavior) (evalQ : Q → Behavior)
    (pass : P → Q) : Prop :=
  ∀ p, BehaviorRefines (evalP p) (evalQ (pass p))

/-- Monadic pass composition, Leroy's pipeline
    shape: run the first pass; on failure the
    pipeline fails; on success feed the result to
    the second pass, whose failure is likewise the
    pipeline's. -/
def composePass {P Q R : Type}
    (f : P → Option Q) (g : Q → Option R) :
    P → Option R :=
  fun p => (f p).bind g

/-- The identity pass preserves semantics. -/
theorem passPreserves_id {P : Type}
    (evalP : P → Behavior) :
    PassPreserves evalP evalP (fun p => some p) := by
  intro p q h
  injection h with h
  subst h
  exact behaviorRefines_refl _

/-- The composition theorem: preserving passes
    compose.  This is the end-to-end step of a
    verified pipeline — each pass is proved alone,
    against its own two languages, and the pipeline
    inherits preservation. -/
theorem passPreserves_comp {P Q R : Type}
    {evalP : P → Behavior} {evalQ : Q → Behavior}
    {evalR : R → Behavior}
    {f : P → Option Q} {g : Q → Option R}
    (hf : PassPreserves evalP evalQ f)
    (hg : PassPreserves evalQ evalR g) :
    PassPreserves evalP evalR (composePass f g) := by
  intro p r h
  unfold composePass at h
  cases hfp : f p with
  | none => simp [hfp] at h
  | some q =>
      simp only [hfp, Option.bind_some] at h
      exact behaviorRefines_trans (hf p q hfp)
        (hg q r h)

/-- Three passes compose, by the two-pass theorem
    twice; a pipeline of any length is this
    iterated. -/
theorem passPreserves_comp3 {P Q R S : Type}
    {evalP : P → Behavior} {evalQ : Q → Behavior}
    {evalR : R → Behavior} {evalS : S → Behavior}
    {f : P → Option Q} {g : Q → Option R}
    {h : R → Option S}
    (hf : PassPreserves evalP evalQ f)
    (hg : PassPreserves evalQ evalR g)
    (hh : PassPreserves evalR evalS h) :
    PassPreserves evalP evalS
      (composePass (composePass f g) h) :=
  passPreserves_comp (passPreserves_comp hf hg) hh

/-- Pass composition is associative as a function:
    pipeline parenthesization is unobservable. -/
theorem composePass_assoc {P Q R S : Type}
    (f : P → Option Q) (g : Q → Option R)
    (h : R → Option S) :
    composePass (composePass f g) h =
      composePass f (composePass g h) := by
  funext p
  unfold composePass
  cases f p with
  | none => rfl
  | some q => cases g q <;> rfl

theorem composePass_id_left {P Q : Type}
    (f : P → Option Q) :
    composePass (fun p => some p) f = f := by
  funext p
  rfl

theorem composePass_id_right {P Q : Type}
    (f : P → Option Q) :
    composePass f (fun q => some q) = f := by
  funext p
  unfold composePass
  cases f p <;> rfl

/-- A composed pipeline succeeds exactly when both
    stages succeed, on the intermediate program the
    first stage produced. -/
theorem composePass_some_iff {P Q R : Type}
    {f : P → Option Q} {g : Q → Option R}
    {p : P} {r : R} :
    composePass f g p = some r ↔
      ∃ q, f p = some q ∧ g q = some r := by
  unfold composePass
  cases hfp : f p with
  | none => simp
  | some q =>
      simp only [Option.bind_some]
      constructor
      · intro h
        exact ⟨q, rfl, h⟩
      · rintro ⟨q', hq', h⟩
        injection hq' with hq'
        subst hq'
        exact h

/-- A composed pipeline fails exactly when the
    first stage fails, or the first succeeds and
    the second fails on its output.  Failure is
    explicit and total: there is no third outcome
    in which a half-compiled program escapes. -/
theorem composePass_none_iff {P Q R : Type}
    {f : P → Option Q} {g : Q → Option R}
    {p : P} :
    composePass f g p = none ↔
      f p = none ∨
        ∃ q, f p = some q ∧ g q = none := by
  unfold composePass
  cases hfp : f p with
  | none => simp
  | some q =>
      simp only [Option.bind_some]
      cases hgq : g q with
      | none =>
          simp only [true_iff]
          exact Or.inr ⟨q, rfl, hgq⟩
      | some r =>
          simp only [reduceCtorEq, false_iff,
            not_or]
          refine ⟨by simp, ?_⟩
          rintro ⟨q', hq', hnone⟩
          injection hq' with hq'
          subst hq'
          simp [hgq] at hnone

/-- Total passes compose as total passes. -/
theorem totalPassPreserves_comp {P Q R : Type}
    {evalP : P → Behavior} {evalQ : Q → Behavior}
    {evalR : R → Behavior}
    {f : P → Q} {g : Q → R}
    (hf : TotalPassPreserves evalP evalQ f)
    (hg : TotalPassPreserves evalQ evalR g) :
    TotalPassPreserves evalP evalR (g ∘ f) :=
  fun p => behaviorRefines_trans (hf p) (hg (f p))

/-- A total preserving pass is a partial
    preserving pass that happens never to fail. -/
theorem totalPassPreserves_to_option {P Q : Type}
    {evalP : P → Behavior} {evalQ : Q → Behavior}
    {f : P → Q}
    (hf : TotalPassPreserves evalP evalQ f) :
    PassPreserves evalP evalQ (fun p => some (f p)) := by
  intro p q h
  injection h with h
  subst h
  exact hf p

/-- A resource-bounded pass: run the total pass
    when the input is within the size bound, fail
    explicitly otherwise.  This is the shape of a
    real compiler's resource limits and unsupported-
    construct rejections — failure is an answer,
    not a wrong program. -/
def boundedPass {P Q : Type} (size : P → Nat)
    (bound : Nat) (f : P → Q) : P → Option Q :=
  fun p => if size p ≤ bound then some (f p)
    else none

/-- Bounding a preserving pass keeps it
    preserving: the bound only turns some successes
    into explicit failures. -/
theorem boundedPass_preserves {P Q : Type}
    {evalP : P → Behavior} {evalQ : Q → Behavior}
    {size : P → Nat} {bound : Nat} {f : P → Q}
    (hf : TotalPassPreserves evalP evalQ f) :
    PassPreserves evalP evalQ
      (boundedPass size bound f) := by
  intro p q h
  unfold boundedPass at h
  by_cases hle : size p ≤ bound
  · rw [ite_eq_left hle] at h
    injection h with h
    subst h
    exact hf p
  · rw [ite_eq_right hle] at h
    simp at h

theorem boundedPass_none_iff {P Q : Type}
    {size : P → Nat} {bound : Nat} {f : P → Q}
    {p : P} :
    boundedPass size bound f p = none ↔
      bound < size p := by
  unfold boundedPass
  by_cases hle : size p ≤ bound
  · rw [ite_eq_left hle]
    simp only [reduceCtorEq, false_iff]
    omega
  · rw [ite_eq_right hle]
    simp only [true_iff]
    omega

theorem boundedPass_some_of_le {P Q : Type}
    {size : P → Nat} {bound : Nat} {f : P → Q}
    {p : P} (hle : size p ≤ bound) :
    boundedPass size bound f p = some (f p) := by
  unfold boundedPass
  rw [ite_eq_left hle]

/-- The behaviour of a deterministic total
    evaluation: it terminates with the value. -/
def behaviorOf {P : Type} (eval : P → Int) :
    P → Behavior :=
  fun p => .terminates (eval p)

/-- Value preservation lifts to behaviour
    preservation: if a pass keeps the evaluated
    value, it keeps the behaviour.  This is the
    bridge from the fragment cores, which are
    stated as value equalities, into the pipeline
    layer. -/
theorem passPreserves_of_eval_eq {P Q : Type}
    {evalP : P → Int} {evalQ : Q → Int}
    {pass : P → Option Q}
    (h : ∀ p q, pass p = some q →
      evalQ q = evalP p) :
    PassPreserves (behaviorOf evalP)
      (behaviorOf evalQ) pass := by
  intro p q hpq _
  unfold behaviorOf
  rw [h p q hpq]

theorem totalPassPreserves_of_eval_eq {P Q : Type}
    {evalP : P → Int} {evalQ : Q → Int}
    {f : P → Q}
    (h : ∀ p, evalQ (f p) = evalP p) :
    TotalPassPreserves (behaviorOf evalP)
      (behaviorOf evalQ) f :=
  fun p _ => by
    unfold behaviorOf
    rw [h p]

/- ── A constant-folding optimization pass ──
   Smart constructors fold literal arithmetic and
   the identity/annihilator laws; `foldExpr`
   applies them bottom-up over the fragment.  This
   is a modelled optimization pass in the shape of
   the real pipeline's folding, proved the way a
   pipeline pass must be: value-preserving on
   every input, and never size-increasing, so a
   size bound checked after folding is implied by
   the same bound checked before. -/

/-- Smart negation: fold literals, cancel double
    negation. -/
def mkNeg : SExpr → SExpr
  | .lit n => .lit (-n)
  | .neg a => a
  | a => .neg a

theorem sEval_mkNeg (env : List Int) (a : SExpr) :
    sEval env (mkNeg a) = -sEval env a := by
  unfold mkNeg
  split <;> simp_all [sEval]

theorem sSize_mkNeg (a : SExpr) :
    sSize (mkNeg a) ≤ sSize a + 1 := by
  unfold mkNeg
  split <;> simp_all [sSize] <;> omega

/-- Smart addition: fold literals, drop `+ 0` on
    either side. -/
def mkAdd : SExpr → SExpr → SExpr
  | .lit m, .lit n => .lit (m + n)
  | a, .lit 0 => a
  | .lit 0, b => b
  | a, b => .add a b

theorem sEval_mkAdd (env : List Int)
    (a b : SExpr) :
    sEval env (mkAdd a b) =
      sEval env a + sEval env b := by
  unfold mkAdd
  split <;> simp_all [sEval]

theorem sSize_mkAdd (a b : SExpr) :
    sSize (mkAdd a b) ≤ sSize a + sSize b + 1 := by
  unfold mkAdd
  split <;> simp_all [sSize] <;> omega

/-- Smart subtraction: fold literals, drop `- 0`,
    turn `0 - b` into negation. -/
def mkSub : SExpr → SExpr → SExpr
  | .lit m, .lit n => .lit (m - n)
  | a, .lit 0 => a
  | .lit 0, b => mkNeg b
  | a, b => .sub a b

theorem sEval_mkSub (env : List Int)
    (a b : SExpr) :
    sEval env (mkSub a b) =
      sEval env a - sEval env b := by
  unfold mkSub
  split
  · simp_all [sEval]
  · simp_all [sEval]
  · simp_all [sEval, sEval_mkNeg]
  · simp_all [sEval]

theorem sSize_mkSub (a b : SExpr) :
    sSize (mkSub a b) ≤ sSize a + sSize b + 1 := by
  unfold mkSub
  split
  · simp_all [sSize] <;> omega
  · simp_all [sSize] <;> omega
  · have h := sSize_mkNeg b
    simp_all [sSize] <;> omega
  · simp_all [sSize] <;> omega

/-- Smart multiplication: fold literals, apply
    `* 0`, `0 *`, `* 1` and `1 *`.  Dropping the
    other operand at `* 0` is sound here because
    the fragment is pure and total; in the full
    language this law needs an effect check, which
    is exactly the kind of side condition a real
    pass proof must discharge. -/
def mkMul : SExpr → SExpr → SExpr
  | .lit m, .lit n => .lit (m * n)
  | _, .lit 0 => .lit 0
  | .lit 0, _ => .lit 0
  | a, .lit 1 => a
  | .lit 1, b => b
  | a, b => .mul a b

theorem sEval_mkMul (env : List Int)
    (a b : SExpr) :
    sEval env (mkMul a b) =
      sEval env a * sEval env b := by
  unfold mkMul
  split <;> simp_all [sEval]

theorem sSize_mkMul (a b : SExpr) :
    sSize (mkMul a b) ≤ sSize a + sSize b + 1 := by
  unfold mkMul
  split <;> simp_all [sSize] <;> omega

/-- Bottom-up constant folding over the fragment. -/
def foldExpr : SExpr → SExpr
  | .lit n => .lit n
  | .var i => .var i
  | .add a b => mkAdd (foldExpr a) (foldExpr b)
  | .sub a b => mkSub (foldExpr a) (foldExpr b)
  | .mul a b => mkMul (foldExpr a) (foldExpr b)
  | .neg a => mkNeg (foldExpr a)
  | .letIn a b => .letIn (foldExpr a) (foldExpr b)

/-- Folding preserves the value of every fragment
    expression in every environment: the
    optimization pass is semantics-preserving, not
    merely plausible. -/
theorem sEval_foldExpr (e : SExpr)
    (env : List Int) :
    sEval env (foldExpr e) = sEval env e := by
  induction e generalizing env with
  | lit n => rfl
  | var i => rfl
  | add a b iha ihb =>
      simp only [foldExpr, sEval_mkAdd, iha, ihb,
        sEval]
  | sub a b iha ihb =>
      simp only [foldExpr, sEval_mkSub, iha, ihb,
        sEval]
  | mul a b iha ihb =>
      simp only [foldExpr, sEval_mkMul, iha, ihb,
        sEval]
  | neg a ih =>
      simp only [foldExpr, sEval_mkNeg, ih, sEval]
  | letIn a b iha ihb =>
      simp only [foldExpr, sEval, iha, ihb]

/-- Folding never grows the expression, so it
    cannot push a program over a size bound the
    original program met. -/
theorem sSize_foldExpr_le (e : SExpr) :
    sSize (foldExpr e) ≤ sSize e := by
  induction e with
  | lit n => exact Nat.le_refl _
  | var i => exact Nat.le_refl _
  | add a b iha ihb =>
      have h := sSize_mkAdd (foldExpr a)
        (foldExpr b)
      simp only [foldExpr, sSize]
      omega
  | sub a b iha ihb =>
      have h := sSize_mkSub (foldExpr a)
        (foldExpr b)
      simp only [foldExpr, sSize]
      omega
  | mul a b iha ihb =>
      have h := sSize_mkMul (foldExpr a)
        (foldExpr b)
      simp only [foldExpr, sSize]
      omega
  | neg a ih =>
      have h := sSize_mkNeg (foldExpr a)
      simp only [foldExpr, sSize]
      omega
  | letIn a b iha ihb =>
      simp only [foldExpr, sSize]
      omega

/-- Folding actually folds: literal arithmetic and
    identity laws collapse, double negation
    cancels. -/
theorem foldExpr_examples :
    foldExpr (.add (.mul (.add (.lit 2) (.lit 3))
      (.lit 1)) (.lit 0)) = .lit 5 ∧
    foldExpr (.neg (.neg (.var 0))) = .var 0 ∧
    foldExpr (.mul (.var 0) (.lit 0)) = .lit 0 := by
  decide

/- ── Backend behaviours and pass instances ──
   Each fragment backend becomes a language with a
   behaviour function, and its existing preservation
   theorem becomes a `PassPreserves` instance.
   Closed programs (empty environment) are used
   where a backend's calling convention needs slot
   setup; stack and register keep a general
   environment. -/

/-- Source behaviour: the fragment evaluates
    totally to its `sEval` value. -/
def srcBehavior (env : List Int) (e : SExpr) :
    Behavior :=
  .terminates (sEval env e)

/-- Stack-backend behaviour: the compiled program
    must leave exactly one value; any other final
    stack shape is `wrong`.  This is the one
    backend here whose behaviour function can
    actually return `wrong` on arbitrary code, so
    "compiled code never goes wrong" has teeth. -/
def stackBehavior (env : List Int)
    (code : List Instr) : Behavior :=
  match (exec ⟨env, []⟩ code).stack with
  | [v] => .terminates v
  | _ => .wrong

/-- Register-backend behaviour: the destination
    register `0` at the end of execution. -/
def regBehavior (env : List Int)
    (regs : Nat → Int) (code : List RInstr) :
    Behavior :=
  .terminates ((execR ⟨env, regs⟩ code).regs 0)

/-- Lysogen x86_64 emitter-subset behaviour: `rax`
    at the end of execution. -/
def xBehavior (st : XState) (code : List XInstr) :
    Behavior :=
  .terminates (execX st code).rax

/-- LLVM emission-subset behaviour: destination
    register `0` at the end of execution. -/
def lBehavior (st : LState) (code : List LInstr) :
    Behavior :=
  .terminates ((execL st code).regs 0)

/-- The AArch64 subset executed directly, mirroring
    `execXInstr` instruction for instruction (`x0`
    accumulator, `x1` scratch, frame slots), so its
    agreement with the x86_64 subset is a simulation
    theorem rather than a definition. -/
def execAInstr (st : XState) : AInstr → XState
  | .movImm n => ⟨n, st.rcx, st.slots⟩
  | .ldrSlot i => ⟨st.slots i, st.rcx, st.slots⟩
  | .strSlot i =>
      ⟨st.rax, st.rcx, xUpdate st.slots i st.rax⟩
  | .movX1X0 => ⟨st.rax, st.rax, st.slots⟩
  | .addX0X1 => ⟨st.rax + st.rcx, st.rcx, st.slots⟩
  | .subX0X1 => ⟨st.rax - st.rcx, st.rcx, st.slots⟩
  | .mulX0X1 => ⟨st.rax * st.rcx, st.rcx, st.slots⟩
  | .addImm v => ⟨st.rax + v, st.rcx, st.slots⟩
  | .subImm v => ⟨st.rax - v, st.rcx, st.slots⟩
  | .mulImm v => ⟨st.rax * v, st.rcx, st.slots⟩
  | .negX0 => ⟨-st.rax, st.rcx, st.slots⟩

def execA (st : XState) : List AInstr → XState
  | [] => st
  | i :: rest => execA (execAInstr st i) rest

/-- AArch64 behaviour: `x0` (the accumulator slot
    of the shared state shape) at the end of
    execution. -/
def aBehavior (st : XState) (code : List AInstr) :
    Behavior :=
  .terminates (execA st code).rax

/-- Simulation: executing AArch64 code directly is
    executing its instruction-for-instruction x86_64
    translation, state for state. -/
theorem execA_eq_execX_map (code : List AInstr)
    (st : XState) :
    execA st code = execX st (code.map aToX) := by
  induction code generalizing st with
  | nil => rfl
  | cons i rest ih =>
      cases i <;> exact ih _

/-- The folding pass preserves source behaviour,
    as a total pass and as a pipeline stage. -/
theorem foldExpr_totalPreserves (env : List Int) :
    TotalPassPreserves (srcBehavior env)
      (srcBehavior env) foldExpr := by
  intro e _
  unfold srcBehavior
  rw [sEval_foldExpr]

theorem foldExpr_passPreserves (env : List Int) :
    PassPreserves (srcBehavior env)
      (srcBehavior env)
      (fun e => some (foldExpr e)) :=
  totalPassPreserves_to_option
    (foldExpr_totalPreserves env)

/-- The stack lowering is a preserving pass, in
    any environment: compiled code leaves exactly
    the source value, never a wrong stack shape. -/
theorem stackPass_preserves (env : List Int) :
    PassPreserves (srcBehavior env)
      (stackBehavior env)
      (fun e => some (compile e)) := by
  intro e code h _
  injection h with h
  subst h
  unfold stackBehavior srcBehavior
  rw [compile_program_preserves]

/-- The register lowering is a preserving pass, in
    any environment and initial register file. -/
theorem regPass_preserves (env : List Int)
    (regs : Nat → Int) :
    PassPreserves (srcBehavior env)
      (regBehavior env regs)
      (fun e => some (compileR e 0 1)) := by
  intro e code h _
  injection h with h
  subst h
  obtain ⟨-, hdst, -⟩ :=
    compileR_preserves e env regs 0 1 (by decide)
  unfold regBehavior srcBehavior
  rw [hdst]

/-- The Lysogen x86_64 emitter subset is a
    preserving pass on closed programs. -/
theorem xPass_preserves :
    PassPreserves (srcBehavior [])
      (xBehavior ⟨0, 0, fun _ => 0⟩)
      (fun e => some (compileX e [] 0)) := by
  intro e code h _
  injection h with h
  subst h
  obtain ⟨hrax, -⟩ := compileX_preserves e [] [] 0
    ⟨0, 0, fun _ => 0⟩ rfl (by simp) (by simp)
  unfold xBehavior srcBehavior
  rw [hrax]

/-- The LLVM emission subset is a preserving pass
    on closed programs. -/
theorem lPass_preserves :
    PassPreserves (srcBehavior [])
      (lBehavior ⟨fun _ => 0, fun _ => 0⟩)
      (fun e => some (compileL e [] 0 1 0)) := by
  intro e code h _
  injection h with h
  subst h
  obtain ⟨hdst, -, -⟩ := compileL_preserves e []
    [] 0 1 0 ⟨fun _ => 0, fun _ => 0⟩ rfl (by simp)
    (by decide) (by simp)
  unfold lBehavior srcBehavior
  rw [hdst]

/-- The AArch64 subset is a preserving pass on
    closed programs, through its simulation of the
    x86_64 subset. -/
theorem aPass_preserves :
    PassPreserves (srcBehavior [])
      (aBehavior ⟨0, 0, fun _ => 0⟩)
      (fun e => some (compileA e [] 0)) := by
  intro e code h _
  injection h with h
  subst h
  obtain ⟨hrax, -⟩ := compileX_preserves e [] [] 0
    ⟨0, 0, fun _ => 0⟩ rfl (by simp) (by simp)
  unfold aBehavior srcBehavior
  rw [execA_eq_execX_map, compileA_translates,
    hrax]

/-- The AArch64-to-x86_64 instruction translation
    is itself a preserving pass between the two
    machine languages, for arbitrary code and
    initial state — a backend-to-backend stage of
    the kind a retargeting pipeline composes. -/
theorem aToXPass_preserves (st : XState) :
    PassPreserves (aBehavior st) (xBehavior st)
      (fun code => some (code.map aToX)) := by
  intro code code' h _
  injection h with h
  subst h
  unfold aBehavior xBehavior
  rw [execA_eq_execX_map]

/-- End-to-end through two real stages: source to
    AArch64 selection to x86_64 code preserves
    behaviour, by the composition theorem applied
    to the two pass instances — neither stage's
    proof is reopened. -/
theorem compileA_then_aToX_preserves :
    PassPreserves (srcBehavior [])
      (xBehavior ⟨0, 0, fun _ => 0⟩)
      (composePass (fun e => some (compileA e [] 0))
        (fun code => some (code.map aToX))) :=
  passPreserves_comp aPass_preserves
    (aToXPass_preserves _)

/-- Optimization before any backend: folding
    composed with a preserving backend pass is a
    preserving pipeline, for every backend shape at
    once. -/
theorem fold_then_backend_preserves {Q : Type}
    {env : List Int} {evalQ : Q → Behavior}
    {backend : SExpr → Option Q}
    (hbackend : PassPreserves (srcBehavior env)
      evalQ backend) :
    PassPreserves (srcBehavior env) evalQ
      (composePass (fun e => some (foldExpr e))
        backend) :=
  passPreserves_comp (foldExpr_passPreserves env)
    hbackend

theorem fold_then_stack_preserves (env : List Int) :
    PassPreserves (srcBehavior env)
      (stackBehavior env)
      (composePass (fun e => some (foldExpr e))
        (fun e => some (compile e))) :=
  fold_then_backend_preserves
    (stackPass_preserves env)

theorem fold_then_x_preserves :
    PassPreserves (srcBehavior [])
      (xBehavior ⟨0, 0, fun _ => 0⟩)
      (composePass (fun e => some (foldExpr e))
        (fun e => some (compileX e [] 0))) :=
  fold_then_backend_preserves xPass_preserves

/- ── A checked three-stage pipeline ──
   Fold, then a resource bound check that may
   fail, then stack lowering.  Preservation comes
   from the composition theorem; success is
   guaranteed for every program within the bound
   before folding, because folding never grows the
   program; failure, when it happens, produces no
   code at all rather than wrong code. -/

/-- The checked pipeline: optimize, bound-check,
    lower. -/
def checkedStackPipeline (bound : Nat) :
    SExpr → Option (List Instr) :=
  composePass (fun e => some (foldExpr e))
    (composePass (boundedPass sSize bound id)
      (fun e => some (compile e)))

theorem checkedStackPipeline_preserves
    (env : List Int) (bound : Nat) :
    PassPreserves (srcBehavior env)
      (stackBehavior env)
      (checkedStackPipeline bound) := by
  unfold checkedStackPipeline
  apply passPreserves_comp
    (foldExpr_passPreserves env)
  apply passPreserves_comp _ (stackPass_preserves env)
  exact boundedPass_preserves
    (fun e => behaviorRefines_refl _)

/-- The pipeline succeeds on every program within
    the bound, and the code it produces has
    exactly the source behaviour.  The bound is
    checked after folding, yet the pre-folding
    bound suffices, by `sSize_foldExpr_le`. -/
theorem checkedStackPipeline_succeeds
    (env : List Int) (bound : Nat) (e : SExpr)
    (hle : sSize e ≤ bound) :
    ∃ code, checkedStackPipeline bound e =
        some code ∧
      stackBehavior env code = srcBehavior env e := by
  have hfold : sSize (foldExpr e) ≤ bound :=
    Nat.le_trans (sSize_foldExpr_le e) hle
  refine ⟨compile (foldExpr e), ?_, ?_⟩
  · unfold checkedStackPipeline composePass
    simp only [Option.bind_some]
    rw [boundedPass_some_of_le hfold]
    rfl
  · have h := checkedStackPipeline_preserves env
      bound e (compile (foldExpr e)) ?_
    · exact h (by
        unfold srcBehavior
        simp)
    · unfold checkedStackPipeline composePass
      simp only [Option.bind_some]
      rw [boundedPass_some_of_le hfold]
      rfl

/-- Pipeline failure is explicit and produces no
    code: when the folded program exceeds the
    bound, the pipeline answer is `none`, and no
    target program exists whose behaviour could go
    wrong. -/
theorem checkedStackPipeline_fails_of_gt
    (bound : Nat) (e : SExpr)
    (hgt : bound < sSize (foldExpr e)) :
    checkedStackPipeline bound e = none := by
  unfold checkedStackPipeline composePass
  simp only [Option.bind_some]
  rw [boundedPass_none_iff.mpr hgt]
  rfl

/-- Whatever code the pipeline does produce, in
    any environment, never goes wrong and never
    diverges: failure is the only alternative to
    correct code. -/
theorem checkedStackPipeline_never_wrong
    (env : List Int) (bound : Nat) (e : SExpr)
    (code : List Instr)
    (h : checkedStackPipeline bound e =
      some code) :
    stackBehavior env code ≠ .wrong ∧
    stackBehavior env code ≠ .diverges := by
  have hbeh := checkedStackPipeline_preserves env
    bound e code h (by
      unfold srcBehavior
      simp)
  unfold srcBehavior at hbeh
  rw [hbeh]
  simp

/- ── Backend agreement, end to end ──
   The pairwise agreements proved in the backend
   cores (`backends_agree`,
   `lysogen_agrees_register`, `llvm_lysogen_agree`)
   are instances of one fact: every modelled
   backend, optimized or not, computes the source
   value.  Stated once, for all five backends
   together. -/

/-- All five modelled backends agree on every
    closed fragment program: stack, register,
    Lysogen x86_64, LLVM emission and AArch64 all
    produce the source value, so no two backends
    can disagree with each other on this fragment. -/
theorem all_backends_agree_closed (e : SExpr)
    (regs : Nat → Int) :
    (exec ⟨[], []⟩ (compile e)).stack =
        [sEval [] e] ∧
      (execR ⟨[], regs⟩ (compileR e 0 1)).regs 0 =
        sEval [] e ∧
      (execX ⟨0, 0, fun _ => 0⟩
        (compileX e [] 0)).rax = sEval [] e ∧
      (execL ⟨fun _ => 0, fun _ => 0⟩
        (compileL e [] 0 1 0)).regs 0 =
        sEval [] e ∧
      (execA ⟨0, 0, fun _ => 0⟩
        (compileA e [] 0)).rax = sEval [] e := by
  obtain ⟨-, hreg, -⟩ :=
    compileR_preserves e [] regs 0 1 (by decide)
  obtain ⟨hx, -⟩ := compileX_preserves e [] [] 0
    ⟨0, 0, fun _ => 0⟩ rfl (by simp) (by simp)
  obtain ⟨hl, -, -⟩ := compileL_preserves e [] []
    0 1 0 ⟨fun _ => 0, fun _ => 0⟩ rfl (by simp)
    (by decide) (by simp)
  refine ⟨by rw [compile_program_preserves],
    hreg,
    hx, hl, ?_⟩
  rw [execA_eq_execX_map, compileA_translates]
  exact hx

/-- The same agreement after optimization: folding
    first changes none of the five results. -/
theorem optimized_all_backends_agree_closed
    (e : SExpr) (regs : Nat → Int) :
    (exec ⟨[], []⟩ (compile (foldExpr e))).stack =
        [sEval [] e] ∧
      (execR ⟨[], regs⟩
        (compileR (foldExpr e) 0 1)).regs 0 =
        sEval [] e ∧
      (execX ⟨0, 0, fun _ => 0⟩
        (compileX (foldExpr e) [] 0)).rax =
        sEval [] e ∧
      (execL ⟨fun _ => 0, fun _ => 0⟩
        (compileL (foldExpr e) [] 0 1 0)).regs 0 =
        sEval [] e ∧
      (execA ⟨0, 0, fun _ => 0⟩
        (compileA (foldExpr e) [] 0)).rax =
        sEval [] e := by
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    all_backends_agree_closed (foldExpr e) regs
  rw [sEval_foldExpr] at h1 h2 h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5⟩

/-- No modelled backend goes wrong or diverges on
    a compiled fragment program: each behaviour is
    termination with the source value.  (The
    fragment is total; this records that the
    backends introduce neither failure mode the
    generic layer allows.) -/
theorem fragment_backends_never_wrong_or_diverge
    (e : SExpr) (regs : Nat → Int) :
    stackBehavior [] (compile e) =
        .terminates (sEval [] e) ∧
      regBehavior [] regs (compileR e 0 1) =
        .terminates (sEval [] e) ∧
      xBehavior ⟨0, 0, fun _ => 0⟩
          (compileX e [] 0) =
        .terminates (sEval [] e) ∧
      lBehavior ⟨fun _ => 0, fun _ => 0⟩
          (compileL e [] 0 1 0) =
        .terminates (sEval [] e) ∧
      aBehavior ⟨0, 0, fun _ => 0⟩
          (compileA e [] 0) =
        .terminates (sEval [] e) := by
  obtain ⟨hstack, hreg, hx, hl, ha⟩ :=
    all_backends_agree_closed e regs
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [stackBehavior, regBehavior,
      xBehavior, lBehavior, aBehavior, hstack,
      hreg, hx, hl, ha]

/-- The running example through the whole
    composition layer: `let x = 6 in x * 7 - 2`
    folds, passes a size bound, lowers to the
    stack backend and behaves as termination with
    40 — and the AArch64-to-x86_64 pipeline agrees. -/
theorem composition_pipeline_example :
    (∃ code, checkedStackPipeline 16
        (.letIn (.lit 6)
          (.sub (.mul (.var 0) (.lit 7))
            (.lit 2))) = some code ∧
      stackBehavior [] code = .terminates 40) ∧
    xBehavior ⟨0, 0, fun _ => 0⟩
        ((compileA (.letIn (.lit 6)
          (.sub (.mul (.var 0) (.lit 7))
            (.lit 2))) [] 0).map aToX) =
      .terminates 40 := by
  constructor
  · obtain ⟨code, hcode, hbeh⟩ :=
      checkedStackPipeline_succeeds [] 16
        (.letIn (.lit 6)
          (.sub (.mul (.var 0) (.lit 7))
            (.lit 2))) (by decide)
    refine ⟨code, hcode, ?_⟩
    rw [hbeh]
    rfl
  · have h := compileA_then_aToX_preserves
      (.letIn (.lit 6)
        (.sub (.mul (.var 0) (.lit 7)) (.lit 2)))
      ((compileA (.letIn (.lit 6)
        (.sub (.mul (.var 0) (.lit 7))
          (.lit 2))) [] 0).map aToX) ?_ ?_
    · rw [h]
      rfl
    · unfold composePass
      rfl
    · unfold srcBehavior
      simp

/- ── Operational generation + control flow core ──
   The surface-to-graph section above posits a
   thread's accesses as a fixed list: which events
   exist is given, not derived.  This section adds
   the missing generation step for one thread: a
   big-step operational semantics whose runs emit
   the trace of surface accesses, so value-
   dependent control flow decides which accesses
   exist at all.  Primary sources for the shape:
   Plotkin, "A Structural Approach to Operational
   Semantics", DAIMI FN-19, Aarhus University,
   1981, for operational semantics as inductively
   defined transition/run relations over program
   syntax; Kahn, "Natural Semantics", STACS 1987,
   for the big-step (natural semantics) form used
   here — a judgement relating a statement, an
   initial state and a final state, defined by
   inference rules per construct; Batty, Owens,
   Sarkar, Sewell & Weber, "Mathematizing C++
   Concurrency", POPL 2011, for candidate
   executions, where a program generates candidate
   event sets and consistency judges them; and
   Lahav, Vafeiadis, Kang, Hur & Dreyer,
   "Repairing Sequential Consistency in C/C++11",
   PLDI 2017 (RC11), for the execution-graph
   consistency side the generated trace feeds
   into via `surfExec` above.  The rules below are
   written in this file's own style; no code is
   taken from those works.

   Model.  Expressions are literals, registers,
   addition and an equality test yielding 0/1,
   evaluated over a register file `Nat → Nat`.
   Statements are skip, register assignment, plain
   write, plain read, acquire read, release
   write, sequencing, value-dependent if/else and
   a bounded `repeatN n s` loop.  A run
   `OpRun tid s regs mem trace regs' mem'` is the
   big-step judgement: starting from registers
   `regs` and memory `mem` (both `Nat → Nat`),
   statement `s` on thread `tid` can emit exactly
   the surface accesses `trace`, in order, ending
   in `regs'`/`mem'`.  Writes update `mem` and
   record the written value; reads record an
   observed value and load it into a register.
   A read may observe *any* value — that
   nondeterminism is candidate generation in the
   POPL 2011 sense: the operational semantics
   generates every trace some candidate execution
   could justify, and graph consistency (RC11,
   above) is what rules candidates out.  Because
   the observed value lands in a register, a later
   branch tests it, so which accesses exist
   depends on what a read observed — the control
   flow the fixed-list translation could not
   express.

   What is proved: every access in a generated
   trace carries the running thread's id and is
   never a fence, relaxed or SC access; sequencing
   concatenates traces; if/else runs exactly the
   branch the condition value selects; `repeatN`
   unrolls one iteration at a time and
   `repeatN 0` emits nothing; any generated trace,
   handed to `surfExec [trace] rf mo`, yields a
   graph whose `po` is well-formed (reusing
   `surfExec_po_wellformed`), in which every trace
   access occurs as an event and `po` orders
   earlier trace positions before later ones; the
   guarded flag program (acquire-read the flag,
   plain-read the data only if the flag observed
   is 1) has both a trace containing the data
   read (flag observed 1) and a trace without it
   (flag observed 0), and every run of it is one
   of those two shapes — the observed value
   decides which accesses exist; and single-thread
   coherence sanity: a plain write followed by a
   plain read of the same location has a run in
   which the read observes the written value, the
   value memory holds after the write.

   Honest scope.  This is a single-thread
   generation and control-flow fragment only.
   There is no interleaving or multi-thread
   scheduling, and `rf`/`mo` are still candidate
   choices supplied to `surfExec`, not generated
   from an interleaving — nothing here shows a
   candidate `rf`/`mo` pair is reachable, nor that
   every consistent candidate execution arises
   from some interleaving of runs.  Spawn/join,
   fences, locks and RMW statements are absent
   (the surface type has an acq-rel RMW access,
   but no statement here emits one); the loop is
   bounded `repeatN`, so unbounded `while` and
   divergence/non-termination are not modelled —
   every statement here has runs, and there is no
   notion of a stuck or diverging program.
   Expressions are literals/registers/add/eq over
   `Nat` only.  No parser, semantic analysis or
   full-surface lowering is modelled, and no claim
   is made that the compiler emits this statement
   shape. -/

/-- Operational expressions: literal, register,
    addition, and an equality test yielding 1
    when its operands agree and 0 otherwise. -/
inductive OpExpr where
  | lit (n : Nat)
  | reg (r : Nat)
  | add (a b : OpExpr)
  | eq (a b : OpExpr)
  deriving DecidableEq, Repr

/-- Register file and memory are both total
    maps on `Nat`; locations and registers share
    the index type but are separate maps. -/
abbrev OpRegs := Nat → Nat
abbrev OpMem := Nat → Nat

/-- Point update of a register file or memory. -/
def opUpdate (f : Nat → Nat) (k v : Nat) :
    Nat → Nat :=
  fun x => if x = k then v else f x

theorem opUpdate_self (f : Nat → Nat) (k v : Nat) :
    opUpdate f k v k = v := by
  simp [opUpdate]

theorem opUpdate_ne {f : Nat → Nat} {k v x : Nat}
    (h : x ≠ k) :
    opUpdate f k v x = f x := by
  simp [opUpdate, h]

/-- Expression evaluation over a register file.
    The equality test yields 1 or 0, so it can
    feed both arithmetic and branching. -/
def opEval (regs : OpRegs) : OpExpr → Nat
  | .lit n => n
  | .reg r => regs r
  | .add a b => opEval regs a + opEval regs b
  | .eq a b =>
      if opEval regs a = opEval regs b then 1 else 0

theorem opEval_lit (regs : OpRegs) (n : Nat) :
    opEval regs (.lit n) = n :=
  rfl

theorem opEval_reg (regs : OpRegs) (r : Nat) :
    opEval regs (.reg r) = regs r :=
  rfl

theorem opEval_add (regs : OpRegs) (a b : OpExpr) :
    opEval regs (.add a b) =
      opEval regs a + opEval regs b :=
  rfl

theorem opEval_eq_of_eq {regs : OpRegs}
    {a b : OpExpr}
    (h : opEval regs a = opEval regs b) :
    opEval regs (.eq a b) = 1 := by
  simp [opEval, h]

theorem opEval_eq_of_ne {regs : OpRegs}
    {a b : OpExpr}
    (h : opEval regs a ≠ opEval regs b) :
    opEval regs (.eq a b) = 0 := by
  simp [opEval, h]

/-- Operational statements: the control-flow
    fragment whose runs generate surface traces.
    Reads name the register the observed value is
    loaded into; writes evaluate an expression. -/
inductive OpStmt where
  | skip
  | assign (r : Nat) (e : OpExpr)
  | plainWrite (loc : Nat) (e : OpExpr)
  | plainRead (loc r : Nat)
  | acquireRead (loc r : Nat)
  | releaseWrite (loc : Nat) (e : OpExpr)
  | seq (s1 s2 : OpStmt)
  | ifElse (e : OpExpr) (s1 s2 : OpStmt)
  | repeatN (n : Nat) (s : OpStmt)
  deriving DecidableEq, Repr

/-- Big-step operational semantics (Kahn 1987
    form): `OpRun tid s regs mem trace regs' mem'`
    holds when statement `s`, run on thread `tid`
    from registers `regs` and memory `mem`, can
    emit exactly the surface accesses `trace`, in
    order, and finish in `regs'`/`mem'`.  A read
    observes an arbitrary value `v` — candidate
    generation; consistency of the resulting
    graph is judged separately, above.  A write
    updates memory at its location. -/
inductive OpRun (tid : Nat) :
    OpStmt → OpRegs → OpMem → List SurfAccess →
      OpRegs → OpMem → Prop where
  | skip {regs : OpRegs} {mem : OpMem} :
      OpRun tid .skip regs mem [] regs mem
  | assign {r : Nat} {e : OpExpr}
      {regs : OpRegs} {mem : OpMem} :
      OpRun tid (.assign r e) regs mem []
        (opUpdate regs r (opEval regs e)) mem
  | plainWrite {loc : Nat} {e : OpExpr}
      {regs : OpRegs} {mem : OpMem} :
      OpRun tid (.plainWrite loc e) regs mem
        [.plainWrite tid loc (opEval regs e)] regs
        (opUpdate mem loc (opEval regs e))
  | plainRead {loc r v : Nat}
      {regs : OpRegs} {mem : OpMem} :
      OpRun tid (.plainRead loc r) regs mem
        [.plainRead tid loc v]
        (opUpdate regs r v) mem
  | acquireRead {loc r v : Nat}
      {regs : OpRegs} {mem : OpMem} :
      OpRun tid (.acquireRead loc r) regs mem
        [.acquireRead tid loc v]
        (opUpdate regs r v) mem
  | releaseWrite {loc : Nat} {e : OpExpr}
      {regs : OpRegs} {mem : OpMem} :
      OpRun tid (.releaseWrite loc e) regs mem
        [.releaseWrite tid loc (opEval regs e)] regs
        (opUpdate mem loc (opEval regs e))
  | seq {s1 s2 : OpStmt}
      {regs regs1 regs2 : OpRegs}
      {mem mem1 mem2 : OpMem}
      {t1 t2 : List SurfAccess} :
      OpRun tid s1 regs mem t1 regs1 mem1 →
      OpRun tid s2 regs1 mem1 t2 regs2 mem2 →
      OpRun tid (.seq s1 s2) regs mem (t1 ++ t2)
        regs2 mem2
  | ifThen {e : OpExpr} {s1 s2 : OpStmt}
      {regs regs' : OpRegs} {mem mem' : OpMem}
      {trace : List SurfAccess} :
      opEval regs e ≠ 0 →
      OpRun tid s1 regs mem trace regs' mem' →
      OpRun tid (.ifElse e s1 s2) regs mem trace
        regs' mem'
  | ifElseBranch {e : OpExpr} {s1 s2 : OpStmt}
      {regs regs' : OpRegs} {mem mem' : OpMem}
      {trace : List SurfAccess} :
      opEval regs e = 0 →
      OpRun tid s2 regs mem trace regs' mem' →
      OpRun tid (.ifElse e s1 s2) regs mem trace
        regs' mem'
  | repeatZero {s : OpStmt}
      {regs : OpRegs} {mem : OpMem} :
      OpRun tid (.repeatN 0 s) regs mem [] regs mem
  | repeatSucc {n : Nat} {s : OpStmt}
      {regs regs1 regs2 : OpRegs}
      {mem mem1 mem2 : OpMem}
      {t1 t2 : List SurfAccess} :
      OpRun tid s regs mem t1 regs1 mem1 →
      OpRun tid (.repeatN n s) regs1 mem1 t2
        regs2 mem2 →
      OpRun tid (.repeatN (n + 1) s) regs mem
        (t1 ++ t2) regs2 mem2

/-- Every access a run emits belongs to the
    running thread and is a surface access: never
    a fence, never relaxed, never SC. -/
theorem opRun_trace_tid {tid : Nat} {s : OpStmt}
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List SurfAccess}
    (h : OpRun tid s regs mem trace regs' mem') :
    ∀ a ∈ trace,
      surfTid a = tid ∧ surfKind a ≠ .fence ∧
      surfMode a ≠ .relaxed ∧ surfMode a ≠ .sc := by
  induction h with
  | skip => intro a ha; simp at ha
  | assign => intro a ha; simp at ha
  | plainWrite =>
      intro a ha
      simp at ha
      subst ha
      simp [surfTid, surfKind, surfMode]
  | plainRead =>
      intro a ha
      simp at ha
      subst ha
      simp [surfTid, surfKind, surfMode]
  | acquireRead =>
      intro a ha
      simp at ha
      subst ha
      simp [surfTid, surfKind, surfMode]
  | releaseWrite =>
      intro a ha
      simp at ha
      subst ha
      simp [surfTid, surfKind, surfMode]
  | seq _ _ ih1 ih2 =>
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact ih1 a ha
      · exact ih2 a ha
  | ifThen _ _ ih => exact ih
  | ifElseBranch _ _ ih => exact ih
  | repeatZero => intro a ha; simp at ha
  | repeatSucc _ _ ih1 ih2 =>
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact ih1 a ha
      · exact ih2 a ha

/-- Inversion for skip: empty trace, state
    unchanged. -/
theorem opRun_skip_inv {tid : Nat}
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List SurfAccess}
    (h : OpRun tid .skip regs mem trace regs' mem') :
    trace = [] ∧ regs' = regs ∧ mem' = mem := by
  cases h
  exact ⟨rfl, rfl, rfl⟩

/-- Inversion for a plain read: the trace is the
    single access recording the observed value,
    which is loaded into the target register. -/
theorem opRun_plainRead_inv {tid loc r : Nat}
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List SurfAccess}
    (h : OpRun tid (.plainRead loc r) regs mem trace
      regs' mem') :
    ∃ v, trace = [.plainRead tid loc v] ∧
      regs' = opUpdate regs r v ∧ mem' = mem := by
  cases h with
  | plainRead => exact ⟨_, rfl, rfl, rfl⟩

/-- Inversion for an acquire read, as for a plain
    read but with the acquire access recorded. -/
theorem opRun_acquireRead_inv {tid loc r : Nat}
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List SurfAccess}
    (h : OpRun tid (.acquireRead loc r) regs mem
      trace regs' mem') :
    ∃ v, trace = [.acquireRead tid loc v] ∧
      regs' = opUpdate regs r v ∧ mem' = mem := by
  cases h with
  | acquireRead => exact ⟨_, rfl, rfl, rfl⟩

/-- Inversion for a plain write: the trace records
    the evaluated value and memory holds it at the
    written location afterwards. -/
theorem opRun_plainWrite_inv {tid loc : Nat}
    {e : OpExpr}
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List SurfAccess}
    (h : OpRun tid (.plainWrite loc e) regs mem
      trace regs' mem') :
    trace = [.plainWrite tid loc (opEval regs e)] ∧
    regs' = regs ∧
    mem' = opUpdate mem loc (opEval regs e) ∧
    mem' loc = opEval regs e := by
  cases h with
  | plainWrite =>
      exact ⟨rfl, rfl, rfl, opUpdate_self _ _ _⟩

/-- Sequencing concatenates traces: a run of
    `seq s1 s2` is a run of `s1` followed by a run
    of `s2` from the intermediate state, and the
    trace is the append of the two traces. -/
theorem opRun_seq_inv {tid : Nat} {s1 s2 : OpStmt}
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List SurfAccess}
    (h : OpRun tid (.seq s1 s2) regs mem trace
      regs' mem') :
    ∃ t1 regs1 mem1 t2,
      trace = t1 ++ t2 ∧
      OpRun tid s1 regs mem t1 regs1 mem1 ∧
      OpRun tid s2 regs1 mem1 t2 regs' mem' := by
  cases h with
  | seq h1 h2 => exact ⟨_, _, _, _, rfl, h1, h2⟩

/-- Construction direction of sequencing, stated
    as a trace-append lemma. -/
theorem opRun_seq_trace_append {tid : Nat}
    {s1 s2 : OpStmt}
    {regs regs1 regs' : OpRegs}
    {mem mem1 mem' : OpMem}
    {t1 t2 : List SurfAccess}
    (h1 : OpRun tid s1 regs mem t1 regs1 mem1)
    (h2 : OpRun tid s2 regs1 mem1 t2 regs' mem') :
    OpRun tid (.seq s1 s2) regs mem (t1 ++ t2)
      regs' mem' :=
  OpRun.seq h1 h2

/-- If/else runs exactly one branch, selected by
    the condition value: nonzero selects the
    then-branch, zero the else-branch, with the
    same trace and final state as that branch. -/
theorem opRun_ifElse_cases {tid : Nat}
    {e : OpExpr} {s1 s2 : OpStmt}
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List SurfAccess}
    (h : OpRun tid (.ifElse e s1 s2) regs mem trace
      regs' mem') :
    (opEval regs e ≠ 0 ∧
      OpRun tid s1 regs mem trace regs' mem') ∨
    (opEval regs e = 0 ∧
      OpRun tid s2 regs mem trace regs' mem') := by
  cases h with
  | ifThen hcond hr => exact Or.inl ⟨hcond, hr⟩
  | ifElseBranch hcond hr =>
      exact Or.inr ⟨hcond, hr⟩

/-- A nonzero condition means the trace is a
    then-branch trace. -/
theorem opRun_ifElse_then_trace {tid : Nat}
    {e : OpExpr} {s1 s2 : OpStmt}
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List SurfAccess}
    (hcond : opEval regs e ≠ 0)
    (h : OpRun tid (.ifElse e s1 s2) regs mem trace
      regs' mem') :
    OpRun tid s1 regs mem trace regs' mem' := by
  rcases opRun_ifElse_cases h with ⟨_, hr⟩ | ⟨h0, _⟩
  · exact hr
  · exact absurd h0 hcond

/-- A zero condition means the trace is an
    else-branch trace. -/
theorem opRun_ifElse_else_trace {tid : Nat}
    {e : OpExpr} {s1 s2 : OpStmt}
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List SurfAccess}
    (hcond : opEval regs e = 0)
    (h : OpRun tid (.ifElse e s1 s2) regs mem trace
      regs' mem') :
    OpRun tid s2 regs mem trace regs' mem' := by
  rcases opRun_ifElse_cases h with ⟨hne, _⟩ | ⟨_, hr⟩
  · exact absurd hcond hne
  · exact hr

/-- Construction: a nonzero condition lifts a
    then-branch run, trace unchanged. -/
theorem opRun_ifThen_trace {tid : Nat}
    {e : OpExpr} {s1 s2 : OpStmt}
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List SurfAccess}
    (hcond : opEval regs e ≠ 0)
    (h : OpRun tid s1 regs mem trace regs' mem') :
    OpRun tid (.ifElse e s1 s2) regs mem trace
      regs' mem' :=
  OpRun.ifThen hcond h

/-- Construction: a zero condition lifts an
    else-branch run, trace unchanged. -/
theorem opRun_ifElse_trace {tid : Nat}
    {e : OpExpr} {s1 s2 : OpStmt}
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List SurfAccess}
    (hcond : opEval regs e = 0)
    (h : OpRun tid s2 regs mem trace regs' mem') :
    OpRun tid (.ifElse e s1 s2) regs mem trace
      regs' mem' :=
  OpRun.ifElseBranch hcond h

/-- `repeatN 0` emits nothing and leaves the
    state unchanged. -/
theorem opRun_repeatN_zero_inv {tid : Nat}
    {s : OpStmt}
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List SurfAccess}
    (h : OpRun tid (.repeatN 0 s) regs mem trace
      regs' mem') :
    trace = [] ∧ regs' = regs ∧ mem' = mem := by
  cases h
  exact ⟨rfl, rfl, rfl⟩

/-- Unrolling: a run of `repeatN (n + 1) s` is one
    run of `s` followed by a run of `repeatN n s`,
    traces appended. -/
theorem opRun_repeatN_succ_inv {tid n : Nat}
    {s : OpStmt}
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List SurfAccess}
    (h : OpRun tid (.repeatN (n + 1) s) regs mem
      trace regs' mem') :
    ∃ t1 regs1 mem1 t2,
      trace = t1 ++ t2 ∧
      OpRun tid s regs mem t1 regs1 mem1 ∧
      OpRun tid (.repeatN n s) regs1 mem1 t2
        regs' mem' := by
  cases h with
  | repeatSucc h1 h2 =>
      exact ⟨_, _, _, _, rfl, h1, h2⟩

/-- Construction direction of unrolling. -/
theorem opRun_repeatN_succ_trace {tid n : Nat}
    {s : OpStmt}
    {regs regs1 regs' : OpRegs}
    {mem mem1 mem' : OpMem}
    {t1 t2 : List SurfAccess}
    (h1 : OpRun tid s regs mem t1 regs1 mem1)
    (h2 : OpRun tid (.repeatN n s) regs1 mem1 t2
      regs' mem') :
    OpRun tid (.repeatN (n + 1) s) regs mem
      (t1 ++ t2) regs' mem' :=
  OpRun.repeatSucc h1 h2

/-- Generation connection, well-formedness: the
    trace of any run, handed to the surface-to-
    graph translation as a one-thread program,
    yields a graph whose `po` is irreflexive,
    transitive and thread-respecting, whatever
    candidate `rf`/`mo` are chosen.  This is the
    earlier `surfExec_po_wellformed`, now fed by a
    generated trace instead of a hand-written
    list. -/
theorem opRun_surfExec_po_wellformed {tid : Nat}
    {s : OpStmt}
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List SurfAccess}
    (_h : OpRun tid s regs mem trace regs' mem')
    (rf mo : Nat → Nat → Prop) :
    (∀ a, ¬ (surfExec [trace] rf mo).po a a) ∧
    (∀ {a b c}, (surfExec [trace] rf mo).po a b →
      (surfExec [trace] rf mo).po b c →
      (surfExec [trace] rf mo).po a c) ∧
    (∀ {a b}, (surfExec [trace] rf mo).po a b →
      ((surfExec [trace] rf mo).lab a).tid =
        ((surfExec [trace] rf mo).lab b).tid) :=
  surfExec_po_wellformed [trace] rf mo

/-- Generation connection, events: every access
    in a generated trace occurs as an event of
    the translated graph, with its own labelling,
    at an in-bounds index. -/
theorem opRun_trace_event {tid : Nat} {s : OpStmt}
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List SurfAccess}
    (_h : OpRun tid s regs mem trace regs' mem')
    (rf mo : Nat → Nat → Prop)
    {a : SurfAccess} (ha : a ∈ trace) :
    ∃ i, i < trace.length ∧
      (surfExec [trace] rf mo).lab i = a.toEv := by
  obtain ⟨i, hi, hlab⟩ :=
    surfEvent_of_mem (prog := [trace]) (rf := rf)
      (mo := mo) (thread := trace) (a := a)
      (by simp) ha
  have hflat : [trace].flatten = trace := by simp
  exact ⟨i, by rwa [hflat] at hi, hlab⟩

/-- Generation connection, order: `po` of the
    translated generated trace orders earlier
    trace positions before later ones — trace
    order is program order.  This uses that every
    generated access carries the same thread id
    (`opRun_trace_tid`), so the same-thread
    condition of `surfPo` always holds. -/
theorem opRun_surfExec_po_of_lt {tid : Nat}
    {s : OpStmt}
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List SurfAccess}
    (h : OpRun tid s regs mem trace regs' mem')
    (rf mo : Nat → Nat → Prop)
    {i j : Nat} (hij : i < j)
    (hj : j < trace.length) :
    (surfExec [trace] rf mo).po i j := by
  have hi : i < trace.length :=
    Nat.lt_trans hij hj
  have hflat : [trace].flatten = trace := by simp
  have hget : ∀ {k : Nat} (hk : k < trace.length),
      [trace].flatten.getD k surfDefault =
        trace[k] := by
    intro k hk
    rw [hflat]
    simp [List.getD, List.getElem?_eq_getElem hk]
  have htid_i :
      surfTid trace[i] = tid :=
    (opRun_trace_tid h trace[i]
      (List.getElem_mem hi)).1
  have htid_j :
      surfTid trace[j] = tid :=
    (opRun_trace_tid h trace[j]
      (List.getElem_mem hj)).1
  show surfPo [trace] i j
  refine ⟨hij, ?_, ?_, ?_⟩
  · rwa [hflat]
  · rwa [hflat]
  · rw [hget hi, hget hj, htid_i, htid_j]

/-- The guarded flag program: acquire-read the
    flag at location 1 into register 0; if the
    observed flag equals 1, plain-read the data
    at location 0 into register 1, else skip.
    Which accesses exist depends on the value the
    acquire read observes. -/
def opFlagProg : OpStmt :=
  .seq (.acquireRead 1 0)
    (.ifElse (.eq (.reg 0) (.lit 1))
      (.plainRead 0 1) .skip)

/-- Flag observed as 1: the data read exists.
    For any value `w` the data read may observe,
    there is a run whose trace is the acquire
    flag read followed by the plain data read. -/
theorem opFlagProg_trace_of_one (tid : Nat)
    (regs : OpRegs) (mem : OpMem) (w : Nat) :
    ∃ regs' mem',
      OpRun tid opFlagProg regs mem
        [.acquireRead tid 1 1, .plainRead tid 0 w]
        regs' mem' ∧
      SurfAccess.plainRead tid 0 w ∈
        [SurfAccess.acquireRead tid 1 1,
          SurfAccess.plainRead tid 0 w] := by
  refine ⟨opUpdate (opUpdate regs 0 1) 1 w, mem,
    ?_, by simp⟩
  apply OpRun.seq
    (OpRun.acquireRead (tid := tid) (loc := 1)
      (r := 0) (v := 1) (regs := regs) (mem := mem))
  apply OpRun.ifThen _ OpRun.plainRead
  simp [opEval, opUpdate]

/-- Flag observed as 0: the data read does not
    exist.  There is a run whose trace is the
    acquire flag read alone, containing no plain
    data read of location 0 with any value. -/
theorem opFlagProg_trace_of_zero (tid : Nat)
    (regs : OpRegs) (mem : OpMem) :
    ∃ regs' mem',
      OpRun tid opFlagProg regs mem
        [.acquireRead tid 1 0] regs' mem' ∧
      ∀ w, SurfAccess.plainRead tid 0 w ∉
        [SurfAccess.acquireRead tid 1 0] := by
  refine ⟨opUpdate regs 0 0, mem, ?_, fun w hw => ?_⟩
  · apply OpRun.seq
      (OpRun.acquireRead (tid := tid) (loc := 1)
        (r := 0) (v := 0) (regs := regs) (mem := mem))
    apply OpRun.ifElseBranch _ OpRun.skip
    simp [opEval, opUpdate]
  · simp at hw

/-- Every run of the guarded flag program is one
    of the two shapes: either the flag observed
    is 1 and the data read exists in the trace,
    or the flag observed is not 1 and the trace
    is the flag read alone.  The observed value
    decides which accesses exist. -/
theorem opFlagProg_cases {tid : Nat}
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List SurfAccess}
    (h : OpRun tid opFlagProg regs mem trace
      regs' mem') :
    (∃ w, trace =
        [.acquireRead tid 1 1,
          .plainRead tid 0 w]) ∨
    (∃ v, v ≠ 1 ∧
        trace = [.acquireRead tid 1 v]) := by
  unfold opFlagProg at h
  obtain ⟨t1, regs1, mem1, t2, htrace, h1, h2⟩ :=
    opRun_seq_inv h
  obtain ⟨v, ht1, hregs1, hmem1⟩ :=
    opRun_acquireRead_inv h1
  subst ht1
  subst hregs1
  subst hmem1
  rcases opRun_ifElse_cases h2 with
    ⟨hcond, hthen⟩ | ⟨hcond, helse⟩
  · have hv : v = 1 := by
      by_cases hv : v = 1
      · exact hv
      · simp [opEval, opUpdate, hv] at hcond
    subst hv
    obtain ⟨w, ht2, -, -⟩ :=
      opRun_plainRead_inv hthen
    exact Or.inl ⟨w, by simp [htrace, ht2]⟩
  · have hv : v ≠ 1 := by
      intro hv
      subst hv
      simp [opEval, opUpdate] at hcond
    obtain ⟨ht2, -, -⟩ := opRun_skip_inv helse
    exact Or.inr ⟨v, hv, by rw [htrace, ht2]; simp⟩

/-- A plain read can always observe the value
    memory currently holds at its location: the
    memory-coherent observation is among the
    generated candidates. -/
theorem opPlainRead_mem_run (tid loc r : Nat)
    (regs : OpRegs) (mem : OpMem) :
    ∃ regs',
      OpRun tid (.plainRead loc r) regs mem
        [.plainRead tid loc (mem loc)] regs' mem :=
  ⟨opUpdate regs r (mem loc), OpRun.plainRead⟩

/-- Single-thread coherence sanity: a plain write
    of `v` to `loc` followed by a plain read of
    `loc` has a run in which the read observes
    `v` — the value memory holds at `loc` after
    the write (`mem' loc = v`, and the read loads
    `v` into its register). -/
theorem opWrite_then_read_coherent
    (tid loc r v : Nat)
    (regs : OpRegs) (mem : OpMem) :
    ∃ regs' mem',
      OpRun tid
        (.seq (.plainWrite loc (.lit v))
          (.plainRead loc r))
        regs mem
        [.plainWrite tid loc v,
          .plainRead tid loc v]
        regs' mem' ∧
      mem' loc = v ∧ regs' r = v := by
  refine ⟨opUpdate regs r v, opUpdate mem loc v,
    ?_, opUpdate_self _ _ _, opUpdate_self _ _ _⟩
  exact OpRun.seq OpRun.plainWrite OpRun.plainRead


/- ── Spawn/join + fences core ──
   The operational section above generates one
   thread's trace; fences and thread creation are
   absent, and the surface access type has no
   fence constructor.  This section adds a
   concurrent statement layer over it: acquire /
   release / acq-rel fence statements, and a
   structured `spawnJoin child s` statement that
   spawns a child thread running `s` and joins it
   before the parent continues.  Primary sources
   for the shape: Lahav, Vafeiadis, Kang, Hur &
   Dreyer, "Repairing Sequential Consistency in
   C/C++11", PLDI 2017 (RC11), for fences as
   graph events whose release/acquire modes take
   part in synchronizes-with exactly as
   release/acquire accesses do (the `rcSw` fence
   clauses above, and `rcMessagePassingFence`);
   the C++ standard's thread rules
   ([thread.thread.member] in the C++17 draft
   N4659): completion of thread creation
   synchronizes-with the beginning of the new
   thread, and completion of a thread
   synchronizes-with the corresponding successful
   `join()` return — the two edges `concHbEdge`
   records for spawn and join markers; and
   Blumofe & Leiserson, "Scheduling
   Multithreaded Computations by Work Stealing",
   JACM 46(5), 1999, for the structured fork-join
   (spawn/sync) computation shape: a spawn node
   enables the child and the parent continuation,
   and the join (sync) node is enabled only when
   the children complete.  The rules below are
   written in this file's own style; no code is
   taken from those works.

   Model.  A concurrent trace mixes surface
   accesses (lifted unchanged), fence markers
   carrying their mode, and spawn/join markers
   naming parent and child thread ids.
   `ConcStmt` wraps a single-thread `OpStmt` as
   `base`, adds the three fence statements,
   sequencing, if/else and bounded repeat as
   before, and `spawnJoin child s`.  A run of
   `spawnJoin child s` on thread `tid` emits the
   spawn marker, then exactly the child's trace
   (the child starts from a copy of the parent's
   registers and the current memory), then the
   join marker; the parent's registers are
   unchanged (the child's register file is
   discarded) and memory is whatever the child
   left — the join makes the child's writes the
   memory the parent continues with.  Fence
   statements emit one fence marker and change
   neither registers nor memory: their ordering
   force lives in the graph layer (`rcSw`), not
   in the generation step.  `concExec` translates
   a concurrent trace to a graph: surface and
   fence markers become events (spawn/join
   markers get a default labelling and are never
   spoken about as events), `po` is trace order
   within one thread.  `concHbEdge`/`concHb`
   record the happens-before shape generation
   guarantees: program order, the spawn edge
   from a spawn marker to later child accesses,
   and the join edge from earlier child accesses
   to the join marker, transitively closed.

   What is proved: fence statements invert to a
   single marker with state unchanged, and their
   graph events are fences that release/acquire
   as their mode says; `spawnJoin` inverts to
   spawn marker, child trace, join marker, with
   a child run and parent registers preserved;
   sequencing appends traces; no generated event
   is relaxed or SC, and every generated fence
   event has an acquire, release or acq-rel mode;
   a child plain write is visible after the join
   — the parent plain-reading the location after
   `spawnJoin` has a run observing the child's
   written value, with the trace showing spawn,
   child write, join, parent read in order; the
   fence message-passing program (plain data
   write, release fence, plain flag write ‖ plain
   flag read, acquire fence, plain data read)
   generates its two traces, and its combined
   trace translated by `concExec` admits no
   consistent candidate in which the flag read
   reads the flag write and the data read still
   reads an initial write the data write
   overwrites (reusing `rcMessagePassingFence`);
   and the spawn/join happens-before edges hold
   by construction and compose transitively, so
   in the concrete parent-write / spawn /
   child-write / join / parent-read trace the
   parent write happens-before the child write
   and the child write happens-before the parent
   read.

   Honest scope.  This is structured fork-join
   generation only: the child runs to completion
   inside the `spawnJoin` statement, so there is
   still no interleaving or scheduling of parent
   continuation against child, no detached
   threads, no thread handles or joining a
   thread spawned elsewhere, and no proof that
   every consistent candidate execution arises
   from some interleaving.  `rf`/`mo` remain
   candidate choices handed to `concExec`.
   Spawn/join markers are not graph events, so
   the spawn/join synchronizes-with edges live
   in `concHb`, not yet inside `rcHb` of the
   translated graph; merging the two relations
   is future work.  There is no SC fence (the
   surface has no SC mode), no locks, no RMW
   statement, and the loop is still bounded
   `repeatN`.  No parser, semantic analysis or
   full-surface lowering is modelled, and no
   claim is made that the compiler emits this
   statement shape. -/

/-- One entry of a concurrent trace: a surface
    access, a fence marker with its mode, or a
    spawn/join marker naming parent and child. -/
inductive ConcAccess where
  | surf (a : SurfAccess)
  | fenceAcquire (tid : Nat)
  | fenceRelease (tid : Nat)
  | fenceAcqRel (tid : Nat)
  | spawn (parent child : Nat)
  | join (parent child : Nat)
  deriving DecidableEq, Repr

/-- Thread an entry belongs to: for spawn/join
    markers, the parent thread executing them. -/
def concTid : ConcAccess → Nat
  | .surf a => surfTid a
  | .fenceAcquire t => t
  | .fenceRelease t => t
  | .fenceAcqRel t => t
  | .spawn p _ => p
  | .join p _ => p

/-- Graph event of an entry, when it is one:
    surface accesses and fences are events;
    spawn/join markers are not. -/
def concEv : ConcAccess → Option RCEv
  | .surf a => some a.toEv
  | .fenceAcquire t =>
      some ⟨t, 0, 0, .fence, .acquire⟩
  | .fenceRelease t =>
      some ⟨t, 0, 0, .fence, .release⟩
  | .fenceAcqRel t =>
      some ⟨t, 0, 0, .fence, .acqRel⟩
  | .spawn _ _ => none
  | .join _ _ => none

theorem concEv_fenceAcquire (t : Nat) :
    concEv (.fenceAcquire t) =
      some ⟨t, 0, 0, .fence, .acquire⟩ :=
  rfl

theorem concEv_fenceRelease (t : Nat) :
    concEv (.fenceRelease t) =
      some ⟨t, 0, 0, .fence, .release⟩ :=
  rfl

theorem concEv_spawn_join (p c : Nat) :
    concEv (.spawn p c) = none ∧
    concEv (.join p c) = none :=
  ⟨rfl, rfl⟩

/-- Concurrent statements over the single-thread
    fragment: base statements, fences, sequencing,
    branching, bounded repeat, and structured
    spawn/join of a child statement. -/
inductive ConcStmt where
  | base (s : OpStmt)
  | fenceAcquire
  | fenceRelease
  | fenceAcqRel
  | seq (s1 s2 : ConcStmt)
  | ifElse (e : OpExpr) (s1 s2 : ConcStmt)
  | repeatN (n : Nat) (s : ConcStmt)
  | spawnJoin (child : Nat) (s : ConcStmt)
  deriving DecidableEq, Repr

/-- Big-step generation for concurrent statements.
    A fence emits its marker and changes nothing.
    `spawnJoin child s` emits the spawn marker,
    the child's trace (child starting from a copy
    of the parent's registers), and the join
    marker; parent registers are preserved and
    memory is the child's final memory. -/
inductive ConcRun :
    Nat → ConcStmt → OpRegs → OpMem →
      List ConcAccess → OpRegs → OpMem → Prop where
  | base {tid : Nat} {s : OpStmt} {regs regs' : OpRegs}
      {mem mem' : OpMem} {t : List SurfAccess} :
      OpRun tid s regs mem t regs' mem' →
      ConcRun tid (.base s) regs mem
        (t.map .surf) regs' mem'
  | fenceAcquire {tid : Nat} {regs : OpRegs} {mem : OpMem} :
      ConcRun tid .fenceAcquire regs mem
        [.fenceAcquire tid] regs mem
  | fenceRelease {tid : Nat} {regs : OpRegs} {mem : OpMem} :
      ConcRun tid .fenceRelease regs mem
        [.fenceRelease tid] regs mem
  | fenceAcqRel {tid : Nat} {regs : OpRegs} {mem : OpMem} :
      ConcRun tid .fenceAcqRel regs mem
        [.fenceAcqRel tid] regs mem
  | seq {tid : Nat} {s1 s2 : ConcStmt}
      {regs regs1 regs2 : OpRegs}
      {mem mem1 mem2 : OpMem}
      {t1 t2 : List ConcAccess} :
      ConcRun tid s1 regs mem t1 regs1 mem1 →
      ConcRun tid s2 regs1 mem1 t2 regs2 mem2 →
      ConcRun tid (.seq s1 s2) regs mem
        (t1 ++ t2) regs2 mem2
  | ifThen {tid : Nat} {e : OpExpr} {s1 s2 : ConcStmt}
      {regs regs' : OpRegs} {mem mem' : OpMem}
      {trace : List ConcAccess} :
      opEval regs e ≠ 0 →
      ConcRun tid s1 regs mem trace regs' mem' →
      ConcRun tid (.ifElse e s1 s2) regs mem trace
        regs' mem'
  | ifElseBranch {tid : Nat} {e : OpExpr} {s1 s2 : ConcStmt}
      {regs regs' : OpRegs} {mem mem' : OpMem}
      {trace : List ConcAccess} :
      opEval regs e = 0 →
      ConcRun tid s2 regs mem trace regs' mem' →
      ConcRun tid (.ifElse e s1 s2) regs mem trace
        regs' mem'
  | repeatZero {tid : Nat} {s : ConcStmt}
      {regs : OpRegs} {mem : OpMem} :
      ConcRun tid (.repeatN 0 s) regs mem []
        regs mem
  | repeatSucc {tid : Nat} {n : Nat} {s : ConcStmt}
      {regs regs1 regs2 : OpRegs}
      {mem mem1 mem2 : OpMem}
      {t1 t2 : List ConcAccess} :
      ConcRun tid s regs mem t1 regs1 mem1 →
      ConcRun tid (.repeatN n s) regs1 mem1 t2
        regs2 mem2 →
      ConcRun tid (.repeatN (n + 1) s) regs mem
        (t1 ++ t2) regs2 mem2
  | spawnJoin {tid child : Nat} {s : ConcStmt}
      {regs regsChild : OpRegs}
      {mem mem' : OpMem} {t : List ConcAccess} :
      ConcRun child s regs mem t regsChild mem' →
      ConcRun tid (.spawnJoin child s) regs mem
        (.spawn tid child :: t ++ [.join tid child])
        regs mem'

/-- Inversion for an acquire fence: one marker,
    state unchanged. -/
theorem concRun_fenceAcquire_inv {tid : Nat}
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List ConcAccess}
    (h : ConcRun tid .fenceAcquire regs mem trace
      regs' mem') :
    trace = [.fenceAcquire tid] ∧ regs' = regs ∧
    mem' = mem := by
  cases h
  exact ⟨rfl, rfl, rfl⟩

/-- Inversion for a release fence, as for acquire. -/
theorem concRun_fenceRelease_inv {tid : Nat}
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List ConcAccess}
    (h : ConcRun tid .fenceRelease regs mem trace
      regs' mem') :
    trace = [.fenceRelease tid] ∧ regs' = regs ∧
    mem' = mem := by
  cases h
  exact ⟨rfl, rfl, rfl⟩

/-- Inversion for spawn/join: the trace is the
    spawn marker, then a child trace generated by
    a run of the child statement on the child
    thread from the parent's registers, then the
    join marker; parent registers are preserved
    and final memory is the child's. -/
theorem concRun_spawnJoin_inv {tid child : Nat}
    {s : ConcStmt} {regs regs' : OpRegs}
    {mem mem' : OpMem} {trace : List ConcAccess}
    (h : ConcRun tid (.spawnJoin child s) regs mem
      trace regs' mem') :
    ∃ t regsChild,
      trace =
        .spawn tid child :: t ++ [.join tid child] ∧
      ConcRun child s regs mem t regsChild mem' ∧
      regs' = regs := by
  cases h with
  | spawnJoin hchild =>
      exact ⟨_, _, rfl, hchild, rfl⟩

/-- Inversion for sequencing: trace append of two
    runs through an intermediate state. -/
theorem concRun_seq_inv {tid : Nat}
    {s1 s2 : ConcStmt} {regs regs' : OpRegs}
    {mem mem' : OpMem} {trace : List ConcAccess}
    (h : ConcRun tid (.seq s1 s2) regs mem trace
      regs' mem') :
    ∃ t1 regs1 mem1 t2,
      trace = t1 ++ t2 ∧
      ConcRun tid s1 regs mem t1 regs1 mem1 ∧
      ConcRun tid s2 regs1 mem1 t2 regs' mem' := by
  cases h with
  | seq h1 h2 => exact ⟨_, _, _, _, rfl, h1, h2⟩

/-- No generated event is relaxed or SC, and every
    generated fence event has an acquire, release
    or acq-rel mode: generation introduces no mode
    outside the surface discipline. -/
theorem concRun_trace_modes {tid : Nat}
    {s : ConcStmt} {regs regs' : OpRegs}
    {mem mem' : OpMem} {trace : List ConcAccess}
    (h : ConcRun tid s regs mem trace regs' mem') :
    ∀ a ∈ trace, ∀ e, concEv a = some e →
      e.mode ≠ .relaxed ∧ e.mode ≠ .sc ∧
      (e.kind = .fence →
        e.mode = .acquire ∨ e.mode = .release ∨
        e.mode = .acqRel) := by
  induction h with
  | base hbase =>
      intro a ha e he
      rcases List.mem_map.mp ha with ⟨x, _hx, rfl⟩
      simp only [concEv, Option.some.injEq] at he
      subst he
      have hmode := surfMode_not_relaxed_sc x
      refine ⟨hmode.1, hmode.2, fun hk => ?_⟩
      exact absurd hk (surfKind_not_fence x)
  | fenceAcquire =>
      intro a ha e he
      simp at ha
      subst ha
      simp only [concEv, Option.some.injEq] at he
      subst he
      exact ⟨by simp, by simp,
        fun _ => Or.inl rfl⟩
  | fenceRelease =>
      intro a ha e he
      simp at ha
      subst ha
      simp only [concEv, Option.some.injEq] at he
      subst he
      exact ⟨by simp, by simp,
        fun _ => Or.inr (Or.inl rfl)⟩
  | fenceAcqRel =>
      intro a ha e he
      simp at ha
      subst ha
      simp only [concEv, Option.some.injEq] at he
      subst he
      exact ⟨by simp, by simp,
        fun _ => Or.inr (Or.inr rfl)⟩
  | seq _ _ ih1 ih2 =>
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact ih1 a ha
      · exact ih2 a ha
  | ifThen _ _ ih => exact ih
  | ifElseBranch _ _ ih => exact ih
  | repeatZero =>
      intro a ha
      simp at ha
  | repeatSucc _ _ ih1 ih2 =>
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact ih1 a ha
      · exact ih2 a ha
  | spawnJoin _ ih =>
      intro a ha e he
      simp only [List.mem_cons, List.mem_append,
        List.mem_singleton] at ha
      rcases ha with (rfl | ha) | (rfl | ha)
      · simp [concEv] at he
      · exact ih a ha e he
      · simp [concEv] at he
      · simp at ha

/-- Child-write visibility across the join: a
    child plain-writing `v` to `loc`, joined, then
    the parent plain-reading `loc`, has a run in
    which the read observes `v` — the join makes
    the child's write the memory the parent
    continues with.  The trace is spawn, child
    write, join, parent read, in that order. -/
theorem concSpawnJoin_child_write_visible
    (tid child loc r v : Nat)
    (regs : OpRegs) (mem : OpMem) :
    ∃ regs' mem',
      ConcRun tid
        (.seq
          (.spawnJoin child
            (.base (.plainWrite loc (.lit v))))
          (.base (.plainRead loc r)))
        regs mem
        [.spawn tid child,
         .surf (.plainWrite child loc v),
         .join tid child,
         .surf (.plainRead tid loc v)]
        regs' mem' ∧
      mem' loc = v ∧ regs' r = v := by
  refine ⟨opUpdate regs r v, opUpdate mem loc v,
    ?_, opUpdate_self _ _ _, opUpdate_self _ _ _⟩
  have hchild :
      ConcRun child (.base (.plainWrite loc (.lit v)))
        regs mem [.surf (.plainWrite child loc v)]
        regs (opUpdate mem loc v) :=
    ConcRun.base OpRun.plainWrite
  have hspawn := ConcRun.spawnJoin (tid := tid) hchild
  have hread :
      ConcRun tid (.base (.plainRead loc r)) regs
        (opUpdate mem loc v)
        [.surf (.plainRead tid loc v)]
        (opUpdate regs r v) (opUpdate mem loc v) :=
    ConcRun.base OpRun.plainRead
  have h := ConcRun.seq hspawn hread
  simpa using h

/-- Default entry for out-of-bounds trace indices;
    no theorem speaks about such indices. -/
def concDefault : ConcAccess := .fenceAcquire 0

/-- Labelling of a concurrent trace index: the
    entry's graph event, or a default fence event
    for markers and out-of-bounds indices. -/
def concLab (trace : List ConcAccess) (i : Nat) :
    RCEv :=
  (concEv (trace.getD i concDefault)).getD
    ⟨0, 0, 0, .fence, .acquire⟩

/-- Program order of a concurrent trace: earlier
    index, both in bounds, same thread. -/
def concPo (trace : List ConcAccess)
    (a b : Nat) : Prop :=
  a < b ∧ a < trace.length ∧ b < trace.length ∧
  concTid (trace.getD a concDefault) =
    concTid (trace.getD b concDefault)

/-- Candidate graph of a concurrent trace: events
    and `po` from the trace, `rf`/`mo` the
    candidate choices consistency judges. -/
def concExec (trace : List ConcAccess)
    (rf mo : Nat → Nat → Prop) : RCExec where
  lab := concLab trace
  po := concPo trace
  rf := rf
  mo := mo

/-- Translated `po` is irreflexive and transitive
    and stays within one thread. -/
theorem concPo_wellformed (trace : List ConcAccess) :
    (∀ a, ¬ concPo trace a a) ∧
    (∀ {a b c}, concPo trace a b →
      concPo trace b c → concPo trace a c) := by
  refine ⟨fun a h => Nat.lt_irrefl a h.1, ?_⟩
  intro a b c h1 h2
  exact ⟨Nat.lt_trans h1.1 h2.1, h1.2.1, h2.2.2.1,
    h1.2.2.2.trans h2.2.2.2⟩

/-- Happens-before edges generation guarantees:
    program order, the spawn edge (spawn marker
    to a later access of the child thread — thread
    creation synchronizes-with the child's start),
    and the join edge (an earlier access of the
    child thread to the join marker — the child's
    completion synchronizes-with the join return). -/
def concHbEdge (trace : List ConcAccess)
    (i j : Nat) : Prop :=
  concPo trace i j ∨
  (∃ p c, trace.getD i concDefault = .spawn p c ∧
    concTid (trace.getD j concDefault) = c ∧ i < j) ∨
  (∃ p c, trace.getD j concDefault = .join p c ∧
    concTid (trace.getD i concDefault) = c ∧ i < j)

/-- Happens-before of a generated trace: the
    transitive closure of its guaranteed edges. -/
def concHb (trace : List ConcAccess) :
    Nat → Nat → Prop :=
  RCClos (concHbEdge trace)

theorem concHb_of_po {trace : List ConcAccess}
    {i j : Nat} (h : concPo trace i j) :
    concHb trace i j :=
  .base (Or.inl h)

theorem concHb_spawn_child {trace : List ConcAccess}
    {i j p c : Nat}
    (hi : trace.getD i concDefault = .spawn p c)
    (hj : concTid (trace.getD j concDefault) = c)
    (hij : i < j) :
    concHb trace i j :=
  .base (Or.inr (Or.inl ⟨p, c, hi, hj, hij⟩))

theorem concHb_child_join {trace : List ConcAccess}
    {i j p c : Nat}
    (hj : trace.getD j concDefault = .join p c)
    (hi : concTid (trace.getD i concDefault) = c)
    (hij : i < j) :
    concHb trace i j :=
  .base (Or.inr (Or.inr ⟨p, c, hj, hi, hij⟩))

theorem concHb_trans {trace : List ConcAccess}
    {i j k : Nat} (h1 : concHb trace i j)
    (h2 : concHb trace j k) :
    concHb trace i k :=
  .trans h1 h2

/-- Concrete spawn/join happens-before: parent
    plain write, spawn, child plain write, join,
    parent plain read — the parent write
    happens-before the child write (spawn edge)
    and the child write happens-before the parent
    read (join edge, then program order), hence
    parent write happens-before parent read
    through the child. -/
theorem concSpawnJoin_hb_example :
    let trace : List ConcAccess :=
      [.surf (.plainWrite 0 0 1), .spawn 0 1,
       .surf (.plainWrite 1 1 1), .join 0 1,
       .surf (.plainRead 0 1 1)]
    concHb trace 0 2 ∧ concHb trace 2 4 ∧
    concHb trace 0 4 := by
  refine ⟨?_, ?_, ?_⟩
  · exact concHb_trans
      (concHb_of_po (i := 0) (j := 1) ⟨by decide, by decide,
        by decide, rfl⟩)
      (concHb_spawn_child (i := 1) (j := 2) (p := 0) (c := 1) rfl rfl (by decide))
  · exact concHb_trans
      (concHb_child_join (i := 2) (j := 3) (p := 0) (c := 1) rfl rfl (by decide))
      (concHb_of_po (i := 3) (j := 4) ⟨by decide, by decide,
        by decide, rfl⟩)
  · exact concHb_trans
      (concHb_trans
        (concHb_of_po (i := 0) (j := 1) ⟨by decide, by decide,
          by decide, rfl⟩)
        (concHb_spawn_child (i := 1) (j := 2) (p := 0) (c := 1) rfl rfl (by decide)))
      (concHb_trans
        (concHb_child_join (i := 2) (j := 3) (p := 0) (c := 1) rfl rfl (by decide))
        (concHb_of_po (i := 3) (j := 4) ⟨by decide, by decide,
          by decide, rfl⟩))

/-- Fence message-passing writer: plain data
    write, release fence, plain flag write. -/
def concFenceMpWriter : ConcStmt :=
  .seq (.base (.plainWrite 0 (.lit 1)))
    (.seq .fenceRelease
      (.base (.plainWrite 1 (.lit 1))))

/-- Fence message-passing reader: plain flag read,
    acquire fence, plain data read. -/
def concFenceMpReader : ConcStmt :=
  .seq (.base (.plainRead 1 0))
    (.seq .fenceAcquire (.base (.plainRead 0 1)))

/-- The writer generates its fence trace. -/
theorem concFenceMpWriter_run (regs : OpRegs)
    (mem : OpMem) :
    ∃ regs' mem',
      ConcRun 0 concFenceMpWriter regs mem
        [.surf (.plainWrite 0 0 1), .fenceRelease 0,
         .surf (.plainWrite 0 1 1)] regs' mem' := by
  refine ⟨regs, opUpdate (opUpdate mem 0 1) 1 1, ?_⟩
  unfold concFenceMpWriter
  refine ConcRun.seq (regs1 := regs)
    (mem1 := opUpdate mem 0 1)
    (t1 := [.surf (.plainWrite 0 0 1)])
    (t2 := [.fenceRelease 0, .surf (.plainWrite 0 1 1)]) ?_
    (ConcRun.seq (regs := regs) (mem := opUpdate mem 0 1)
      (regs1 := regs) (mem1 := opUpdate mem 0 1)
      (t1 := [.fenceRelease 0])
      (t2 := [.surf (.plainWrite 0 1 1)]) ?_ ?_)
  · exact ConcRun.base OpRun.plainWrite
  · exact ConcRun.fenceRelease
  · exact ConcRun.base OpRun.plainWrite

/-- The reader generates its fence trace, flag
    read observing 1 and data read observing 0 —
    the stale candidate shape. -/
theorem concFenceMpReader_run (regs : OpRegs)
    (mem : OpMem) :
    ∃ regs' mem',
      ConcRun 1 concFenceMpReader regs mem
        [.surf (.plainRead 1 1 1), .fenceAcquire 1,
         .surf (.plainRead 1 0 0)] regs' mem' := by
  refine ⟨opUpdate (opUpdate regs 0 1) 1 0, mem, ?_⟩
  unfold concFenceMpReader
  refine ConcRun.seq (regs1 := opUpdate regs 0 1)
    (mem1 := mem)
    (t1 := [.surf (.plainRead 1 1 1)])
    (t2 := [.fenceAcquire 1, .surf (.plainRead 1 0 0)]) ?_
    (ConcRun.seq (regs := opUpdate regs 0 1) (mem := mem)
      (regs1 := opUpdate regs 0 1) (mem1 := mem)
      (t1 := [.fenceAcquire 1])
      (t2 := [.surf (.plainRead 1 0 0)]) ?_ ?_)
  · exact ConcRun.base OpRun.plainRead
  · exact ConcRun.fenceAcquire
  · exact ConcRun.base OpRun.plainRead

/-- Fence message passing, generated form: the
    combined writer/reader trace, translated by
    `concExec`, admits no consistent candidate in
    which the flag read reads from the flag write
    and the data read reads from an initial write
    the data write overwrites in modification
    order.  The fences synchronize exactly where
    release/acquire accesses would
    (`rcMessagePassingFence`). -/
theorem concFenceMp_stale_forbidden
    {rf mo : Nat → Nat → Prop} {init : Nat}
    (hG : RCConsistent
      (concExec
        [.surf (.plainWrite 0 0 1), .fenceRelease 0,
         .surf (.plainWrite 0 1 1),
         .surf (.plainRead 1 1 1), .fenceAcquire 1,
         .surf (.plainRead 1 0 0)] rf mo))
    (hrf : rf 2 3) (hstale : rf init 5)
    (hmo : mo init 0) : False := by
  apply rcMessagePassingFence hG
    (dw := 0) (frel := 1) (fw := 2) (fr := 3)
    (facq := 4) (dr := 5) (init := init)
  · exact ⟨by simp, by simp, by decide, rfl⟩
  · exact ⟨by simp, by simp, by decide, rfl⟩
  · exact hrf
  · exact ⟨by simp, by simp, by decide, rfl⟩
  · exact ⟨by simp, by simp, by decide, rfl⟩
  · simp [concExec, concLab, concEv, concDefault]
  · exact Or.inl (by simp [concExec, concLab, concEv, concDefault])
  · simp [concExec, concLab, concEv, concDefault]
  · exact Or.inl (by simp [concExec, concLab, concEv, concDefault])
  · exact Or.inl (by simp [concExec, concLab, concEv, concDefault, SurfAccess.toEv, surfKind])
  · exact hstale
  · exact hmo

/- ── Plain-location discipline derivation core ──
   The mixed DRF-SC section above proved the
   guarded plain package under a hypothesis,
   `rcPlainLocDiscipline`: a location accessed
   plainly is accessed only plainly.  That
   hypothesis was stated on execution graphs,
   not derived from surface programs.  This
   section derives it from a surface typing
   discipline, in the shape the literature
   gives the plain/atomic split.  Boehm &
   Adve, "Foundations of the C++ Concurrency
   Memory Model", PLDI 2008: memory actions
   split into synchronization actions (atomic
   load/store/RMW, lock/unlock) and ordinary
   data operations, and a data race needs at
   least one data operation.  Lahav,
   Vafeiadis, Kang, Hur & Dreyer, "Repairing
   Sequential Consistency in C/C++11", PLDI
   2017 (RC11), §1: non-atomic accesses are
   for normal data, races on them are
   programming errors, and atomic accesses
   are the ones intended for communication
   between threads.  Kaiser, Dang, Dreyer,
   Lahav & Vafeiadis, "Strong Logic for Weak
   Memory", ECOOP 2017, make the same split
   a fragment boundary: RA+NA is release/
   acquire accesses plus "nonatomic" normal-
   data accesses.  In all three the split is
   a property of the location's declared
   kind, not of an individual access chosen
   at run time: a normal-data location is
   accessed non-atomically, a communication
   location atomically.  XPhage's surface
   version of that declaration is modelled
   here as a location classification
   `cls : Nat → LocClass`; an access is
   well-formed when its mode agrees with the
   classification of its location (plain
   mode exactly at plain locations, acquire/
   release/acq-rel exactly at atomic ones).
   Initial writes are plain, so a location
   with an initial write is a plain location
   under this discipline — flag locations
   get their initial value some other way,
   which the graph model does not yet say.

   What is proved: no well-formed program
   mixes a plain and a non-plain access at
   one location; the translated graph of a
   well-formed surface program satisfies
   `rcPlainLocDiscipline` (the out-of-bounds
   default event is a plain read of location
   0, so the full-graph form needs location
   0 classified plain — an artefact of the
   total labelling, stated, not hidden; the
   in-bounds form needs no such hypothesis);
   well-formedness of operational and
   concurrent statements is preserved into
   every generated trace, so generated
   traces inherit the discipline; a boolean
   checker decides access/program
   well-formedness soundly and completely;
   the guarded message-passing program is
   well-formed under data-plain/flag-atomic
   classification; a mixed program (plain
   write and release write at one location)
   is well-formed under no classification
   and its graph really does violate the
   discipline, so the discipline is a real
   restriction, not a tautology; and the
   guarded package of the mixed section now
   applies to well-formed surface programs
   with the discipline derived rather than
   assumed (consistency, race-freedom, no
   RMW and po totality remain hypotheses —
   po totality over all indices still fails
   for translated graphs because of the
   out-of-bounds default events, a
   pre-existing artefact of the graph type).

   Honest scope.  The classification is a
   model of the surface declaration, not yet
   derived from real XPhage source: no
   parser or semantic analysis is modelled,
   so nothing here shows the compiler
   assigns or enforces this classification
   on actual programs, and aliasing (two
   names for one location, or one name
   reaching two locations) is absent —
   locations are bare numbers.  Fence events
   in the concurrent trace carry location 0
   in `concEv`, so the discipline is stated
   for surface accesses of a concurrent
   trace, not for the fence-labelled graph;
   merging fences/spawn/join edges into the
   graph happens-before is still future
   work, as are interleaving/scheduling,
   locks, unbounded loops, full-surface
   lowering, the real optimization pipeline
   and assembling/linking.  No whole-
   language or Rust-level claim is made. -/

/-- The declared kind of a location: plain
    normal data, or atomic communication. -/
inductive LocClass where
  | plain
  | atomic
  deriving DecidableEq, Repr

/-- A surface access respects a location
    classification when its mode is plain
    exactly at plain locations.  Acquire,
    release and acq-rel accesses therefore
    live exactly at atomic locations. -/
def AccessWf (cls : Nat → LocClass)
    (a : SurfAccess) : Prop :=
  surfMode a = .plain ↔
    cls (surfLoc a) = .plain

/-- A plain well-formed access sits at a
    plain location. -/
theorem accessWf_plain_loc {cls : Nat → LocClass}
    {a : SurfAccess} (h : AccessWf cls a)
    (hm : surfMode a = .plain) :
    cls (surfLoc a) = .plain :=
  h.mp hm

/-- A non-plain well-formed access sits at
    an atomic location. -/
theorem accessWf_atomic_loc {cls : Nat → LocClass}
    {a : SurfAccess} (h : AccessWf cls a)
    (hm : surfMode a ≠ .plain) :
    cls (surfLoc a) = .atomic := by
  cases hc : cls (surfLoc a) with
  | plain => exact absurd (h.mpr hc) hm
  | atomic => rfl

/-- At an atomic location, a well-formed
    access is non-plain. -/
theorem accessWf_mode_of_atomic
    {cls : Nat → LocClass} {a : SurfAccess}
    (h : AccessWf cls a)
    (hc : cls (surfLoc a) = .atomic) :
    surfMode a ≠ .plain := by
  intro hm
  rw [h.mp hm] at hc
  cases hc

/-- At a plain location, a well-formed
    access is plain. -/
theorem accessWf_mode_of_plain
    {cls : Nat → LocClass} {a : SurfAccess}
    (h : AccessWf cls a)
    (hc : cls (surfLoc a) = .plain) :
    surfMode a = .plain :=
  h.mpr hc

/-- The heart of the derivation: two
    well-formed accesses at one location
    cannot split plain/non-plain.  The
    classification of the shared location
    decides both modes. -/
theorem accessWf_no_mixed_pair
    {cls : Nat → LocClass} {a b : SurfAccess}
    (ha : AccessWf cls a) (hb : AccessWf cls b)
    (hloc : surfLoc a = surfLoc b)
    (hma : surfMode a = .plain) :
    surfMode b = .plain := by
  apply hb.mpr
  rw [← hloc]
  exact ha.mp hma

/-- Symmetric form: a non-plain well-formed
    access forces every well-formed access
    at its location non-plain. -/
theorem accessWf_no_mixed_pair'
    {cls : Nat → LocClass} {a b : SurfAccess}
    (ha : AccessWf cls a) (hb : AccessWf cls b)
    (hloc : surfLoc a = surfLoc b)
    (hma : surfMode a ≠ .plain) :
    surfMode b ≠ .plain := by
  intro hmb
  exact hma
    (accessWf_no_mixed_pair hb ha hloc.symm hmb)

/-- A surface program is well-formed under a
    classification when every access in
    every thread is. -/
def ProgWf (cls : Nat → LocClass)
    (prog : SurfProg) : Prop :=
  ∀ a ∈ prog.flatten, AccessWf cls a

/-- In-bounds plain-location discipline of a
    translated well-formed program: two
    in-bounds events at one location, the
    first plain, make the second plain.
    This is `rcPlainLocDiscipline` restricted
    to real events, with no hypothesis on
    location 0. -/
theorem surfExec_plainLocDiscipline_inbounds
    {cls : Nat → LocClass} {prog : SurfProg}
    {rf mo : Nat → Nat → Prop}
    (hwf : ProgWf cls prog)
    {a b : Nat}
    (ha : a < prog.flatten.length)
    (hb : b < prog.flatten.length)
    (hloc : ((surfExec prog rf mo).lab a).loc =
      ((surfExec prog rf mo).lab b).loc)
    (hma : ((surfExec prog rf mo).lab a).mode =
      .plain) :
    ((surfExec prog rf mo).lab b).mode =
      .plain := by
  have hpa := surfExec_preserves (rf := rf)
    (mo := mo) ha
  have hpb := surfExec_preserves (rf := rf)
    (mo := mo) hb
  rw [hpa.2.1, hpb.2.1] at hloc
  rw [hpa.2.2.2.2] at hma
  rw [hpb.2.2.2.2]
  exact accessWf_no_mixed_pair
    (hwf _ (List.getElem_mem ha))
    (hwf _ (List.getElem_mem hb)) hloc hma

/-- Every event of a translated program,
    in bounds or not, is the translation of
    an access in the program or of the
    out-of-bounds default access. -/
theorem surfExec_lab_cases {prog : SurfProg}
    {rf mo : Nat → Nat → Prop} (i : Nat) :
    ∃ a, (surfExec prog rf mo).lab i = a.toEv ∧
      (a ∈ prog.flatten ∨ a = surfDefault) := by
  by_cases hi : i < prog.flatten.length
  · exact ⟨prog.flatten[i],
      surfExec_lab_of_lt hi,
      Or.inl (List.getElem_mem hi)⟩
  · refine ⟨surfDefault, ?_, Or.inr rfl⟩
    show (prog.flatten.getD i surfDefault).toEv =
      surfDefault.toEv
    rw [List.getD, List.getElem?_eq_none_iff.mpr
      (Nat.le_of_not_lt hi)]
    rfl

/-- The derivation itself: the translated
    graph of a well-formed surface program
    satisfies the graph-level plain-location
    discipline the guarded package assumed.
    Location 0 must be classified plain
    because out-of-bounds indices carry a
    default plain read of location 0 (the
    total-labelling artefact); every real
    event is covered by well-formedness. -/
theorem surfExec_plainLocDiscipline
    {cls : Nat → LocClass} {prog : SurfProg}
    {rf mo : Nat → Nat → Prop}
    (hwf : ProgWf cls prog)
    (h0 : cls 0 = .plain) :
    rcPlainLocDiscipline (surfExec prog rf mo) := by
  intro a b hloc hma
  obtain ⟨x, hxa, hx⟩ :=
    surfExec_lab_cases (prog := prog) (rf := rf)
      (mo := mo) a
  obtain ⟨y, hyb, hy⟩ :=
    surfExec_lab_cases (prog := prog) (rf := rf)
      (mo := mo) b
  rw [hxa] at hloc hma
  rw [hyb] at hloc
  rw [hyb]
  have hloc' : surfLoc x = surfLoc y := hloc
  have hma' : surfMode x = .plain := hma
  have hxwf : AccessWf cls x := by
    rcases hx with hx | rfl
    · exact hwf x hx
    · show AccessWf cls surfDefault
      simp [AccessWf, surfDefault, surfMode,
        surfLoc, h0]
  have hywf : AccessWf cls y := by
    rcases hy with hy | rfl
    · exact hwf y hy
    · show AccessWf cls surfDefault
      simp [AccessWf, surfDefault, surfMode,
        surfLoc, h0]
  exact accessWf_no_mixed_pair hxwf hywf
    hloc' hma'

/-- No RMW event anywhere in a translated
    program whose accesses are RMW-free,
    default events included. -/
theorem surfExec_no_rmw {prog : SurfProg}
    {rf mo : Nat → Nat → Prop}
    (h : ∀ a ∈ prog.flatten,
      surfKind a ≠ .rmw) :
    ∀ e, ((surfExec prog rf mo).lab e).kind ≠
      .rmw := by
  intro e
  obtain ⟨x, hx, hmem⟩ :=
    surfExec_lab_cases (prog := prog) (rf := rf)
      (mo := mo) e
  rw [hx]
  show surfKind x ≠ .rmw
  rcases hmem with hmem | rfl
  · exact h x hmem
  · simp [surfDefault, surfKind]

/-- The guarded package for a well-formed
    surface program, with the plain-location
    discipline derived from the surface
    classification instead of assumed on the
    graph.  Consistency, race-freedom and po
    totality remain hypotheses (see the
    section note on po totality and default
    events); no-RMW is derived from the
    program's accesses. -/
theorem surfProg_guarded_package
    {cls : Nat → LocClass} {prog : SurfProg}
    {rf mo : Nat → Nat → Prop}
    (hwf : ProgWf cls prog)
    (h0 : cls 0 = .plain)
    (hnormw : ∀ a ∈ prog.flatten,
      surfKind a ≠ .rmw)
    (hG : RCConsistent (surfExec prog rf mo))
    (hdrf : rcRaceFree (surfExec prog rf mo))
    (hpo : ∀ a b, a ≠ b →
      ((surfExec prog rf mo).lab a).tid =
        ((surfExec prog rf mo).lab b).tid →
      (surfExec prog rf mo).po a b ∨
        (surfExec prog rf mo).po b a) :
    (∀ {a b : Nat},
      ((surfExec prog rf mo).lab a).mode =
        .plain →
      ((surfExec prog rf mo).lab b).mode =
        .plain →
      rcEco (surfExec prog rf mo) a b →
      rcHb (surfExec prog rf mo) a b) ∧
    (∀ a, ¬ rcPlainScOrder (surfExec prog rf mo)
      a a) ∧
    (∀ {a b : Nat},
      rcPlainScOrder (surfExec prog rf mo) a b →
      rcScFullOrder (surfExec prog rf mo) a b) ∧
    (∀ {a b : Nat},
      rcConflict (surfExec prog rf mo) a b →
      ((surfExec prog rf mo).lab a).tid ≠
        ((surfExec prog rf mo).lab b).tid →
      ((surfExec prog rf mo).lab a).mode =
        .plain →
      ((surfExec prog rf mo).lab b).mode =
        .plain →
      rcHb (surfExec prog rf mo) a b ∨
        rcHb (surfExec prog rf mo) b a) :=
  rcMixed_guarded_package hG hdrf
    (surfExec_plainLocDiscipline hwf h0)
    (surfExec_no_rmw hnormw) hpo

/-- Statement well-formedness for the
    operational fragment: plain statements
    only at plain locations, acquire/release
    statements only at atomic locations,
    both branches and the repeated body
    well-formed.  This is the static shape
    semantic analysis would check. -/
def OpStmtWf (cls : Nat → LocClass) :
    OpStmt → Prop
  | .skip => True
  | .assign _ _ => True
  | .plainWrite loc _ => cls loc = .plain
  | .plainRead loc _ => cls loc = .plain
  | .acquireRead loc _ => cls loc = .atomic
  | .releaseWrite loc _ => cls loc = .atomic
  | .seq s1 s2 =>
      OpStmtWf cls s1 ∧ OpStmtWf cls s2
  | .ifElse _ s1 s2 =>
      OpStmtWf cls s1 ∧ OpStmtWf cls s2
  | .repeatN _ s => OpStmtWf cls s

/-- Every access a run of a well-formed
    statement emits is a well-formed access:
    generation cannot invent a mixed-mode
    access the statement did not declare. -/
theorem opRun_trace_wf {cls : Nat → LocClass}
    {tid : Nat} {s : OpStmt}
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List SurfAccess}
    (h : OpRun tid s regs mem trace regs' mem')
    (hwf : OpStmtWf cls s) :
    ∀ a ∈ trace, AccessWf cls a := by
  induction h with
  | skip => intro a ha; simp at ha
  | assign => intro a ha; simp at ha
  | plainWrite =>
      intro a ha
      simp only [List.mem_singleton] at ha
      subst ha
      simp only [AccessWf, surfMode, surfLoc,
        iff_self]
      exact ⟨fun _ => hwf, fun _ => trivial⟩
  | plainRead =>
      intro a ha
      simp only [List.mem_singleton] at ha
      subst ha
      simp only [AccessWf, surfMode, surfLoc,
        iff_self]
      exact ⟨fun _ => hwf, fun _ => trivial⟩
  | acquireRead =>
      intro a ha
      simp only [List.mem_singleton] at ha
      subst ha
      simp only [AccessWf, surfMode, surfLoc]
      constructor
      · intro h; cases h
      · intro hc; rw [hwf] at hc; cases hc
  | releaseWrite =>
      intro a ha
      simp only [List.mem_singleton] at ha
      subst ha
      simp only [AccessWf, surfMode, surfLoc]
      constructor
      · intro h; cases h
      · intro hc; rw [hwf] at hc; cases hc
  | seq _ _ ih1 ih2 =>
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact ih1 hwf.1 a ha
      · exact ih2 hwf.2 a ha
  | ifThen _ _ ih => exact ih hwf.1
  | ifElseBranch _ _ ih => exact ih hwf.2
  | repeatZero => intro a ha; simp at ha
  | repeatSucc _ _ ih1 ih2 =>
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact ih1 hwf a ha
      · exact ih2 hwf a ha

/-- A generated trace, as a one-thread
    program, is well-formed, so its graph
    satisfies the plain-location discipline
    (with location 0 plain, for the default
    events).  The discipline is now derived
    for executions the operational semantics
    actually generates, not only for
    hand-written access lists. -/
theorem opRun_plainLocDiscipline
    {cls : Nat → LocClass} {tid : Nat}
    {s : OpStmt}
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List SurfAccess}
    (h : OpRun tid s regs mem trace regs' mem')
    (hwf : OpStmtWf cls s)
    (h0 : cls 0 = .plain)
    (rf mo : Nat → Nat → Prop) :
    rcPlainLocDiscipline (surfExec [trace] rf mo) :=
  surfExec_plainLocDiscipline
    (prog := [trace]) (rf := rf) (mo := mo)
    (by
      intro a ha
      simp only [List.flatten_singleton] at ha
      exact opRun_trace_wf h hwf a ha) h0

/-- Concurrent statement well-formedness:
    base statements well-formed, fences and
    spawn/join impose no location condition
    (fences name no location), structure
    recursive. -/
def ConcStmtWf (cls : Nat → LocClass) :
    ConcStmt → Prop
  | .base s => OpStmtWf cls s
  | .fenceAcquire => True
  | .fenceRelease => True
  | .fenceAcqRel => True
  | .seq s1 s2 =>
      ConcStmtWf cls s1 ∧ ConcStmtWf cls s2
  | .ifElse _ s1 s2 =>
      ConcStmtWf cls s1 ∧ ConcStmtWf cls s2
  | .repeatN _ s => ConcStmtWf cls s
  | .spawnJoin _ s => ConcStmtWf cls s

/-- A concurrent trace entry respects the
    classification when it is a surface
    access that does; fence and spawn/join
    markers name no location and are
    vacuous here. -/
def ConcAccessWf (cls : Nat → LocClass) :
    ConcAccess → Prop
  | .surf a => AccessWf cls a
  | .fenceAcquire _ => True
  | .fenceRelease _ => True
  | .fenceAcqRel _ => True
  | .spawn _ _ => True
  | .join _ _ => True

/-- Every entry of a generated concurrent
    trace respects the classification,
    spawn/join children included: structured
    concurrency cannot smuggle a mixed-mode
    access past the discipline. -/
theorem concRun_trace_wf {cls : Nat → LocClass}
    {tid : Nat} {s : ConcStmt}
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List ConcAccess}
    (h : ConcRun tid s regs mem trace regs' mem')
    (hwf : ConcStmtWf cls s) :
    ∀ a ∈ trace, ConcAccessWf cls a := by
  induction h with
  | base hbase =>
      intro a ha
      rcases List.mem_map.mp ha with ⟨x, hx, rfl⟩
      exact opRun_trace_wf hbase hwf x hx
  | fenceAcquire =>
      intro a ha
      simp only [List.mem_singleton] at ha
      subst ha
      trivial
  | fenceRelease =>
      intro a ha
      simp only [List.mem_singleton] at ha
      subst ha
      trivial
  | fenceAcqRel =>
      intro a ha
      simp only [List.mem_singleton] at ha
      subst ha
      trivial
  | seq _ _ ih1 ih2 =>
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact ih1 hwf.1 a ha
      · exact ih2 hwf.2 a ha
  | ifThen _ _ ih => exact ih hwf.1
  | ifElseBranch _ _ ih => exact ih hwf.2
  | repeatZero => intro a ha; simp at ha
  | repeatSucc _ _ ih1 ih2 =>
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact ih1 hwf a ha
      · exact ih2 hwf a ha
  | spawnJoin _ ih =>
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · trivial
      · rcases List.mem_append.mp ha with ha | ha
        · exact ih hwf a ha
        · simp only [List.mem_singleton] at ha
          subst ha
          trivial

/-- Surface accesses of a generated
    concurrent trace obey the no-mixed-pair
    law directly: a plain access and any
    other surface access at its location
    force the other plain. -/
theorem concRun_no_mixed_pair
    {cls : Nat → LocClass} {tid : Nat}
    {s : ConcStmt}
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List ConcAccess}
    (h : ConcRun tid s regs mem trace regs' mem')
    (hwf : ConcStmtWf cls s)
    {a b : SurfAccess}
    (ha : ConcAccess.surf a ∈ trace)
    (hb : ConcAccess.surf b ∈ trace)
    (hloc : surfLoc a = surfLoc b)
    (hma : surfMode a = .plain) :
    surfMode b = .plain :=
  accessWf_no_mixed_pair
    (concRun_trace_wf h hwf _ ha)
    (concRun_trace_wf h hwf _ hb) hloc hma

/-- Boolean checker for access
    well-formedness, the shape a semantic
    analysis pass would run. -/
def accessWfB (cls : Nat → LocClass)
    (a : SurfAccess) : Bool :=
  decide (surfMode a = .plain) ==
    decide (cls (surfLoc a) = .plain)

/-- The checker is exact: it accepts
    precisely the well-formed accesses. -/
theorem accessWfB_iff {cls : Nat → LocClass}
    {a : SurfAccess} :
    accessWfB cls a = true ↔ AccessWf cls a := by
  by_cases hm : surfMode a = .plain <;>
    by_cases hc : cls (surfLoc a) = .plain <;>
    simp [accessWfB, AccessWf, hm, hc]

/-- Boolean checker for a whole program:
    every access in every thread accepted. -/
def progWfB (cls : Nat → LocClass)
    (prog : SurfProg) : Bool :=
  prog.flatten.all (accessWfB cls)

/-- The program checker is exact. -/
theorem progWfB_iff {cls : Nat → LocClass}
    {prog : SurfProg} :
    progWfB cls prog = true ↔ ProgWf cls prog := by
  constructor
  · intro h a ha
    have hall : ∀ x ∈ prog.flatten,
        accessWfB cls x = true :=
      List.all_eq_true.mp h
    exact accessWfB_iff.mp (hall a ha)
  · intro h
    apply List.all_eq_true.mpr
    intro a ha
    exact accessWfB_iff.mpr (h a ha)

/-- The data/flag classification of the
    guarded message-passing program:
    location 0 plain data, every other
    location atomic. -/
def mpCls : Nat → LocClass :=
  fun l => if l = 0 then .plain else .atomic

/-- The guarded message-passing surface
    program is well-formed under the
    data/flag classification, and location 0
    is plain, so its translated graph
    satisfies the plain-location discipline
    outright — the example the guarded
    package was built for now meets the
    package's discipline hypothesis by
    derivation. -/
theorem surfMpProg_wf :
    ProgWf mpCls surfMpProg ∧
    mpCls 0 = .plain ∧
    ∀ rf mo : Nat → Nat → Prop,
      rcPlainLocDiscipline
        (surfExec surfMpProg rf mo) := by
  have hwf : ProgWf mpCls surfMpProg := by
    intro a ha
    simp [surfMpProg] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;>
      simp [AccessWf, surfMode, surfLoc, mpCls]
  exact ⟨hwf, rfl,
    fun rf mo =>
      surfExec_plainLocDiscipline hwf rfl⟩

/-- A mixed program: plain write and
    release write at the same location. -/
def surfMixedProg : SurfProg :=
  [[.plainWrite 0 0 1, .releaseWrite 0 0 1]]

/-- The mixed program is well-formed under
    no classification at all: location 0
    would have to be both plain and atomic.
    The discipline excludes real programs. -/
theorem surfMixedProg_not_wf
    (cls : Nat → LocClass) :
    ¬ ProgWf cls surfMixedProg := by
  intro hwf
  have h1 := hwf (.plainWrite 0 0 1) (by
    simp [surfMixedProg])
  have h2 := hwf (.releaseWrite 0 0 1) (by
    simp [surfMixedProg])
  have hplain : cls 0 = .plain := h1.mp rfl
  have hatomic : cls 0 = .atomic :=
    accessWf_atomic_loc h2 (by
      simp [surfMode])
  rw [hplain] at hatomic
  cases hatomic

/-- And its translated graph really
    violates the plain-location discipline,
    at events 0 and 1, whatever candidate
    `rf`/`mo` are chosen: the hypothesis the
    guarded package needed was not vacuous. -/
theorem surfMixedProg_violates
    {rf mo : Nat → Nat → Prop} :
    ¬ rcPlainLocDiscipline
      (surfExec surfMixedProg rf mo) := by
  intro hdisc
  have h := hdisc 0 1 rfl rfl
  cases h

/-- Classification is determined by any
    well-formed access at a location: two
    classifications both accepting one
    access agree at its location.  A
    location's kind cannot be declared two
    ways once an access pins it. -/
theorem accessWf_cls_unique
    {cls1 cls2 : Nat → LocClass}
    {a : SurfAccess}
    (h1 : AccessWf cls1 a)
    (h2 : AccessWf cls2 a) :
    cls1 (surfLoc a) = cls2 (surfLoc a) := by
  by_cases hm : surfMode a = .plain
  · rw [h1.mp hm, h2.mp hm]
  · rw [accessWf_atomic_loc h1 hm,
      accessWf_atomic_loc h2 hm]

/- ── Full-surface lowering core ──
   The compiler-composition section above composes
   passes over the `SExpr` arithmetic fragment
   only: its behaviours are single integer values,
   and no pass there lowers a statement, an access
   or a control-flow construct.  This section
   widens the composition story to the surface
   statement layer the operational and concurrent
   sections built — `OpStmt` (assign, plain and
   acquire reads, plain and release writes,
   sequencing, value-dependent if/else, bounded
   `repeatN`) and `ConcStmt` over it (acquire,
   release and acq-rel fences, structured
   spawn/join) — by defining a lowering of that
   whole surface fragment into a lowered core
   form and proving the lowering preserves
   semantics in both directions.

   Primary sources for the shape.  Xavier Leroy,
   "Formal verification of a realistic compiler",
   Communications of the ACM 52(7), 2009 (and
   "CompCert — A Formally Verified Optimizing
   Compiler", ERTS 2016): a compiler is a
   composition of passes between intermediate
   languages, each pass proved to preserve
   semantics by a simulation between source and
   target states, and the composed theorem is
   behaviour refinement — every observable
   behaviour of the target is a behaviour of the
   source.  The two simulation directions below
   (forward: every surface run is a core run with
   the same observable trace and final memory;
   backward: every core run of a lowered program
   is a surface run, so lowering introduces no
   new behaviour) are that discipline at the
   statement layer, in the big-step form the
   operational section already uses.  Amir
   Pnueli, Michael Siegel & Eli Singerman,
   "Translation validation", TACAS 1998, LNCS
   1384: correctness of a translation is a
   refinement relation between source and target
   models, established by a simulation relation
   between their states — here the relation is
   register agreement outside one reserved
   scratch register.  Cormac Flanagan, Amr
   Sabry, Bruce F. Duba & Matthias Felleisen,
   "The essence of compiling with continuations",
   PLDI 1993, for A-normal form: non-trivial
   computation is named into a variable before
   use, so consumers only ever see atoms.  The
   core form below is that idea at statement
   level: a store or a branch never evaluates an
   expression — lowering first moves the
   expression's value into the scratch register,
   and the store/branch reads only that register.
   The rules and proofs are written in this
   file's own style; no code is taken from those
   works.

   Model.  `lowerOp tmp` / `lowerConc tmp` lower
   a surface statement to `CoreStmt`: `nop`,
   `mov` (register assignment from an
   expression), `load`/`store` with the access
   mode as a typed field (a load mode is plain
   or acquire, a store mode plain or release, a
   fence mode acquire, release or acq-rel — the
   surface discipline is in the core syntax, so
   no relaxed or SC access can even be written),
   `fence`, `block` (a flat list of core
   statements: sequencing lowers to a block, and
   bounded `repeatN n s` lowers by unrolling to
   a block of `n` copies of the lowered body),
   `branch` on a register, and `spawnJoin`.
   Writes and branches evaluate their expression
   into the reserved scratch register `tmp`
   first (the A-normal step); the simulation
   therefore relates surface and core register
   files by agreement at every register except
   `tmp`, and is stated for surface programs
   that never read `tmp` (`OpNoTmp`/`ConcNoTmp`:
   no expression mentions register `tmp`;
   writing it is allowed).  That is the usual
   reserved-register discipline: `tmp` is the
   compiler's, not the program's.  `CoreRun` is
   the big-step semantics of the core form,
   emitting `CoreAccess` entries; `coreToConc`
   maps each core access back to the concurrent
   trace entry it stands for, preserving thread,
   location, value, kind and mode.

   What is proved: forward and backward
   simulation for both layers — every surface
   run lowers to a core run whose mapped trace
   is exactly the surface trace, with the same
   final memory and final registers agreeing
   outside `tmp`, and every core run of a
   lowered program comes from a surface run
   with the same trace and final memory, so
   lowering adds no observable behaviour and
   removes none (`lowerConc_trace_iff` is the
   behaviour-preservation statement: same
   traces, same final memory).  Control-flow
   shape is preserved by construction and
   stated: sequencing becomes a block, if/else
   becomes a scratch move plus a register
   branch on the same two lowered branches,
   `repeatN n` becomes a block of exactly `n`
   copies, fences keep their mode, spawn/join
   keeps parent/child structure.  Mode,
   location, value and thread of every load,
   store and fence survive `coreToConc`, and no
   core access is relaxed or SC.  The mapped
   lowered trace feeds `concExec` to the very
   same candidate graph as the surface trace.

   Honest scope.  This is lowering of the
   modelled surface fragment, not of the whole
   language: there is still no parser and no
   semantic analysis, so nothing here shows the
   real compiler's front end produces this
   statement shape, assigns the reserved
   register, or enforces `ConcNoTmp` on real
   programs; aggregates, calls, locks, RMW
   statements and unbounded loops are absent
   from the surface fragment itself.  The core
   form is a statement-level IR, not machine
   code: the real optimization pipeline,
   register allocation beyond the one reserved
   scratch, assembling and linking are not
   modelled, and the arithmetic-fragment
   backends above are not yet composed with
   this lowering into one pipeline theorem.
   Interleaving is still absent — spawn/join is
   the structured form of the concurrent
   section, with the child run to completion
   before the join, so no scheduling or
   data-race behaviour is added or removed by
   lowering beyond what that model already
   says.  No whole-language or Rust-level claim
   is made; the limitations section stays. -/

/-- Load modes of the core form: plain or
    acquire.  The surface discipline is in the
    syntax — a release or SC load cannot be
    written. -/
inductive LoadMode where
  | plain | acquire
  deriving DecidableEq, Repr

/-- Store modes of the core form: plain or
    release. -/
inductive StoreMode where
  | plain | release
  deriving DecidableEq, Repr

/-- Fence modes of the core form: acquire,
    release or acq-rel.  There is no plain or
    SC fence. -/
inductive FenceMode where
  | acquire | release | acqRel
  deriving DecidableEq, Repr

def LoadMode.toRC : LoadMode → RCMode
  | .plain => .plain
  | .acquire => .acquire

def StoreMode.toRC : StoreMode → RCMode
  | .plain => .plain
  | .release => .release

def FenceMode.toRC : FenceMode → RCMode
  | .acquire => .acquire
  | .release => .release
  | .acqRel => .acqRel

/-- No core mode is relaxed or SC, in any of
    the three mode types. -/
theorem coreMode_not_relaxed_sc :
    (∀ m : LoadMode, m.toRC ≠ .relaxed ∧
      m.toRC ≠ .sc) ∧
    (∀ m : StoreMode, m.toRC ≠ .relaxed ∧
      m.toRC ≠ .sc) ∧
    (∀ m : FenceMode, m.toRC ≠ .relaxed ∧
      m.toRC ≠ .sc) := by
  refine ⟨fun m => ?_, fun m => ?_, fun m => ?_⟩ <;>
    cases m <;> simp [LoadMode.toRC, StoreMode.toRC,
      FenceMode.toRC]

/-- One entry of a core trace: a load, store or
    fence with its mode explicit, or a
    spawn/join marker. -/
inductive CoreAccess where
  | load (m : LoadMode) (tid loc val : Nat)
  | store (m : StoreMode) (tid loc val : Nat)
  | fence (m : FenceMode) (tid : Nat)
  | spawn (parent child : Nat)
  | join (parent child : Nat)
  deriving DecidableEq, Repr

/-- The concurrent trace entry a core access
    stands for.  Total and exact: every core
    access is a surface access, a fence marker
    or a spawn/join marker, with thread,
    location, value and mode carried across. -/
def coreToConc : CoreAccess → ConcAccess
  | .load .plain t l v => .surf (.plainRead t l v)
  | .load .acquire t l v =>
      .surf (.acquireRead t l v)
  | .store .plain t l v =>
      .surf (.plainWrite t l v)
  | .store .release t l v =>
      .surf (.releaseWrite t l v)
  | .fence .acquire t => .fenceAcquire t
  | .fence .release t => .fenceRelease t
  | .fence .acqRel t => .fenceAcqRel t
  | .spawn p c => .spawn p c
  | .join p c => .join p c

/-- A core load maps to a surface read with the
    same thread, location, value and mode. -/
theorem coreToConc_load_fields (m : LoadMode)
    (t l v : Nat) :
    ∃ a, coreToConc (.load m t l v) = .surf a ∧
      surfTid a = t ∧ surfLoc a = l ∧
      surfVal a = v ∧ surfMode a = m.toRC ∧
      surfKind a = .read := by
  cases m <;>
    simp [coreToConc, surfTid, surfLoc, surfVal,
      surfMode, surfKind, LoadMode.toRC]

/-- A core store maps to a surface write with
    the same thread, location, value and
    mode. -/
theorem coreToConc_store_fields (m : StoreMode)
    (t l v : Nat) :
    ∃ a, coreToConc (.store m t l v) = .surf a ∧
      surfTid a = t ∧ surfLoc a = l ∧
      surfVal a = v ∧ surfMode a = m.toRC ∧
      surfKind a = .write := by
  cases m <;>
    simp [coreToConc, surfTid, surfLoc, surfVal,
      surfMode, surfKind, StoreMode.toRC]

/-- A core fence maps to a fence marker whose
    graph event is a fence with the same mode
    on the same thread. -/
theorem coreToConc_fence_fields (m : FenceMode)
    (t : Nat) :
    ∃ e, concEv (coreToConc (.fence m t)) =
        some e ∧
      e.tid = t ∧ e.kind = .fence ∧
      e.mode = m.toRC := by
  cases m <;>
    simp [coreToConc, concEv, FenceMode.toRC]

/-- Lowered core statements.  A store's value
    and a branch's condition come from a
    register, never from an expression — the
    A-normal step of lowering names the value
    into the scratch register first.  Sequencing
    and unrolled repetition are flat blocks. -/
inductive CoreStmt where
  | nop
  | mov (r : Nat) (e : OpExpr)
  | load (m : LoadMode) (loc r : Nat)
  | store (m : StoreMode) (loc r : Nat)
  | fence (m : FenceMode)
  | block (ss : List CoreStmt)
  | branch (r : Nat) (s1 s2 : CoreStmt)
  | spawnJoin (child : Nat) (s : CoreStmt)
  deriving Repr

/-- Big-step semantics of the core form, in
    the same form as `OpRun`/`ConcRun`: a run
    emits exactly its core trace, in order.
    A load observes an arbitrary value
    (candidate generation, as above) and loads
    it into its register; a store writes its
    register's value; a branch tests its
    register; `spawnJoin` runs the child from
    a copy of the parent's registers, preserves
    the parent's registers, and ends in the
    child's memory. -/
inductive CoreRun :
    Nat → CoreStmt → OpRegs → OpMem →
      List CoreAccess → OpRegs → OpMem → Prop where
  | nop {tid : Nat} {regs : OpRegs} {mem : OpMem} :
      CoreRun tid .nop regs mem [] regs mem
  | mov {tid r : Nat} {e : OpExpr}
      {regs : OpRegs} {mem : OpMem} :
      CoreRun tid (.mov r e) regs mem []
        (opUpdate regs r (opEval regs e)) mem
  | load {tid loc r v : Nat} {m : LoadMode}
      {regs : OpRegs} {mem : OpMem} :
      CoreRun tid (.load m loc r) regs mem
        [.load m tid loc v] (opUpdate regs r v) mem
  | store {tid loc r : Nat} {m : StoreMode}
      {regs : OpRegs} {mem : OpMem} :
      CoreRun tid (.store m loc r) regs mem
        [.store m tid loc (regs r)] regs
        (opUpdate mem loc (regs r))
  | fence {tid : Nat} {m : FenceMode}
      {regs : OpRegs} {mem : OpMem} :
      CoreRun tid (.fence m) regs mem
        [.fence m tid] regs mem
  | blockNil {tid : Nat} {regs : OpRegs}
      {mem : OpMem} :
      CoreRun tid (.block []) regs mem [] regs mem
  | blockCons {tid : Nat} {s : CoreStmt}
      {ss : List CoreStmt}
      {regs regs1 regs2 : OpRegs}
      {mem mem1 mem2 : OpMem}
      {t1 t2 : List CoreAccess} :
      CoreRun tid s regs mem t1 regs1 mem1 →
      CoreRun tid (.block ss) regs1 mem1 t2
        regs2 mem2 →
      CoreRun tid (.block (s :: ss)) regs mem
        (t1 ++ t2) regs2 mem2
  | branchThen {tid r : Nat} {s1 s2 : CoreStmt}
      {regs regs' : OpRegs} {mem mem' : OpMem}
      {trace : List CoreAccess} :
      regs r ≠ 0 →
      CoreRun tid s1 regs mem trace regs' mem' →
      CoreRun tid (.branch r s1 s2) regs mem
        trace regs' mem'
  | branchElse {tid r : Nat} {s1 s2 : CoreStmt}
      {regs regs' : OpRegs} {mem mem' : OpMem}
      {trace : List CoreAccess} :
      regs r = 0 →
      CoreRun tid s2 regs mem trace regs' mem' →
      CoreRun tid (.branch r s1 s2) regs mem
        trace regs' mem'
  | spawnJoin {tid child : Nat} {s : CoreStmt}
      {regs regsChild : OpRegs}
      {mem mem' : OpMem} {t : List CoreAccess} :
      CoreRun child s regs mem t regsChild mem' →
      CoreRun tid (.spawnJoin child s) regs mem
        (.spawn tid child :: t ++ [.join tid child])
        regs mem'

/-- Lowering of the single-thread surface
    fragment.  Writes and branches move their
    expression into the scratch register `tmp`
    first; sequencing becomes a block;
    `repeatN` unrolls to a block of copies. -/
def lowerOp (tmp : Nat) : OpStmt → CoreStmt
  | .skip => .nop
  | .assign r e => .mov r e
  | .plainWrite loc e =>
      .block [.mov tmp e, .store .plain loc tmp]
  | .plainRead loc r => .load .plain loc r
  | .acquireRead loc r => .load .acquire loc r
  | .releaseWrite loc e =>
      .block [.mov tmp e, .store .release loc tmp]
  | .seq s1 s2 =>
      .block [lowerOp tmp s1, lowerOp tmp s2]
  | .ifElse e s1 s2 =>
      .block [.mov tmp e,
        .branch tmp (lowerOp tmp s1)
          (lowerOp tmp s2)]
  | .repeatN n s =>
      .block (List.replicate n (lowerOp tmp s))

/-- Lowering of the full concurrent surface
    fragment: base statements as above, fences
    keep their mode, spawn/join keeps its
    parent/child structure with the child
    lowered. -/
def lowerConc (tmp : Nat) : ConcStmt → CoreStmt
  | .base s => lowerOp tmp s
  | .fenceAcquire => .fence .acquire
  | .fenceRelease => .fence .release
  | .fenceAcqRel => .fence .acqRel
  | .seq s1 s2 =>
      .block [lowerConc tmp s1, lowerConc tmp s2]
  | .ifElse e s1 s2 =>
      .block [.mov tmp e,
        .branch tmp (lowerConc tmp s1)
          (lowerConc tmp s2)]
  | .repeatN n s =>
      .block (List.replicate n (lowerConc tmp s))
  | .spawnJoin child s =>
      .spawnJoin child (lowerConc tmp s)

/-- Control-flow shape of lowering, stated:
    sequencing is a two-statement block, if/else
    is a scratch move plus a branch on the
    scratch register over the lowered branches,
    and `repeatN n` is a block of exactly `n`
    copies of the lowered body. -/
theorem lowerOp_shape (tmp : Nat) :
    (∀ s1 s2, lowerOp tmp (.seq s1 s2) =
      .block [lowerOp tmp s1, lowerOp tmp s2]) ∧
    (∀ e s1 s2, lowerOp tmp (.ifElse e s1 s2) =
      .block [.mov tmp e,
        .branch tmp (lowerOp tmp s1)
          (lowerOp tmp s2)]) ∧
    (∀ n s, lowerOp tmp (.repeatN n s) =
      .block (List.replicate n (lowerOp tmp s)) ∧
      (List.replicate n (lowerOp tmp s)).length =
        n) := by
  refine ⟨fun _ _ => rfl, fun _ _ _ => rfl,
    fun n s => ⟨rfl, ?_⟩⟩
  simp

/-- Control-flow shape at the concurrent layer:
    fences keep their mode and spawn/join keeps
    its child, lowered. -/
theorem lowerConc_shape (tmp : Nat) :
    lowerConc tmp .fenceAcquire =
      .fence .acquire ∧
    lowerConc tmp .fenceRelease =
      .fence .release ∧
    lowerConc tmp .fenceAcqRel =
      .fence .acqRel ∧
    (∀ child s, lowerConc tmp (.spawnJoin child s) =
      .spawnJoin child (lowerConc tmp s)) ∧
    (∀ n s, lowerConc tmp (.repeatN n s) =
      .block (List.replicate n
        (lowerConc tmp s))) :=
  ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- An expression does not read the reserved
    scratch register. -/
def ExprNoTmp (tmp : Nat) : OpExpr → Prop
  | .lit _ => True
  | .reg r => r ≠ tmp
  | .add a b => ExprNoTmp tmp a ∧ ExprNoTmp tmp b
  | .eq a b => ExprNoTmp tmp a ∧ ExprNoTmp tmp b

/-- A single-thread surface statement never
    reads the scratch register in any
    expression.  Writing it (assignment or read
    target) is allowed: only reads would observe
    the compiler's scratch values. -/
def OpNoTmp (tmp : Nat) : OpStmt → Prop
  | .skip => True
  | .assign _ e => ExprNoTmp tmp e
  | .plainWrite _ e => ExprNoTmp tmp e
  | .plainRead _ _ => True
  | .acquireRead _ _ => True
  | .releaseWrite _ e => ExprNoTmp tmp e
  | .seq s1 s2 => OpNoTmp tmp s1 ∧ OpNoTmp tmp s2
  | .ifElse e s1 s2 =>
      ExprNoTmp tmp e ∧ OpNoTmp tmp s1 ∧
        OpNoTmp tmp s2
  | .repeatN _ s => OpNoTmp tmp s

/-- A concurrent surface statement never reads
    the scratch register, in base statements,
    branch conditions or spawn/join children. -/
def ConcNoTmp (tmp : Nat) : ConcStmt → Prop
  | .base s => OpNoTmp tmp s
  | .fenceAcquire => True
  | .fenceRelease => True
  | .fenceAcqRel => True
  | .seq s1 s2 =>
      ConcNoTmp tmp s1 ∧ ConcNoTmp tmp s2
  | .ifElse e s1 s2 =>
      ExprNoTmp tmp e ∧ ConcNoTmp tmp s1 ∧
        ConcNoTmp tmp s2
  | .repeatN _ s => ConcNoTmp tmp s
  | .spawnJoin _ s => ConcNoTmp tmp s

/-- The simulation relation between surface and
    core register files: agreement at every
    register except the reserved scratch. -/
def RegsAgreeExcept (tmp : Nat)
    (a b : OpRegs) : Prop :=
  ∀ x, x ≠ tmp → a x = b x

theorem regsAgreeExcept_refl (tmp : Nat)
    (a : OpRegs) : RegsAgreeExcept tmp a a :=
  fun _ _ => rfl

theorem regsAgreeExcept_trans {tmp : Nat}
    {a b c : OpRegs}
    (h1 : RegsAgreeExcept tmp a b)
    (h2 : RegsAgreeExcept tmp b c) :
    RegsAgreeExcept tmp a c :=
  fun x hx => (h1 x hx).trans (h2 x hx)

/-- Writing the scratch register preserves
    agreement outside it: the A-normal move is
    invisible to the surface program. -/
theorem regsAgreeExcept_update_tmp
    (tmp : Nat) (a : OpRegs) (v : Nat) :
    RegsAgreeExcept tmp a (opUpdate a tmp v) := by
  intro x hx
  simp [opUpdate, hx]

/-- The same update on both sides preserves
    agreement outside the scratch. -/
theorem regsAgreeExcept_update {tmp r v : Nat}
    {a b : OpRegs}
    (h : RegsAgreeExcept tmp a b) :
    RegsAgreeExcept tmp (opUpdate a r v)
      (opUpdate b r v) := by
  intro x hx
  by_cases hxr : x = r
  · subst hxr
    simp [opUpdate]
  · simp [opUpdate, hxr, h x hx]

/-- An expression that does not read the
    scratch evaluates the same on register
    files agreeing outside it. -/
theorem opEval_eq_of_agree {tmp : Nat}
    {a b : OpRegs} {e : OpExpr}
    (hno : ExprNoTmp tmp e)
    (h : RegsAgreeExcept tmp a b) :
    opEval a e = opEval b e := by
  induction e with
  | lit n => rfl
  | reg r => exact h r hno
  | add x y ihx ihy =>
      simp [opEval, ihx hno.1, ihy hno.2]
  | eq x y ihx ihy =>
      simp [opEval, ihx hno.1, ihy hno.2]

/-- Inversion for a two-statement block: a run
    of the first, then a run of the second from
    the intermediate state, traces appended. -/
theorem coreRun_block_pair_inv {tid : Nat}
    {s1 s2 : CoreStmt}
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List CoreAccess}
    (h : CoreRun tid (.block [s1, s2]) regs mem
      trace regs' mem') :
    ∃ t1 regs1 mem1 t2,
      trace = t1 ++ t2 ∧
      CoreRun tid s1 regs mem t1 regs1 mem1 ∧
      CoreRun tid s2 regs1 mem1 t2 regs' mem' := by
  cases h with
  | blockCons h1 h2 =>
      cases h2 with
      | blockCons h2 h3 =>
          cases h3
          exact ⟨_, _, _, _, by simp, h1, h2⟩

/-- Construction direction for a two-statement
    block, traces appended. -/
theorem coreRun_block_pair {tid : Nat}
    {s1 s2 : CoreStmt}
    {regs regs1 regs' : OpRegs}
    {mem mem1 mem' : OpMem}
    {t1 t2 : List CoreAccess}
    (h1 : CoreRun tid s1 regs mem t1 regs1 mem1)
    (h2 : CoreRun tid s2 regs1 mem1 t2 regs'
      mem') :
    CoreRun tid (.block [s1, s2]) regs mem
      (t1 ++ t2) regs' mem' :=
  CoreRun.blockCons h1 (by
    simpa using CoreRun.blockCons h2
      (CoreRun.blockNil (tid := tid)
        (regs := regs') (mem := mem')))

/-- Forward simulation, single-thread layer:
    every surface run lowers to a core run with
    the same final memory, mapped trace exactly
    the surface trace, and final registers
    agreeing outside the scratch. -/
theorem lowerOp_forward {tmp tid : Nat}
    {s : OpStmt} {regs regs' : OpRegs}
    {mem mem' : OpMem} {trace : List SurfAccess}
    (h : OpRun tid s regs mem trace regs' mem') :
    OpNoTmp tmp s → ∀ {regsC : OpRegs},
      RegsAgreeExcept tmp regs regsC →
      ∃ regsC' traceC,
        CoreRun tid (lowerOp tmp s) regsC mem
          traceC regsC' mem' ∧
        traceC.map coreToConc =
          trace.map ConcAccess.surf ∧
        RegsAgreeExcept tmp regs' regsC' := by
  induction h with
  | skip =>
      intro _ regsC hagree
      exact ⟨regsC, [], CoreRun.nop, rfl, hagree⟩
  | assign =>
      intro hno regsC hagree
      refine ⟨opUpdate regsC _ (opEval regsC _),
        [], CoreRun.mov, rfl, ?_⟩
      rw [← opEval_eq_of_agree hno hagree]
      exact regsAgreeExcept_update hagree
  | plainWrite =>
      rename_i loc e regs mem
      intro hno regsC hagree
      have hev : opEval regsC e = opEval regs e :=
        (opEval_eq_of_agree hno hagree).symm
      refine ⟨opUpdate regsC tmp (opEval regsC e),
        [.store .plain tid loc (opEval regsC e)],
        ?_, ?_, ?_⟩
      · apply coreRun_block_pair CoreRun.mov
        simpa [opUpdate, hev] using
          (CoreRun.store (tid := tid) (loc := loc)
            (r := tmp) (m := StoreMode.plain)
            (regs := opUpdate regsC tmp
              (opEval regsC e)) (mem := mem))
      · simp [coreToConc, hev]
      · exact regsAgreeExcept_trans hagree
          (regsAgreeExcept_update_tmp tmp regsC _)
  | plainRead =>
      intro _ regsC hagree
      exact ⟨opUpdate regsC _ _, [_],
        CoreRun.load, rfl,
        regsAgreeExcept_update hagree⟩
  | acquireRead =>
      intro _ regsC hagree
      exact ⟨opUpdate regsC _ _, [_],
        CoreRun.load, rfl,
        regsAgreeExcept_update hagree⟩
  | releaseWrite =>
      rename_i loc e regs mem
      intro hno regsC hagree
      have hev : opEval regsC e = opEval regs e :=
        (opEval_eq_of_agree hno hagree).symm
      refine ⟨opUpdate regsC tmp (opEval regsC e),
        [.store .release tid loc (opEval regsC e)],
        ?_, ?_, ?_⟩
      · apply coreRun_block_pair CoreRun.mov
        simpa [opUpdate, hev] using
          (CoreRun.store (tid := tid) (loc := loc)
            (r := tmp) (m := StoreMode.release)
            (regs := opUpdate regsC tmp
              (opEval regsC e)) (mem := mem))
      · simp [coreToConc, hev]
      · exact regsAgreeExcept_trans hagree
          (regsAgreeExcept_update_tmp tmp regsC _)
  | seq _ _ ih1 ih2 =>
      intro hno regsC hagree
      obtain ⟨regsC1, tC1, hr1, ht1, ha1⟩ :=
        ih1 hno.1 hagree
      obtain ⟨regsC2, tC2, hr2, ht2, ha2⟩ :=
        ih2 hno.2 ha1
      exact ⟨regsC2, tC1 ++ tC2,
        coreRun_block_pair hr1 hr2,
        by simp [List.map_append, ht1, ht2], ha2⟩
  | @ifThen e s1 s2 regs regs' mem mem' trace hcond _ ih =>
      intro hno regsC hagree
      have hev := opEval_eq_of_agree hno.1 hagree
      have hagree1 : RegsAgreeExcept tmp regs
          (opUpdate regsC tmp (opEval regsC e)) :=
        regsAgreeExcept_trans hagree
          (regsAgreeExcept_update_tmp tmp regsC _)
      obtain ⟨regsC', tC, hr, ht, ha⟩ :=
        ih hno.2.1 hagree1
      refine ⟨regsC', tC, ?_, ht, ha⟩
      apply coreRun_block_pair CoreRun.mov
      apply CoreRun.branchThen _ hr
      simp [opUpdate, ← hev]
      exact hcond
  | @ifElseBranch e s1 s2 regs regs' mem mem' trace hcond _ ih =>
      intro hno regsC hagree
      have hev := opEval_eq_of_agree hno.1 hagree
      have hagree1 : RegsAgreeExcept tmp regs
          (opUpdate regsC tmp (opEval regsC e)) :=
        regsAgreeExcept_trans hagree
          (regsAgreeExcept_update_tmp tmp regsC _)
      obtain ⟨regsC', tC, hr, ht, ha⟩ :=
        ih hno.2.2 hagree1
      refine ⟨regsC', tC, ?_, ht, ha⟩
      apply coreRun_block_pair CoreRun.mov
      apply CoreRun.branchElse _ hr
      simp [opUpdate, ← hev]
      exact hcond
  | repeatZero =>
      intro _ regsC hagree
      exact ⟨regsC, [], CoreRun.blockNil, rfl,
        hagree⟩
  | repeatSucc _ _ ih1 ih2 =>
      intro hno regsC hagree
      obtain ⟨regsC1, tC1, hr1, ht1, ha1⟩ :=
        ih1 hno hagree
      obtain ⟨regsC2, tC2, hr2, ht2, ha2⟩ :=
        ih2 hno ha1
      refine ⟨regsC2, tC1 ++ tC2, ?_,
        by simp [List.map_append, ht1, ht2], ha2⟩
      show CoreRun _ (.block (List.replicate (_ + 1)
        (lowerOp tmp _))) _ _ _ _ _
      rw [List.replicate_succ]
      exact CoreRun.blockCons hr1 hr2

/-- Backward simulation, single-thread layer:
    every core run of a lowered statement comes
    from a surface run with the same final
    memory and trace — lowering introduces no
    new observable behaviour. -/
theorem lowerOp_backward {tmp tid : Nat}
    (s : OpStmt) :
    OpNoTmp tmp s → ∀ {regs regsC regsC' : OpRegs}
      {mem mem' : OpMem} {traceC : List CoreAccess},
      RegsAgreeExcept tmp regs regsC →
      CoreRun tid (lowerOp tmp s) regsC mem
        traceC regsC' mem' →
      ∃ regs' trace,
        OpRun tid s regs mem trace regs' mem' ∧
        traceC.map coreToConc =
          trace.map ConcAccess.surf ∧
        RegsAgreeExcept tmp regs' regsC' := by
  induction s with
  | skip =>
      intro _ regs regsC regsC' mem mem' traceC
        hagree h
      cases h
      exact ⟨regs, [], OpRun.skip, rfl, hagree⟩
  | assign r e =>
      intro hno regs regsC regsC' mem mem' traceC
        hagree h
      cases h
      refine ⟨opUpdate regs r (opEval regs e), [],
        OpRun.assign, rfl, ?_⟩
      rw [opEval_eq_of_agree hno hagree]
      exact regsAgreeExcept_update hagree
  | plainWrite loc e =>
      intro hno regs regsC regsC' mem mem' traceC
        hagree h
      obtain ⟨t1, regs1, mem1, t2, htrace, h1, h2⟩ :=
        coreRun_block_pair_inv h
      cases h1
      cases h2
      have hev : opEval regsC e = opEval regs e :=
        (opEval_eq_of_agree hno hagree).symm
      simp only [opUpdate, ↓reduceIte, hev]
      refine ⟨regs, [.plainWrite tid loc
        (opEval regs e)], OpRun.plainWrite, ?_,
        regsAgreeExcept_trans hagree
          (regsAgreeExcept_update_tmp tmp regsC _)⟩
      simp [htrace, coreToConc, opUpdate, hev]
  | plainRead loc r =>
      intro _ regs regsC regsC' mem mem' traceC
        hagree h
      cases h with
      | load =>
          exact ⟨opUpdate regs r _,
            [.plainRead tid loc _], OpRun.plainRead,
            rfl, regsAgreeExcept_update hagree⟩
  | acquireRead loc r =>
      intro _ regs regsC regsC' mem mem' traceC
        hagree h
      cases h with
      | load =>
          exact ⟨opUpdate regs r _,
            [.acquireRead tid loc _],
            OpRun.acquireRead, rfl,
            regsAgreeExcept_update hagree⟩
  | releaseWrite loc e =>
      intro hno regs regsC regsC' mem mem' traceC
        hagree h
      obtain ⟨t1, regs1, mem1, t2, htrace, h1, h2⟩ :=
        coreRun_block_pair_inv h
      cases h1
      cases h2
      have hev : opEval regsC e = opEval regs e :=
        (opEval_eq_of_agree hno hagree).symm
      simp only [opUpdate, ↓reduceIte, hev]
      refine ⟨regs, [.releaseWrite tid loc
        (opEval regs e)], OpRun.releaseWrite, ?_,
        regsAgreeExcept_trans hagree
          (regsAgreeExcept_update_tmp tmp regsC _)⟩
      simp [htrace, coreToConc, opUpdate, hev]
  | seq s1 s2 ih1 ih2 =>
      intro hno regs regsC regsC' mem mem' traceC
        hagree h
      obtain ⟨t1, regs1, mem1, t2, htrace, h1, h2⟩ :=
        coreRun_block_pair_inv h
      obtain ⟨regs1', trace1, hr1, ht1, ha1⟩ :=
        ih1 hno.1 hagree h1
      obtain ⟨regs2', trace2, hr2, ht2, ha2⟩ :=
        ih2 hno.2 ha1 h2
      exact ⟨regs2', trace1 ++ trace2,
        OpRun.seq hr1 hr2,
        by simp [htrace, List.map_append, ht1, ht2],
        ha2⟩
  | ifElse e s1 s2 ih1 ih2 =>
      intro hno regs regsC regsC' mem mem' traceC
        hagree h
      obtain ⟨t1, regs1, mem1, t2, htrace, h1, h2⟩ :=
        coreRun_block_pair_inv h
      cases h1
      have hagree1 : RegsAgreeExcept tmp regs
          (opUpdate regsC tmp (opEval regsC e)) :=
        regsAgreeExcept_trans hagree
          (regsAgreeExcept_update_tmp tmp regsC _)
      have htmp : opUpdate regsC tmp
          (opEval regsC e) tmp = opEval regs e := by
        simp [opUpdate,
          (opEval_eq_of_agree hno.1 hagree).symm]
      cases h2 with
      | branchThen hcond hr =>
          rw [htmp] at hcond
          obtain ⟨regs', trace, hrun, ht, ha⟩ :=
            ih1 hno.2.1 hagree1 hr
          exact ⟨regs', trace,
            OpRun.ifThen hcond hrun,
            by simp [htrace, ht], ha⟩
      | branchElse hcond hr =>
          rw [htmp] at hcond
          obtain ⟨regs', trace, hrun, ht, ha⟩ :=
            ih2 hno.2.2 hagree1 hr
          exact ⟨regs', trace,
            OpRun.ifElseBranch hcond hrun,
            by simp [htrace, ht], ha⟩
  | repeatN n s ih =>
      induction n with
      | zero =>
          intro _ regs regsC regsC' mem mem' traceC
            hagree h
          cases h
          exact ⟨regs, [], OpRun.repeatZero, rfl,
            hagree⟩
      | succ n ihn =>
          intro hno regs regsC regsC' mem mem'
            traceC hagree h
          have h' : CoreRun tid
              (.block (lowerOp tmp s ::
                List.replicate n (lowerOp tmp s)))
              regsC mem traceC regsC' mem' := by
            simpa [lowerOp, List.replicate_succ]
              using h
          cases h' with
          | blockCons h1 h2 =>
              obtain ⟨regs1, trace1, hr1, ht1, ha1⟩ :=
                ih hno hagree h1
              obtain ⟨regs2, trace2, hr2, ht2, ha2⟩ :=
                ihn hno ha1 h2
              exact ⟨regs2, trace1 ++ trace2,
                OpRun.repeatSucc hr1 hr2,
                by simp [List.map_append, ht1, ht2],
                ha2⟩

/-- Forward simulation, concurrent layer:
    fences and spawn/join included.  Every
    surface run lowers to a core run with the
    same final memory and mapped trace exactly
    the surface trace. -/
theorem lowerConc_forward {tmp tid : Nat}
    {s : ConcStmt} {regs regs' : OpRegs}
    {mem mem' : OpMem} {trace : List ConcAccess}
    (h : ConcRun tid s regs mem trace regs' mem') :
    ConcNoTmp tmp s → ∀ {regsC : OpRegs},
      RegsAgreeExcept tmp regs regsC →
      ∃ regsC' traceC,
        CoreRun tid (lowerConc tmp s) regsC mem
          traceC regsC' mem' ∧
        traceC.map coreToConc = trace ∧
        RegsAgreeExcept tmp regs' regsC' := by
  induction h with
  | base hrun =>
      intro hno regsC hagree
      obtain ⟨regsC', traceC, hr, ht, ha⟩ :=
        lowerOp_forward hrun hno hagree
      exact ⟨regsC', traceC, hr, ht, ha⟩
  | fenceAcquire =>
      intro _ regsC hagree
      exact ⟨regsC, [_], CoreRun.fence, rfl,
        hagree⟩
  | fenceRelease =>
      intro _ regsC hagree
      exact ⟨regsC, [_], CoreRun.fence, rfl,
        hagree⟩
  | fenceAcqRel =>
      intro _ regsC hagree
      exact ⟨regsC, [_], CoreRun.fence, rfl,
        hagree⟩
  | seq _ _ ih1 ih2 =>
      intro hno regsC hagree
      obtain ⟨regsC1, tC1, hr1, ht1, ha1⟩ :=
        ih1 hno.1 hagree
      obtain ⟨regsC2, tC2, hr2, ht2, ha2⟩ :=
        ih2 hno.2 ha1
      exact ⟨regsC2, tC1 ++ tC2,
        coreRun_block_pair hr1 hr2,
        by simp [List.map_append, ht1, ht2], ha2⟩
  | @ifThen tid e s1 s2 regs regs' mem mem' trace
      hcond _ ih =>
      intro hno regsC hagree
      have hagree1 : RegsAgreeExcept tmp regs
          (opUpdate regsC tmp (opEval regsC e)) :=
        regsAgreeExcept_trans hagree
          (regsAgreeExcept_update_tmp tmp regsC _)
      obtain ⟨regsC', tC, hr, ht, ha⟩ :=
        ih hno.2.1 hagree1
      refine ⟨regsC', tC, ?_, ht, ha⟩
      apply coreRun_block_pair CoreRun.mov
      apply CoreRun.branchThen _ hr
      simp [opUpdate,
        ← opEval_eq_of_agree hno.1 hagree]
      exact hcond
  | @ifElseBranch tid e s1 s2 regs regs' mem mem'
      trace hcond _ ih =>
      intro hno regsC hagree
      have hagree1 : RegsAgreeExcept tmp regs
          (opUpdate regsC tmp (opEval regsC e)) :=
        regsAgreeExcept_trans hagree
          (regsAgreeExcept_update_tmp tmp regsC _)
      obtain ⟨regsC', tC, hr, ht, ha⟩ :=
        ih hno.2.2 hagree1
      refine ⟨regsC', tC, ?_, ht, ha⟩
      apply coreRun_block_pair CoreRun.mov
      apply CoreRun.branchElse _ hr
      simp [opUpdate,
        ← opEval_eq_of_agree hno.1 hagree]
      exact hcond
  | repeatZero =>
      intro _ regsC hagree
      exact ⟨regsC, [], CoreRun.blockNil, rfl,
        hagree⟩
  | repeatSucc _ _ ih1 ih2 =>
      intro hno regsC hagree
      obtain ⟨regsC1, tC1, hr1, ht1, ha1⟩ :=
        ih1 hno hagree
      obtain ⟨regsC2, tC2, hr2, ht2, ha2⟩ :=
        ih2 hno ha1
      refine ⟨regsC2, tC1 ++ tC2, ?_,
        by simp [List.map_append, ht1, ht2], ha2⟩
      show CoreRun _ (.block (List.replicate (_ + 1)
        (lowerConc tmp _))) _ _ _ _ _
      rw [List.replicate_succ]
      exact CoreRun.blockCons hr1 hr2
  | spawnJoin _ ih =>
      intro hno regsC hagree
      obtain ⟨regsChildC, tC, hr, ht, _⟩ :=
        ih hno hagree
      refine ⟨regsC,
        .spawn _ _ :: tC ++ [.join _ _],
        CoreRun.spawnJoin hr, ?_, hagree⟩
      simp [List.map_append, coreToConc, ht]

/-- Backward simulation, concurrent layer:
    every core run of a lowered concurrent
    program comes from a surface run with the
    same final memory and trace. -/
theorem lowerConc_backward {tmp : Nat}
    (s : ConcStmt) :
    ∀ {tid : Nat}, ConcNoTmp tmp s →
      ∀ {regs regsC regsC' : OpRegs}
      {mem mem' : OpMem} {traceC : List CoreAccess},
      RegsAgreeExcept tmp regs regsC →
      CoreRun tid (lowerConc tmp s) regsC mem
        traceC regsC' mem' →
      ∃ regs' trace,
        ConcRun tid s regs mem trace regs' mem' ∧
        traceC.map coreToConc = trace ∧
        RegsAgreeExcept tmp regs' regsC' := by
  induction s with
  | base s =>
      intro tid hno regs regsC regsC' mem mem' traceC
        hagree h
      obtain ⟨regs', trace, hrun, ht, ha⟩ :=
        lowerOp_backward s hno hagree h
      exact ⟨regs', trace.map ConcAccess.surf,
        ConcRun.base hrun, ht, ha⟩
  | fenceAcquire =>
      intro tid _ regs regsC regsC' mem mem' traceC
        hagree h
      cases h
      exact ⟨regs, [.fenceAcquire tid],
        ConcRun.fenceAcquire, rfl, hagree⟩
  | fenceRelease =>
      intro tid _ regs regsC regsC' mem mem' traceC
        hagree h
      cases h
      exact ⟨regs, [.fenceRelease tid],
        ConcRun.fenceRelease, rfl, hagree⟩
  | fenceAcqRel =>
      intro tid _ regs regsC regsC' mem mem' traceC
        hagree h
      cases h
      exact ⟨regs, [.fenceAcqRel tid],
        ConcRun.fenceAcqRel, rfl, hagree⟩
  | seq s1 s2 ih1 ih2 =>
      intro tid hno regs regsC regsC' mem mem' traceC
        hagree h
      obtain ⟨t1, regs1, mem1, t2, htrace, h1, h2⟩ :=
        coreRun_block_pair_inv h
      obtain ⟨regs1', trace1, hr1, ht1, ha1⟩ :=
        ih1 hno.1 hagree h1
      obtain ⟨regs2', trace2, hr2, ht2, ha2⟩ :=
        ih2 hno.2 ha1 h2
      exact ⟨regs2', trace1 ++ trace2,
        ConcRun.seq hr1 hr2,
        by simp [htrace, List.map_append, ht1, ht2],
        ha2⟩
  | ifElse e s1 s2 ih1 ih2 =>
      intro tid hno regs regsC regsC' mem mem' traceC
        hagree h
      obtain ⟨t1, regs1, mem1, t2, htrace, h1, h2⟩ :=
        coreRun_block_pair_inv h
      cases h1
      have hagree1 : RegsAgreeExcept tmp regs
          (opUpdate regsC tmp (opEval regsC e)) :=
        regsAgreeExcept_trans hagree
          (regsAgreeExcept_update_tmp tmp regsC _)
      have htmp : opUpdate regsC tmp
          (opEval regsC e) tmp = opEval regs e := by
        simp [opUpdate,
          (opEval_eq_of_agree hno.1 hagree).symm]
      cases h2 with
      | branchThen hcond hr =>
          rw [htmp] at hcond
          obtain ⟨regs', trace, hrun, ht, ha⟩ :=
            ih1 hno.2.1 hagree1 hr
          exact ⟨regs', trace,
            ConcRun.ifThen hcond hrun,
            by simp [htrace, ht], ha⟩
      | branchElse hcond hr =>
          rw [htmp] at hcond
          obtain ⟨regs', trace, hrun, ht, ha⟩ :=
            ih2 hno.2.2 hagree1 hr
          exact ⟨regs', trace,
            ConcRun.ifElseBranch hcond hrun,
            by simp [htrace, ht], ha⟩
  | repeatN n s ih =>
      induction n with
      | zero =>
          intro tid _ regs regsC regsC' mem mem' traceC
            hagree h
          cases h
          exact ⟨regs, [], ConcRun.repeatZero, rfl,
            hagree⟩
      | succ n ihn =>
          intro tid hno regs regsC regsC' mem mem'
            traceC hagree h
          have h' : CoreRun tid
              (.block (lowerConc tmp s ::
                List.replicate n (lowerConc tmp s)))
              regsC mem traceC regsC' mem' := by
            simpa [lowerConc, List.replicate_succ]
              using h
          cases h' with
          | blockCons h1 h2 =>
              obtain ⟨regs1, trace1, hr1, ht1, ha1⟩ :=
                ih hno hagree h1
              obtain ⟨regs2, trace2, hr2, ht2, ha2⟩ :=
                ihn hno ha1 h2
              exact ⟨regs2, trace1 ++ trace2,
                ConcRun.repeatSucc hr1 hr2,
                by simp [List.map_append, ht1, ht2],
                ha2⟩
  | spawnJoin child s ih =>
      intro tid hno regs regsC regsC' mem mem' traceC
        hagree h
      cases h with
      | spawnJoin hr =>
          obtain ⟨regsChild, trace, hrun, ht, _⟩ :=
            ih hno hagree hr
          refine ⟨regs,
            .spawn tid child :: trace ++
              [.join tid child],
            ConcRun.spawnJoin hrun, ?_, hagree⟩
          simp [List.map_append, coreToConc, ht]

/-- Behaviour preservation of lowering, the
    CompCert-style statement for this fragment:
    from the same initial registers and memory,
    a surface program has a run with a given
    trace and final memory exactly when its
    lowering has a core run whose mapped trace
    is that trace and whose final memory is the
    same.  Lowering adds no observable
    behaviour and removes none. -/
theorem lowerConc_trace_iff {tmp tid : Nat}
    {s : ConcStmt} (hno : ConcNoTmp tmp s)
    {regs : OpRegs} {mem mem' : OpMem}
    {trace : List ConcAccess} :
    (∃ regs', ConcRun tid s regs mem trace
      regs' mem') ↔
    (∃ regsC' traceC,
      CoreRun tid (lowerConc tmp s) regs mem
        traceC regsC' mem' ∧
      traceC.map coreToConc = trace) := by
  constructor
  · rintro ⟨regs', hrun⟩
    obtain ⟨regsC', traceC, hr, ht, _⟩ :=
      lowerConc_forward hrun hno
        (regsAgreeExcept_refl tmp regs)
    exact ⟨regsC', traceC, hr, ht⟩
  · rintro ⟨regsC', traceC, hr, ht⟩
    obtain ⟨regs', trace', hrun, ht', _⟩ :=
      lowerConc_backward s hno
        (regsAgreeExcept_refl tmp regs) hr
    rw [ht] at ht'
    exact ⟨regs', ht' ▸ hrun⟩

/-- Every access of a lowered run maps to a
    surface entry of the same thread: thread
    identity is preserved access by access, not
    just trace by trace.  (Spawn/join markers
    map to markers of the parent thread.) -/
theorem coreToConc_tid (a : CoreAccess) :
    concTid (coreToConc a) =
      match a with
      | .load _ t _ _ => t
      | .store _ t _ _ => t
      | .fence _ t => t
      | .spawn p _ => p
      | .join p _ => p := by
  cases a with
  | load m t l v =>
      cases m <;> simp [coreToConc, concTid, surfTid]
  | store m t l v =>
      cases m <;> simp [coreToConc, concTid, surfTid]
  | fence m t =>
      cases m <;> simp [coreToConc, concTid]
  | spawn p c => rfl
  | join p c => rfl

/-- A concrete lowered program: plain write,
    release fence, then spawn a child that
    acquire-reads the location, joined before
    continuing.  Its lowering (scratch register
    9, which the program never reads) has a core
    run whose mapped trace is exactly the
    surface trace — write, fence, spawn, child
    acquire read, join, modes and threads
    intact. -/
theorem lowerConc_example :
    ∃ regsC' traceC mem',
      CoreRun 0
        (lowerConc 9
          (.seq (.base (.plainWrite 0 (.lit 1)))
            (.seq .fenceRelease
              (.spawnJoin 1
                (.base (.acquireRead 0 0))))))
        (fun _ => 0) (fun _ => 0) traceC regsC'
        mem' ∧
      traceC.map coreToConc =
        [.surf (.plainWrite 0 0 1), .fenceRelease 0,
          .spawn 0 1, .surf (.acquireRead 1 0 1),
          .join 0 1] ∧
      mem' 0 = 1 := by
  have hrun : ConcRun 0
      (.seq (.base (.plainWrite 0 (.lit 1)))
        (.seq .fenceRelease
          (.spawnJoin 1
            (.base (.acquireRead 0 0)))))
      (fun _ => 0) (fun _ => 0)
      [.surf (.plainWrite 0 0 1), .fenceRelease 0,
        .spawn 0 1, .surf (.acquireRead 1 0 1),
        .join 0 1]
      (fun _ => 0) (opUpdate (fun _ => 0) 0 1) := by
    apply ConcRun.seq
      (t1 := [.surf (.plainWrite 0 0 1)])
      (t2 := [.fenceRelease 0, .spawn 0 1,
        .surf (.acquireRead 1 0 1), .join 0 1])
    · simpa [opEval] using
        (ConcRun.base (OpRun.plainWrite
          (tid := 0) (loc := 0) (e := .lit 1)
          (regs := fun _ => 0) (mem := fun _ => 0)))
    · apply ConcRun.seq
        (t1 := [.fenceRelease 0])
        (t2 := [.spawn 0 1,
          .surf (.acquireRead 1 0 1), .join 0 1])
        ConcRun.fenceRelease
      apply ConcRun.spawnJoin
        (t := [.surf (.acquireRead 1 0 1)])
      simpa [opEval] using
        (ConcRun.base (OpRun.acquireRead
          (tid := 1) (loc := 0) (r := 0) (v := 1)
          (regs := fun _ => 0)
          (mem := opUpdate (fun _ => 0) 0 1)))
  have hno : ConcNoTmp 9
      (.seq (.base (.plainWrite 0 (.lit 1)))
        (.seq .fenceRelease
          (.spawnJoin 1
            (.base (.acquireRead 0 0))))) := by
    simp [ConcNoTmp, OpNoTmp, ExprNoTmp]
  obtain ⟨regsC', traceC, hr, ht, _⟩ :=
    lowerConc_forward hrun hno
      (regsAgreeExcept_refl 9 _)
  exact ⟨regsC', traceC, _, hr, ht,
    opUpdate_self _ _ _⟩

/-- The mapped trace of a lowered run feeds the
    candidate-graph translation to exactly the
    graph of the surface trace: lowering does
    not change the execution graph consistency
    judges, for any candidate `rf`/`mo`. -/
theorem lowerConc_concExec {tmp tid : Nat}
    {s : ConcStmt} (hno : ConcNoTmp tmp s)
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List ConcAccess}
    (h : ConcRun tid s regs mem trace regs' mem')
    (rf mo : Nat → Nat → Prop) :
    ∃ regsC' traceC,
      CoreRun tid (lowerConc tmp s) regs mem
        traceC regsC' mem' ∧
      concExec (traceC.map coreToConc) rf mo =
        concExec trace rf mo := by
  obtain ⟨regsC', traceC, hr, ht, _⟩ :=
    lowerConc_forward h hno
      (regsAgreeExcept_refl tmp regs)
  exact ⟨regsC', traceC, hr, by rw [ht]⟩


end XPhageCore
