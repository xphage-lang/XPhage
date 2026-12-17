/-
XPhage formal core — mechanized subset (Lean 4, no Mathlib).

This file machine-checks progress, preservation and capsule
region safety for a small fragment of the formal core in
docs/formal-core.md: int/bool/unit scalars, Vec<int>, str
and a two-field rec forge, aggregates tagged with the
capsule depth that allocated them, let/sequence/if,
push/len/concat, field reads, probe on int (first-match
arms plus wildcard), while with fuel, capsule blocks, a
`Map<str, int>` collection core (literal, set, get-or,
has, len; set preserves the map's region and lookup
after set is proved), and first-order pulse calls: `recCall` defines and calls a
one-argument pulse (plain/`own`/`ref`/`mut_ref` argument
mode) whose body captures the defining environment by
snapshot and may call itself with `recur`; recursion is
bounded by evaluation fuel.  Closures are not first-class
values in this fragment yet — capture is lexical, through
the call frame.  While and recursion are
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

Scope, honestly: this is a mechanized proof for this
fragment only.  It is not a proof of the whole language, of
the compiler, or of Rust-level safety (RustBelt, POPL 2018,
remains the standard not met).  No `sorry` is used; check
with `lean XPhageCore.lean`.
-/

namespace XPhageCore

inductive Ty where
  | int | bool | vec | str | forge | map | unit
  /-- Pulse signature in a context: argument type and region
      bound, result type and region bound.  No value has
      this type; it only names a callable frame. -/
  | fun (ta : Ty) (ba : Nat) (tb : Ty) (bb : Nat)
  deriving DecidableEq, Repr

def Ty.isFun : Ty → Bool
  | .fun _ _ _ _ => true
  | _ => false

/-- Argument mode at a call boundary. -/
inductive Mode where
  | own | ref | mutRef
  deriving DecidableEq, Repr

inductive Val where
  | int (n : Int)
  | bool (b : Bool)
  | vec (region : Nat) (xs : List Int)
  | str (region : Nat) (s : String)
  | forge (region : Nat) (a : Int) (b : Bool)
  | map (region : Nat) (entries : List (String × Int))
  | unit
  deriving Repr

def Val.ty : Val → Ty
  | .int _ => .int
  | .bool _ => .bool
  | .vec _ _ => .vec
  | .str _ _ => .str
  | .forge _ _ _ => .forge
  | .map _ _ => .map
  | .unit => .unit

/-- Capsule depth that allocated the value; scalars live in
    region 0 and cross every capsule boundary by copy. -/
def Val.region : Val → Nat
  | .vec r _ => r
  | .str r _ => r
  | .forge r _ _ => r
  | .map r _ => r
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
  | var (x : String)
  | add (a b : Expr)
  | len (a : Expr)
  | push (a b : Expr)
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
  deriving Repr

abbrev Env := List (String × Val)
/-- name, type, region bound of the bound value -/
abbrev Ctx := List (String × Ty × Nat)

/-- A call frame: the pulse body plus the environment and
    stack it captured at its definition, and the capsule
    depth it allocates its result in. -/
structure Frame where
  name : String
  param : String
  body : Expr
  capEnv : Env
  capStack : List Frame
  depth : Nat

abbrev Stack := List Frame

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
    (`recur` consumes one); every other construct passes it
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
      | _ => none
  | fuel, d, env, stack, .push a b =>
      match eval fuel d env stack a, eval fuel d env stack b with
      | some (.vec r xs), some (.int n) => some (.vec r (xs ++ [n]))
      | _, _ => none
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
termination_by fuel _ _ _ e => (fuel, sizeOf e)
decreasing_by
  all_goals
    (simp_wf
     first
       | (apply Prod.Lex.left; omega)
       | (apply Prod.Lex.right; omega))

/-- No `whileFuel` or call anywhere inside: progress is then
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
  | .var _ => true
  | .add a b => whileFree a && whileFree b
  | .len a => whileFree a
  | .push a b => whileFree a && whileFree b
  | .ifE c t e => whileFree c && whileFree t && whileFree e
  | .letIn _ a b => whileFree a && whileFree b
  | .seq a b => whileFree a && whileFree b
  | .capsule a => whileFree a
  | .probe s _ e1 _ e2 w =>
      whileFree s && whileFree e1 && whileFree e2 && whileFree w
  | .whileFuel _ _ _ => false
  | .recCall _ _ _ _ _ => false
  | .recur _ _ => false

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

/-- Soundness result: a value of the right type within the
    region bound, or fuel exhaustion on the taken path. -/
abbrev SoundRes (fuel d : Nat) (env : Env) (stack : Stack)
    (e : Expr) (ty : Ty) (bound : Nat) : Prop :=
  (∃ v, eval fuel d env stack e = some v ∧ v.ty = ty ∧
      v.region ≤ bound) ∨
    FuelOut fuel d env stack e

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
  | lenMap {d : Nat} {ctx : Ctx} {a : Expr} {ba : Nat} :
      Typed d ctx a .map ba →
      Typed d ctx (.len a) .int 0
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

/-- Environment agrees with the context: every binding is
    present, correctly typed, and within its region bound. -/
def EnvWF (ctx : Ctx) (env : Env) : Prop :=
  ∀ x ty r, lookupCtx ctx x = some (ty, r) →
    ty.isFun = false →
    ∃ v, lookupVal env x = some v ∧ v.ty = ty ∧ v.region ≤ r

theorem val_ty_not_fun (v : Val) : v.ty.isFun = false := by
  cases v <;> rfl

theorem envWF_cons {ctx : Ctx} {env : Env} {x : String}
    {ty : Ty} {r : Nat} {v : Val}
    (h : EnvWF ctx env) (hty : v.ty = ty) (hr : v.region ≤ r) :
    EnvWF ((x, ty, r) :: ctx) ((x, v) :: env) := by
  intro y ty' r' hy hfun
  simp only [lookupCtx] at hy
  by_cases hxy : x = y
  · subst hxy
    simp only [ite_true] at hy
    injection hy with h1
    injection h1 with h2 h3
    subst h2; subst h3
    exact ⟨v, by simp [lookupVal], hty, hr⟩
  · have hne : ¬ (x = y) := hxy
    simp only [hne, ite_false] at hy
    obtain ⟨w, hw, hwt, hwr⟩ := h y ty' r' hy hfun
    exact ⟨w, by simp [lookupVal, hne, hw], hwt, hwr⟩

/-- A pulse signature in the context needs no value. -/
theorem envWF_cons_fun {ctx : Ctx} {env : Env} {f : String}
    {ta tb : Ty} {ba bb : Nat}
    (h : EnvWF ctx env) :
    EnvWF ((f, .fun ta ba tb bb, 0) :: ctx) env := by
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
    exact h y ty' r' hy hfun

/-- Step-indexed stack well-formedness: at fuel `n + 1`,
    every pulse signature in the context resolves to a
    frame whose body is typed over its captured context,
    whose captured environment is well-formed, and whose
    captured stack is well-formed at fuel `n`.  The index
    is what makes the recursive definition legitimate and
    matches the fuel `recur` consumes. -/
def StackWF : Nat → Ctx → Stack → Prop
  | 0, _, _ => True
  | n + 1, ctx, stack =>
      ∀ f ta ba tb bb,
        lookupCtx ctx f = some (.fun ta ba tb bb, 0) →
        ∃ fr capCtx, lookupFrame stack f = some fr ∧
          Typed fr.depth
            ((f, .fun ta ba tb bb, 0) ::
              (fr.param, ta, ba) :: capCtx) fr.body tb bb ∧
          EnvWF capCtx fr.capEnv ∧
          StackWF n capCtx fr.capStack

theorem stackWF_mono {n : Nat} {ctx : Ctx} {stack : Stack} :
    StackWF (n + 1) ctx stack → StackWF n ctx stack := by
  induction n generalizing ctx stack with
  | zero => intro _; trivial
  | succ n ih =>
      intro h f ta ba tb bb hlook
      obtain ⟨fr, capCtx, hfr, hbody, henv, hcap⟩ :=
        h f ta ba tb bb hlook
      exact ⟨fr, capCtx, hfr, hbody, henv, ih hcap⟩

/-- Binding a plain (non-pulse) variable preserves stack
    well-formedness. -/
theorem stackWF_cons_var {n : Nat} {ctx : Ctx}
    {stack : Stack} {x : String} {ta : Ty} {ba : Nat}
    (hta : ta.isFun = false) (hstack : StackWF n ctx stack) :
    StackWF n ((x, ta, ba) :: ctx) stack := by
  cases n with
  | zero => trivial
  | succ n =>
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
        exact hstack g ga gba gb gbb hlook

/-- Pushing a call frame preserves stack well-formedness:
    the new signature resolves to the new frame, older
    signatures resolve as before (shadowing included). -/
theorem stackWF_recCall {n d : Nat} {ctx : Ctx} {env : Env}
    {stack : Stack} {f x : String} {body : Expr}
    {ta tb : Ty} {ba bb : Nat}
    (hbody : Typed d ((f, .fun ta ba tb bb, 0) ::
      (x, ta, ba) :: ctx) body tb bb)
    (hta : ta.isFun = false) (henv : EnvWF ctx env)
    (hstack : StackWF n ctx stack) :
    StackWF n ((f, .fun ta ba tb bb, 0) :: (x, ta, ba) :: ctx)
      ({ name := f, param := x, body := body, capEnv := env,
         capStack := stack, depth := d } :: stack) := by
  cases n with
  | zero => trivial
  | succ n =>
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
          by simp [lookupFrame], hbody, henv,
          stackWF_mono hstack⟩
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
            hstack g ga gba gb gbb hlook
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
theorem stackWF_recur_frame {n : Nat} {capCtx : Ctx}
    {f : String} {fr : Frame} {ta tb : Ty} {ba bb : Nat}
    (hbody : Typed fr.depth
      ((f, .fun ta ba tb bb, 0) ::
        (fr.param, ta, ba) :: capCtx) fr.body tb bb)
    (hta : ta.isFun = false) (henv : EnvWF capCtx fr.capEnv)
    (hcap : StackWF n capCtx fr.capStack)
    (hname : fr.name = f) :
    StackWF n ((f, .fun ta ba tb bb, 0) ::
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
    (mk : ∀ v, eval fuel d env stack a = some v → v.ty = ta →
      v.region ≤ ba → SoundRes fuel d env stack e ty bound)
    (prop : FuelOut fuel d env stack a →
      FuelOut fuel d env stack e) :
    SoundRes fuel d env stack e ty bound := by
  cases h with
  | inl h =>
      obtain ⟨v, hv, ht, hr⟩ := h
      exact mk v hv ht hr
  | inr h => exact Or.inr (prop h)

/-- Binary construct, left-to-right like `eval`. -/
theorem binary_sound {fuel d : Nat} {env : Env}
    {stack : Stack} {a b e : Expr}
    {ta tb ty : Ty} {ba bb bound : Nat}
    (ha : SoundRes fuel d env stack a ta ba)
    (hb : SoundRes fuel d env stack b tb bb)
    (mk : ∀ va, eval fuel d env stack a = some va →
      va.ty = ta → va.region ≤ ba →
      ∀ vb, eval fuel d env stack b = some vb →
      vb.ty = tb → vb.region ≤ bb →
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
      obtain ⟨va, hva, hta, hra⟩ := ha
      cases hb with
      | inr h => exact Or.inr (propR va hva h)
      | inl hb =>
          obtain ⟨vb, hvb, htb, hrb⟩ := hb
          exact mk va hva hta hra vb hvb htb hrb

/-- Ternary construct, left-to-right like `eval`
    (map set / get-or). -/
theorem ternary_sound {fuel d : Nat} {env : Env}
    {stack : Stack} {a b c e : Expr}
    {ta tb tc ty : Ty} {ba bb bc bound : Nat}
    (ha : SoundRes fuel d env stack a ta ba)
    (hb : SoundRes fuel d env stack b tb bb)
    (hc : SoundRes fuel d env stack c tc bc)
    (mk : ∀ va, eval fuel d env stack a = some va →
      va.ty = ta → va.region ≤ ba →
      ∀ vb, eval fuel d env stack b = some vb →
      vb.ty = tb → vb.region ≤ bb →
      ∀ vc, eval fuel d env stack c = some vc →
      vc.ty = tc → vc.region ≤ bc →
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
      obtain ⟨va, hva, hta, hra⟩ := ha
      cases hb with
      | inr h => exact Or.inr (propM va hva h)
      | inl hb =>
          obtain ⟨vb, hvb, htb, hrb⟩ := hb
          cases hc with
          | inr h => exact Or.inr (propR va vb hva hvb h)
          | inl hc =>
              obtain ⟨vc, hvc, htc, hrc⟩ := hc
              exact mk va hva hta hra vb hvb htb hrb
                vc hvc htc hrc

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
    induction hypothesis is used. -/
theorem soundness : ∀ (fuel : Nat) {d : Nat} {ctx : Ctx}
    {env : Env} {stack : Stack} {e : Expr} {ty : Ty}
    {bound : Nat},
    Typed d ctx e ty bound → EnvWF ctx env →
    StackWF fuel ctx stack →
    SoundRes fuel d env stack e ty bound := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ihfuel =>
      intro d ctx env stack e ty bound ht hwf hstack
      induction ht generalizing env stack with
  | litInt d ctx n =>
      exact Or.inl ⟨.int n, by simp [eval], rfl, Nat.zero_le _⟩
  | litBool d ctx b =>
      exact Or.inl ⟨.bool b, by simp [eval], rfl, Nat.zero_le _⟩
  | unit d ctx =>
      exact Or.inl ⟨.unit, by simp [eval], rfl, Nat.zero_le _⟩
  | vecLit d ctx xs =>
      exact Or.inl ⟨.vec d xs, by simp [eval], rfl, Nat.le_refl _⟩
  | strLit d ctx s =>
      exact Or.inl ⟨.str d s, by simp [eval], rfl, Nat.le_refl _⟩
  | concat _ _ iha ihb =>
      refine binary_sound (iha hwf hstack) (ihb hwf hstack) ?_
        FuelOut.concatL (fun _ hva h => FuelOut.concatR hva h)
      intro va hva hta hra vb hvb htb hrb
      cases va with
      | str r x =>
          cases vb with
          | str q y =>
              refine Or.inl ⟨.str (max r q) (x ++ y),
                by simp [eval, hva, hvb], rfl, ?_⟩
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
          | unit => simp [Val.ty] at htb
      | int n => simp [Val.ty] at hta
      | bool b => simp [Val.ty] at hta
      | vec r xs => simp [Val.ty] at hta
      | forge r a b => simp [Val.ty] at hta
      | map r entries => simp [Val.ty] at hta
      | unit => simp [Val.ty] at hta
  | recLit _ _ iha ihb =>
      refine binary_sound (iha hwf hstack) (ihb hwf hstack) ?_
        FuelOut.recLitL (fun _ hva h => FuelOut.recLitR hva h)
      intro va hva hta _ vb hvb htb _
      cases va with
      | int n =>
          cases vb with
          | bool b =>
              exact Or.inl ⟨.forge _ n b,
                by simp [eval, hva, hvb], rfl, Nat.le_refl _⟩
          | int m => simp [Val.ty] at htb
          | vec r xs => simp [Val.ty] at htb
          | str r s => simp [Val.ty] at htb
          | forge r a b' => simp [Val.ty] at htb
          | map r entries => simp [Val.ty] at htb
          | unit => simp [Val.ty] at htb
      | bool b => simp [Val.ty] at hta
      | vec r xs => simp [Val.ty] at hta
      | str r s => simp [Val.ty] at hta
      | forge r a b => simp [Val.ty] at hta
      | map r entries => simp [Val.ty] at hta
      | unit => simp [Val.ty] at hta
  | fieldA _ iha =>
      refine unary_sound (iha hwf hstack) ?_ FuelOut.fieldA
      intro va hva hta _
      cases va with
      | forge r n b =>
          exact Or.inl ⟨.int n, by simp [eval, hva], rfl,
                        Nat.zero_le _⟩
      | int n => simp [Val.ty] at hta
      | bool b => simp [Val.ty] at hta
      | vec r xs => simp [Val.ty] at hta
      | str r s => simp [Val.ty] at hta
      | map r entries => simp [Val.ty] at hta
      | unit => simp [Val.ty] at hta
  | fieldB _ iha =>
      refine unary_sound (iha hwf hstack) ?_ FuelOut.fieldB
      intro va hva hta _
      cases va with
      | forge r n b =>
          exact Or.inl ⟨.bool b, by simp [eval, hva], rfl,
                        Nat.zero_le _⟩
      | int n => simp [Val.ty] at hta
      | bool b => simp [Val.ty] at hta
      | vec r xs => simp [Val.ty] at hta
      | str r s => simp [Val.ty] at hta
      | map r entries => simp [Val.ty] at hta
      | unit => simp [Val.ty] at hta
  | var hlook hfun =>
      obtain ⟨v, hv, hty, hr⟩ := hwf _ _ _ hlook hfun
      exact Or.inl ⟨v, by simpa [eval] using hv, hty, hr⟩
  | add _ _ iha ihb =>
      refine binary_sound (iha hwf hstack) (ihb hwf hstack) ?_
        FuelOut.addL (fun _ hva h => FuelOut.addR hva h)
      intro va hva hta _ vb hvb htb _
      cases va with
      | int m =>
          cases vb with
          | int n =>
              exact Or.inl ⟨.int (m + n),
                by simp [eval, hva, hvb], rfl, Nat.zero_le _⟩
          | bool b => simp [Val.ty] at htb
          | vec r xs => simp [Val.ty] at htb
          | str r s => simp [Val.ty] at htb
          | forge r a b => simp [Val.ty] at htb
          | map r entries => simp [Val.ty] at htb
          | unit => simp [Val.ty] at htb
      | bool b => simp [Val.ty] at hta
      | vec r xs => simp [Val.ty] at hta
      | str r s => simp [Val.ty] at hta
      | forge r a b => simp [Val.ty] at hta
      | map r entries => simp [Val.ty] at hta
      | unit => simp [Val.ty] at hta
  | len _ iha =>
      refine unary_sound (iha hwf hstack) ?_ FuelOut.len
      intro va hva hta _
      cases va with
      | vec r xs =>
          exact Or.inl ⟨.int xs.length, by simp [eval, hva],
                        rfl, Nat.zero_le _⟩
      | int n => simp [Val.ty] at hta
      | bool b => simp [Val.ty] at hta
      | str r s => simp [Val.ty] at hta
      | forge r a b => simp [Val.ty] at hta
      | map r entries => simp [Val.ty] at hta
      | unit => simp [Val.ty] at hta
  | lenStr _ iha =>
      refine unary_sound (iha hwf hstack) ?_ FuelOut.len
      intro va hva hta _
      cases va with
      | str r s =>
          exact Or.inl ⟨.int s.length, by simp [eval, hva],
                        rfl, Nat.zero_le _⟩
      | int n => simp [Val.ty] at hta
      | bool b => simp [Val.ty] at hta
      | vec r xs => simp [Val.ty] at hta
      | forge r a b => simp [Val.ty] at hta
      | map r entries => simp [Val.ty] at hta
      | unit => simp [Val.ty] at hta
  | push _ _ iha ihb =>
      refine binary_sound (iha hwf hstack) (ihb hwf hstack) ?_
        FuelOut.pushL (fun _ hva h => FuelOut.pushR hva h)
      intro va hva hta hra vb hvb htb _
      cases va with
      | vec r xs =>
          cases vb with
          | int n =>
              refine Or.inl ⟨.vec r (xs ++ [n]),
                by simp [eval, hva, hvb], rfl, ?_⟩
              simpa [Val.region] using hra
          | bool b => simp [Val.ty] at htb
          | vec r' ys => simp [Val.ty] at htb
          | str r' s => simp [Val.ty] at htb
          | forge r' a b => simp [Val.ty] at htb
          | map r entries => simp [Val.ty] at htb
          | unit => simp [Val.ty] at htb
      | int n => simp [Val.ty] at hta
      | bool b => simp [Val.ty] at hta
      | str r s => simp [Val.ty] at hta
      | forge r a b => simp [Val.ty] at hta
      | map r entries => simp [Val.ty] at hta
      | unit => simp [Val.ty] at hta
  | mapLit d ctx entries =>
      exact Or.inl ⟨.map d entries, by simp [eval], rfl,
        Nat.le_refl _⟩
  | mapSet _ _ _ ihm ihk ihv =>
      refine ternary_sound (ihm hwf hstack) (ihk hwf hstack)
        (ihv hwf hstack) ?_ FuelOut.mapSetM
        (fun _ h h2 => FuelOut.mapSetK h h2)
        (fun _ _ h h2 h3 => FuelOut.mapSetV h h2 h3)
      intro vm hvm htm hrm vk hvk htk _ vv hvv htv _
      cases vm with
      | map r entries =>
          cases vk with
          | str q key =>
              cases vv with
              | int n =>
                  refine Or.inl
                    ⟨.map r (mapSetEntries entries key n),
                      by simp [eval, hvm, hvk, hvv], rfl, ?_⟩
                  simpa [Val.region] using hrm
              | bool b => simp [Val.ty] at htv
              | vec r' xs => simp [Val.ty] at htv
              | str r' s => simp [Val.ty] at htv
              | forge r' a b => simp [Val.ty] at htv
              | map r' es => simp [Val.ty] at htv
              | unit => simp [Val.ty] at htv
          | int n => simp [Val.ty] at htk
          | bool b => simp [Val.ty] at htk
          | vec r' xs => simp [Val.ty] at htk
          | forge r' a b => simp [Val.ty] at htk
          | map r' es => simp [Val.ty] at htk
          | unit => simp [Val.ty] at htk
      | int n => simp [Val.ty] at htm
      | bool b => simp [Val.ty] at htm
      | vec r xs => simp [Val.ty] at htm
      | str r s => simp [Val.ty] at htm
      | forge r a b => simp [Val.ty] at htm
      | unit => simp [Val.ty] at htm
  | mapGetOr _ _ _ ihm ihk ihd =>
      refine ternary_sound (ihm hwf hstack) (ihk hwf hstack)
        (ihd hwf hstack) ?_ FuelOut.mapGetOrM
        (fun _ h h2 => FuelOut.mapGetOrK h h2)
        (fun _ _ h h2 h3 => FuelOut.mapGetOrD h h2 h3)
      intro vm hvm htm _ vk hvk htk _ vd hvd htd _
      cases vm with
      | map r entries =>
          cases vk with
          | str q key =>
              cases vd with
              | int n =>
                  exact Or.inl
                    ⟨.int (mapLookup entries key |>.getD n),
                      by simp [eval, hvm, hvk, hvd], rfl,
                      Nat.zero_le _⟩
              | bool b => simp [Val.ty] at htd
              | vec r' xs => simp [Val.ty] at htd
              | str r' s => simp [Val.ty] at htd
              | forge r' a b => simp [Val.ty] at htd
              | map r' es => simp [Val.ty] at htd
              | unit => simp [Val.ty] at htd
          | int n => simp [Val.ty] at htk
          | bool b => simp [Val.ty] at htk
          | vec r' xs => simp [Val.ty] at htk
          | forge r' a b => simp [Val.ty] at htk
          | map r' es => simp [Val.ty] at htk
          | unit => simp [Val.ty] at htk
      | int n => simp [Val.ty] at htm
      | bool b => simp [Val.ty] at htm
      | vec r xs => simp [Val.ty] at htm
      | str r s => simp [Val.ty] at htm
      | forge r a b => simp [Val.ty] at htm
      | unit => simp [Val.ty] at htm
  | mapHas _ _ ihm ihk =>
      refine binary_sound (ihm hwf hstack) (ihk hwf hstack) ?_
        FuelOut.mapHasM (fun _ hva h => FuelOut.mapHasK hva h)
      intro vm hvm htm _ vk hvk htk _
      cases vm with
      | map r entries =>
          cases vk with
          | str q key =>
              exact Or.inl
                ⟨.bool (mapLookup entries key).isSome,
                  by simp [eval, hvm, hvk], rfl, Nat.zero_le _⟩
          | int n => simp [Val.ty] at htk
          | bool b => simp [Val.ty] at htk
          | vec r' xs => simp [Val.ty] at htk
          | forge r' a b => simp [Val.ty] at htk
          | map r' es => simp [Val.ty] at htk
          | unit => simp [Val.ty] at htk
      | int n => simp [Val.ty] at htm
      | bool b => simp [Val.ty] at htm
      | vec r xs => simp [Val.ty] at htm
      | str r s => simp [Val.ty] at htm
      | forge r a b => simp [Val.ty] at htm
      | unit => simp [Val.ty] at htm
  | lenMap _ iha =>
      refine unary_sound (iha hwf hstack) ?_ FuelOut.len
      intro va hva hta _
      cases va with
      | map r entries =>
          exact Or.inl ⟨.int entries.length,
            by simp [eval, hva], rfl, Nat.zero_le _⟩
      | int n => simp [Val.ty] at hta
      | bool b => simp [Val.ty] at hta
      | vec r xs => simp [Val.ty] at hta
      | str r s => simp [Val.ty] at hta
      | forge r a b => simp [Val.ty] at hta
      | unit => simp [Val.ty] at hta
  | ifE _ _ _ ihc iht ihe =>
      cases ihc hwf hstack with
      | inr h => exact Or.inr (FuelOut.ifC h)
      | inl hc =>
          obtain ⟨vc, hvc, htc, _⟩ := hc
          cases vc with
          | bool b =>
              cases b with
              | true =>
                  cases iht hwf hstack with
                  | inr h => exact Or.inr (FuelOut.ifT hvc h)
                  | inl ht =>
                      obtain ⟨v, hv, hty, hr⟩ := ht
                      exact Or.inl ⟨v, by simp [eval, hvc, hv],
                        hty, Nat.le_trans hr
                          (Nat.le_max_left _ _)⟩
              | false =>
                  cases ihe hwf hstack with
                  | inr h => exact Or.inr (FuelOut.ifE hvc h)
                  | inl he =>
                      obtain ⟨v, hv, hty, hr⟩ := he
                      exact Or.inl ⟨v, by simp [eval, hvc, hv],
                        hty, Nat.le_trans hr
                          (Nat.le_max_right _ _)⟩
          | int n => simp [Val.ty] at htc
          | vec r xs => simp [Val.ty] at htc
          | str r s => simp [Val.ty] at htc
          | forge r a b => simp [Val.ty] at htc
          | map r entries => simp [Val.ty] at htc
          | unit => simp [Val.ty] at htc
  | letIn _ _ iha ihb =>
      cases iha hwf hstack with
      | inr h => exact Or.inr (FuelOut.letA h)
      | inl ha =>
          obtain ⟨va, hva, hta, hra⟩ := ha
          cases ihb (envWF_cons hwf hta hra)
              (stackWF_cons_var
                (by rw [← hta]; exact val_ty_not_fun va)
                hstack) with
          | inr h => exact Or.inr (FuelOut.letB hva h)
          | inl hb =>
              obtain ⟨v, hv, hty, hr⟩ := hb
              exact Or.inl ⟨v, by simp [eval, hva, hv], hty, hr⟩
  | seq _ _ iha ihb =>
      cases iha hwf hstack with
      | inr h => exact Or.inr (FuelOut.seqL h)
      | inl ha =>
          obtain ⟨va, hva, _, _⟩ := ha
          cases ihb hwf hstack with
          | inr h => exact Or.inr (FuelOut.seqR hva h)
          | inl hb =>
              obtain ⟨v, hv, hty, hr⟩ := hb
              exact Or.inl ⟨v, by simp [eval, hva, hv], hty, hr⟩
  | capsule _ hle iha =>
      cases iha hwf hstack with
      | inr h => exact Or.inr (FuelOut.capsule h)
      | inl ha =>
          obtain ⟨v, hv, hty, hr⟩ := ha
          exact Or.inl ⟨v, by simpa [eval] using hv, hty, hr⟩
  | probe d ctx s l1 e1 l2 e2 w _ _ _ _ ihs ih1 ih2 ihw =>
      cases ihs hwf hstack with
      | inr h => exact Or.inr (FuelOut.probeS h)
      | inl hs =>
          obtain ⟨vs, hvs, hts, _⟩ := hs
          cases vs with
          | int n =>
              by_cases h1 : n = l1
              · subst h1
                cases ih1 hwf hstack with
                | inr h => exact Or.inr (FuelOut.probe1 hvs h)
                | inl h1' =>
                    obtain ⟨v, hv, hty, hr⟩ := h1'
                    exact Or.inl ⟨v, by simp [eval, hvs, hv],
                      hty, Nat.le_trans hr (Nat.le_trans
                        (Nat.le_max_left _ _)
                        (Nat.le_max_left _ _))⟩
              · by_cases h2 : n = l2
                · subst h2
                  cases ih2 hwf hstack with
                  | inr h =>
                      exact Or.inr (FuelOut.probe2 hvs h1 h)
                  | inl h2' =>
                      obtain ⟨v, hv, hty, hr⟩ := h2'
                      exact Or.inl ⟨v,
                        by simp [eval, hvs, h1, hv], hty,
                        Nat.le_trans hr (Nat.le_trans
                          (Nat.le_max_right _ _)
                          (Nat.le_max_left _ _))⟩
                · cases ihw hwf hstack with
                  | inr h =>
                      exact Or.inr (FuelOut.probeW hvs h1 h2 h)
                  | inl hw =>
                      obtain ⟨v, hv, hty, hr⟩ := hw
                      exact Or.inl ⟨v,
                        by simp [eval, hvs, h1, h2, hv], hty,
                        Nat.le_trans hr (Nat.le_max_right _ _)⟩
          | bool b => simp [Val.ty] at hts
          | vec r xs => simp [Val.ty] at hts
          | str r s => simp [Val.ty] at hts
          | forge r a b => simp [Val.ty] at hts
          | map r entries => simp [Val.ty] at hts
          | unit => simp [Val.ty] at hts
  | whileFuel d ctx wf c b _ _ ihc ihb =>
      have aux : ∀ f : Nat,
          SoundRes fuel d env stack (.whileFuel f c b) .unit 0 := by
        intro f
        induction f with
        | zero =>
            cases ihc hwf hstack with
            | inr h => exact Or.inr (FuelOut.whileCond h)
            | inl hc =>
                obtain ⟨vc, hvc, htc, _⟩ := hc
                cases vc with
                | bool bb =>
                    cases bb with
                    | false =>
                        exact Or.inl ⟨.unit,
                          by simp [eval, hvc], rfl,
                          Nat.zero_le _⟩
                    | true =>
                        exact Or.inr (FuelOut.whileZero hvc)
                | int n => simp [Val.ty] at htc
                | vec r xs => simp [Val.ty] at htc
                | str r s => simp [Val.ty] at htc
                | forge r a b => simp [Val.ty] at htc
                | map r entries => simp [Val.ty] at htc
                | unit => simp [Val.ty] at htc
        | succ f ihf =>
            cases ihc hwf hstack with
            | inr h => exact Or.inr (FuelOut.whileCond h)
            | inl hc =>
                obtain ⟨vc, hvc, htc, _⟩ := hc
                cases vc with
                | bool bb =>
                    cases bb with
                    | false =>
                        exact Or.inl ⟨.unit,
                          by simp [eval, hvc], rfl,
                          Nat.zero_le _⟩
                    | true =>
                        cases ihb hwf hstack with
                        | inr h =>
                            exact Or.inr
                              (FuelOut.whileBody hvc h)
                        | inl hb =>
                            obtain ⟨vb, hvb, _, _⟩ := hb
                            cases ihf with
                            | inr h =>
                                exact Or.inr
                                  (FuelOut.whileSucc hvc hvb h)
                            | inl hf =>
                                obtain ⟨v, hv, hty, hr⟩ := hf
                                exact Or.inl ⟨v,
                                  by simp [eval, hvc, hvb, hv],
                                  hty, hr⟩
                | int n => simp [Val.ty] at htc
                | vec r xs => simp [Val.ty] at htc
                | str r s => simp [Val.ty] at htc
                | forge r a b => simp [Val.ty] at htc
                | map r entries => simp [Val.ty] at htc
                | unit => simp [Val.ty] at htc
      exact aux wf

  | recCall harg hbody hmode hta iharg ihbody =>
      cases iharg hwf hstack with
      | inr h => exact Or.inr (FuelOut.recCallArg h)
      | inl ha =>
          obtain ⟨va, hva, hta', hra⟩ := ha
          cases ihbody (envWF_cons_fun (envWF_cons hwf hta' hra))
              (stackWF_recCall hbody hta hwf hstack) with
          | inr h =>
              exact Or.inr (FuelOut.recCallBody hva h)
          | inl hb =>
              obtain ⟨v, hv, hty, hr⟩ := hb
              exact Or.inl ⟨v, by simp [eval, hva, hv],
                hty, hr⟩
  | recur hlook harg hle iharg =>
      cases fuel with
      | zero => exact Or.inr FuelOut.recurZero
      | succ fuel =>
          cases iharg hwf hstack with
          | inr h => exact Or.inr (FuelOut.recurArg h)
          | inl ha =>
              obtain ⟨va, hva, hta', hra⟩ := ha
              obtain ⟨fr, capCtx, hfr, hbody, henv, hcap⟩ :=
                hstack _ _ _ _ _ hlook
              have htafun := val_ty_not_fun va
              rw [hta'] at htafun
              cases ihfuel fuel (Nat.lt_succ_self fuel)
                  hbody
                  (envWF_cons_fun
                    (envWF_cons henv hta'
                      (Nat.le_trans hra hle)))
                  (stackWF_recur_frame hbody htafun henv hcap
                    (lookupFrame_name hfr))
                  with
              | inr h =>
                  exact Or.inr
                    (FuelOut.recurBody hva hfr h)
              | inl hb =>
                  obtain ⟨v, hv, hty, hr⟩ := hb
                  exact Or.inl ⟨v,
                    by simp [eval, hva, hfr, hv], hty, hr⟩

/-- Unconditional progress for the fuel-free fragment
    (everything except `whileFuel` and calls): fuel
    exhaustion is the only failure mode, and it cannot
    occur here, at any recursion fuel. -/
theorem soundness_whileFree {fuel d : Nat} {ctx : Ctx}
    {env : Env} {stack : Stack}
    {e : Expr} {ty : Ty} {bound : Nat}
    (ht : Typed d ctx e ty bound) (hwf : EnvWF ctx env)
    (hstack : StackWF fuel ctx stack)
    (hfree : whileFree e = true) :
    ∃ v, eval fuel d env stack e = some v ∧ v.ty = ty ∧
      v.region ≤ bound := by
  cases soundness fuel ht hwf hstack with
  | inl h => exact h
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
    (hstack : StackWF fuel ctx stack) :
    (∃ v, eval fuel d env stack (.capsule a) = some v ∧
        v.region ≤ d) ∨
      FuelOut fuel d env stack (.capsule a) := by
  cases ht with
  | capsule hbody hle =>
      cases soundness fuel (Typed.capsule hbody hle) hwf
          hstack with
      | inr h => exact Or.inr h
      | inl h =>
          obtain ⟨v, hv, _, hr⟩ := h
          exact Or.inl ⟨v, hv, Nat.le_trans hr hle⟩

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

end XPhageCore
