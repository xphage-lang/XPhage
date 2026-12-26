/- XPhage formal core — BackendCurry: two-argument
   currying / partial application over the closure
   machine.  New layer module; imports the closure
   and FFI layer unchanged. -/

import XPhageCore.BackendClosureFfi

namespace XPhageCore

namespace BackendControl

/- ── Currying by partial application ──
   A two-argument curried function is a closure
   value (`clos2`: code tag plus flat captured
   scalars, snapshot by value, exactly the closure
   layer's layout) whose first application does not
   dispatch: `papp f a` builds a partial-application
   value (`part`) carrying the same tag and
   captures with the first argument stored beside
   them, and the second application `app2 p b`
   dispatches on the tag into the same lambda
   table as the closure layer, entering the body
   with environment `b :: a :: captures` -- `var 0`
   is the second argument, `var 1` the stored first
   argument, `var (i+2)` capture `i`.  This is
   currying lowered the standard way: the partial
   application is a closure whose environment has
   grown by the first argument, so no new machine
   instruction is needed -- `app2` is the existing
   indirect dispatch `callInd (w+1)`, the stored
   argument riding as the nearest capture slot.
   The one new compilation step is `papp`'s slot
   shuffle: after building the closure and the
   first argument, the stack holds
   `a :: tag :: captures.reverse`; the shuffle
   parks those `w+2` slots in the environment,
   reloads them as `tag :: captures.reverse ++ [a]`
   (the partial value's layout), and unbinds, so
   environment and caller stack are restored.
   A partial value is first-class in this layer:
   a branch may choose the `clos2` that is
   partially applied, a `letC` may park a partial
   value and `partVar` read it back from its
   parked slots, and one partial value may be
   applied to several second arguments, the stored
   first argument and captures being the snapshot
   from partial-application time.  Proved for
   every well-shaped curry expression, function
   table, lambda table whose bodies are
   integer-shaped, environment, stack, frame stack
   and code placement: if the source evaluates
   within its fuel, the compiled segment steps to
   just past itself with exactly the value's slots
   pushed and environment/frames restored
   (`compileCurry_preserves`); whole programs halt
   holding exactly those slots
   (`compileCurry_program_halts`); and the beta /
   uncurrying law -- applying a partial application
   of a freshly created `clos2` runs the named body
   with both arguments and the snapshot captures
   bound (`curryEval_app2_papp_lam2`) -- holds at
   source level.  Honest scope: exactly two
   arguments (a `part` value cannot be partially
   applied again, and lambda bodies still return
   an integer, so there is no general
   closure-returning body and no three-or-more
   argument curry chain), arguments and captures
   are flat scalars only (no captured or stored
   aggregate, closure or heap value, no
   self-referential cell), the sum/heap layers are
   not combined with this one (no vector of partial
   applications, no captured vector), and strings
   and the C++ emitter's currying lowering are
   outside.  Sources: Schönfinkel, "Über die
   Bausteine der mathematischen Logik", Math. Ann.
   92, 1924, and Curry & Feys, *Combinatory Logic*
   vol. I, North-Holland, 1958 (currying: a
   two-argument function as a one-argument function
   returning a one-argument function, partial
   application fixing the first argument);
   Reynolds, "Definitional Interpreters for
   Higher-Order Programming Languages", Proc. ACM
   Annual Conference 1972, pp. 717-740
   (defunctionalization: the returned function as
   tagged data carrying its environment); Appel &
   Jim, "Continuation-Passing, Closure-Passing
   Style", POPL 1989 (closure as code pointer plus
   flat environment record); Leroy, "Formal
   Verification of a Realistic Compiler", CACM
   52(7), 2009 (simulation/preservation
   discipline).  The model and proofs are this
   project's own; no code copied.  Not a
   whole-language claim, limitations stays,
   no `sorry`. -/

/-- Static shape of a curry-layer value: a
    two-argument closure with `w` flat captured
    slots beside its tag, a partial application of
    one (the stored first argument beside the same
    `w` captures), or an integer. -/
inductive CurryShape where
  | clos2 (w : Nat)
  | part (w : Nat)
  | int
  deriving DecidableEq, Repr

/-- Stack slots a value of this shape occupies:
    tag plus captures for a `clos2`, one more for
    the stored first argument of a `part`. -/
def CurryShape.width : CurryShape → Nat
  | .clos2 w => w + 1
  | .part w => w + 2
  | .int => 1

/-- Curry-layer values.  A `clos2` is its code tag
    (an index into the lambda table, kept as an
    integer slot; creation casts a natural tag, so
    a negative tag can only arise from reading raw
    environment slots and never dispatches) and its
    captured environment, flat integers snapshot by
    value in creation order.  A `part` additionally
    stores the first argument, snapshot at partial
    application time. -/
inductive CurryVal where
  | clos2 (tag : Int) (caps : List Int)
  | part (tag : Int) (arg1 : Int) (caps : List Int)
  | int (n : Int)
  deriving DecidableEq, Repr

/-- The shape of a curry-layer value. -/
def CurryVal.shape : CurryVal → CurryShape
  | .clos2 _ caps => .clos2 caps.length
  | .part _ _ caps => .part caps.length
  | .int _ => .int

/-- Flattened stack layout: tag on top, then the
    captures last-first; a partial application's
    stored first argument sits below the captures,
    where the indirect dispatch's capture range
    picks it up as the nearest capture. -/
def currySlots : CurryVal → List Int
  | .clos2 tag caps => tag :: caps.reverse
  | .part tag arg1 caps =>
      tag :: caps.reverse ++ [arg1]
  | .int n => [n]

/-- The slot count of a curry-layer value is its
    shape's width. -/
theorem currySlots_length : ∀ v : CurryVal,
    (currySlots v).length = v.shape.width
  | .clos2 _ caps => by
      simp [currySlots, CurryVal.shape,
        CurryShape.width]
  | .part _ _ caps => by
      simp [currySlots, CurryVal.shape,
        CurryShape.width]
  | .int _ => rfl

/-- An integer-shaped curry value is an integer
    with one slot. -/
theorem CurryVal.eq_int_of_shape {v : CurryVal}
    (h : v.shape = .int) :
    ∃ n : Int, v = .int n ∧ currySlots v = [n] := by
  cases v with
  | clos2 tag caps => simp [CurryVal.shape] at h
  | part tag arg1 caps => simp [CurryVal.shape] at h
  | int n => exact ⟨n, rfl, rfl⟩

/-- Reading a lambda body's closure-layer result
    back into this layer: only the integer leaf
    crosses, anything else fails.  Under a
    well-shaped lambda table the body is
    integer-shaped, so the failure case is
    unreachable for well-shaped programs. -/
def curryOfK : KVal → Option CurryVal
  | .ofV (.ofD (.ofN (.int n))) => some (.int n)
  | _ => none

theorem curryOfK_of_int_shape {kv : KVal}
    {v : CurryVal} (h : curryOfK kv = some v)
    (hs : kv.shape = intKShape) :
    v.shape = .int := by
  obtain ⟨n, rfl, -⟩ := KVal.eq_int_of_shape hs
  simp [curryOfK] at h
  rw [← h]
  rfl

/-- Curry-layer expressions: a scalar integer leaf,
    two-argument closure creation naming a
    lambda-table tag and capturing flat scalar
    expressions by snapshot, partial application of
    a `clos2`-valued expression to a scalar first
    argument (building a `part` value, no dispatch),
    application of a `part`-valued expression to a
    scalar second argument (dispatching on the
    stored tag), a branch choosing between two
    curry-layer expressions (so the partially
    applied or dispatched tag is genuinely dynamic),
    let-binding a value's slots into the
    environment, reading a `clos2` or a `part` back
    from parked environment slots, and integer
    addition. -/
inductive CurryExpr where
  | ofS (e : SExpr)
  | lam2 (tag : Nat) (caps : List SExpr)
  | papp (f : CurryExpr) (arg : SExpr)
  | app2 (f : CurryExpr) (arg : SExpr)
  | ite (a b : SExpr) (t e : CurryExpr)
  | letC (a b : CurryExpr)
  | clos2Var (i w : Nat)
  | partVar (i w : Nat)
  | addC (x y : CurryExpr)
  deriving DecidableEq, Repr

/-- The static shape of a curry-layer expression;
    `none` when partially applying a non-`clos2`
    shape, applying a non-`part` shape, when
    branches disagree, when a let binds a shapeless
    value, or when adding non-integer shapes.  A
    partial application is `part`-shaped with the
    same capture width; a second application is
    integer-shaped: lambda bodies return integers. -/
def CurryExpr.shapeOf : CurryExpr → Option CurryShape
  | .ofS _ => some .int
  | .lam2 _ caps => some (.clos2 caps.length)
  | .papp f _ =>
      match f.shapeOf with
      | some (.clos2 w) => some (.part w)
      | _ => none
  | .app2 f _ =>
      match f.shapeOf with
      | some (.part _) => some .int
      | _ => none
  | .ite _ _ t e =>
      match t.shapeOf, e.shapeOf with
      | some s, some u =>
          if s = u then some s else none
      | _, _ => none
  | .letC a b =>
      match a.shapeOf with
      | some _ => b.shapeOf
      | none => none
  | .clos2Var _ w => some (.clos2 w)
  | .partVar _ w => some (.part w)
  | .addC x y =>
      match x.shapeOf, y.shapeOf with
      | some .int, some .int => some .int
      | _, _ => none

/-- The capture width a partial-application site
    shuffles, from the closure expression's static
    shape. -/
def CurryExpr.clos2Width (f : CurryExpr) : Nat :=
  match f.shapeOf with
  | some (.clos2 w) => w
  | _ => 0

/-- The capture width a second-application site
    dispatches over, from the partial value's
    static shape. -/
def CurryExpr.partWidth (f : CurryExpr) : Nat :=
  match f.shapeOf with
  | some (.part w) => w
  | _ => 0

/-- The slot width a let binding parks, from the
    bound expression's static shape. -/
def CurryExpr.widthOf (a : CurryExpr) : Nat :=
  match a.shapeOf with
  | some s => s.width
  | none => 0

/-- Source evaluation; `none` on fuel exhaustion,
    partially applying a non-`clos2`, applying a
    non-`part` or a negative/unknown tag, a body
    result that is not an integer leaf, or adding
    non-integers.  Creation snapshots the capture
    values; partial application snapshots the first
    argument beside them without dispatching; the
    second application dispatches on the stored tag
    into the lambda table and runs the body with
    environment `arg2 :: arg1 :: captures` -- the
    second argument at `var 0`, the stored first
    argument at `var 1`, capture `i` at `var (i+2)`,
    nothing of either apply site visible.  A parked
    `part` reads back from environment slots
    `i` (stored argument), `i+1 .. i+w` (captures),
    `i+w+1` (tag), the layout a let-bound partial
    value parks in; a parked `clos2` as in the
    closure layer.  Fuel bounds nesting. -/
def curryEval : Nat → List CExpr → List KExpr →
    List Int → CurryExpr → Option CurryVal
  | 0, _, _, _, _ => none
  | _ + 1, _, _, env, .ofS e =>
      some (.int (sEval env e))
  | _ + 1, _, _, env, .lam2 tag caps =>
      some (.clos2 (tag : Int)
        (caps.map (sEval env)))
  | fuel + 1, funcs, lams, env, .papp f arg =>
      match curryEval fuel funcs lams env f with
      | some (.clos2 tag caps) =>
          some (.part tag (sEval env arg) caps)
      | _ => none
  | fuel + 1, funcs, lams, env, .app2 f arg =>
      match curryEval fuel funcs lams env f with
      | some (.part tag arg1 caps) =>
          if 0 ≤ tag then
            match lams[tag.toNat]? with
            | some body =>
                (kEval fuel funcs lams
                  (sEval env arg :: arg1 :: caps)
                  body).bind curryOfK
            | none => none
          else none
      | _ => none
  | fuel + 1, funcs, lams, env, .ite a b t e =>
      if sEval env a < sEval env b then
        curryEval fuel funcs lams env t
      else curryEval fuel funcs lams env e
  | fuel + 1, funcs, lams, env, .letC a b =>
      match curryEval fuel funcs lams env a with
      | some v =>
          curryEval fuel funcs lams
            ((currySlots v).reverse ++ env) b
      | none => none
  | _ + 1, _, _, env, .clos2Var i w =>
      some (.clos2 (env.getD (i + w) 0)
        (envRange env i w))
  | _ + 1, _, _, env, .partVar i w =>
      some (.part (env.getD (i + w + 1) 0)
        (env.getD i 0) (envRange env (i + 1) w))
  | fuel + 1, funcs, lams, env, .addC x y =>
      match curryEval fuel funcs lams env x,
          curryEval fuel funcs lams env y with
      | some (.int m), some (.int n) =>
          some (.int (m + n))
      | _, _ => none

/-- The parked shuffle environment `captures ++
    [tag, arg1] ++ env` reads the tag at the capture
    width and the stored argument just past it. -/
theorem curry_parked_getD (env : List Int)
    (tag arg1 : Int) :
    ∀ caps : List Int,
      (caps ++ [tag, arg1] ++ env).getD
          caps.length 0 = tag ∧
      (caps ++ [tag, arg1] ++ env).getD
          (caps.length + 1) 0 = arg1
  | [] => ⟨rfl, rfl⟩
  | c :: caps => by
      have ih := curry_parked_getD env tag arg1 caps
      constructor
      · have h : (c :: caps ++ [tag, arg1] ++ env).getD
            (caps.length + 1) 0 =
            (caps ++ [tag, arg1] ++ env).getD
              caps.length 0 := rfl
        simp [List.length_cons]
      · have h : (c :: caps ++ [tag, arg1] ++ env).getD
            (caps.length + 1 + 1) 0 =
            (caps ++ [tag, arg1] ++ env).getD
              (caps.length + 1) 0 := rfl
        simp [List.length_cons]

/-- Beta / uncurrying: partially applying a freshly
    created `clos2` and then applying the result
    runs the named body with the second argument,
    the stored first argument and the snapshot
    captures bound, whatever either apply site's
    environment -- the curried form is the direct
    two-argument call. -/
theorem curryEval_app2_papp_lam2 {fuel : Nat}
    {funcs : List CExpr} {lams : List KExpr}
    {env : List Int} {tag : Nat}
    {caps : List SExpr} {a b : SExpr}
    {body : KExpr} (hbody : lams[tag]? = some body) :
    curryEval (fuel + 3) funcs lams env
        (.app2 (.papp (.lam2 tag caps) a) b) =
      (kEval (fuel + 2) funcs lams
        (sEval env b :: sEval env a ::
          caps.map (sEval env)) body).bind
        curryOfK := by
  have htag : ((tag : Int)).toNat = tag :=
    Int.toNat_natCast tag
  simp [curryEval, htag, hbody]

/-- Argument and capture projection: in a body
    entered by the second application, `var 0` is
    the second argument, `var 1` the stored first
    argument, and `var (i+2)` capture `i` of the
    snapshot. -/
theorem curry_projection
    (arg2 arg1 : Int) (caps : List Int) (i : Nat) :
    (arg2 :: arg1 :: caps).getD 0 0 = arg2 ∧
    (arg2 :: arg1 :: caps).getD 1 0 = arg1 ∧
    (arg2 :: arg1 :: caps).getD (i + 2) 0 =
      caps.getD i 0 := by
  refine ⟨rfl, rfl, ?_⟩
  cases i with
  | zero => rfl
  | succ i => rfl

/-- Beta through a let binding: a let-bound partial
    application read back with `partVar` and applied
    runs the named body with the stored first
    argument and the creation-time captures -- the
    snapshot, not whatever the environment holds at
    the apply site. -/
theorem curryEval_letC_partVar_app2 {fuel : Nat}
    {funcs : List CExpr} {lams : List KExpr}
    {env : List Int} {tag : Nat}
    {caps : List SExpr} {a b : SExpr}
    {body : KExpr} (hbody : lams[tag]? = some body) :
    curryEval (fuel + 3) funcs lams env
        (.letC (.papp (.lam2 tag caps) a)
          (.app2 (.partVar 0 caps.length) b)) =
      (kEval (fuel + 1) funcs lams
        (sEval
            (sEval env a :: caps.map (sEval env) ++
              ((tag : Int) :: env)) b ::
          sEval env a :: caps.map (sEval env))
        body).bind curryOfK := by
  have hslots :
      (currySlots (.part (tag : Int) (sEval env a)
          (caps.map (sEval env)))).reverse =
        sEval env a :: caps.map (sEval env) ++
          [(tag : Int)] := by
    simp [currySlots, List.reverse_append]
  have henv :
      (currySlots (.part (tag : Int) (sEval env a)
            (caps.map (sEval env)))).reverse ++ env =
        sEval env a :: caps.map (sEval env) ++
          ((tag : Int) :: env) := by
    rw [hslots]
    simp [List.append_assoc]
  have hrange :
      envRange
          (sEval env a ::
            (caps.map (sEval env) ++
              ((tag : Int) :: env)))
          1 caps.length =
        caps.map (sEval env) := by
    have h1 :
        envRange
            (sEval env a ::
              (caps.map (sEval env) ++
                ((tag : Int) :: env)))
            1 caps.length =
          envRange
            (caps.map (sEval env) ++
              ((tag : Int) :: env))
            0 caps.length :=
      envRange_cons_succ _ _ 0 caps.length
    rw [h1]
    have h := envRange_append
      ((tag : Int) :: env) (caps.map (sEval env))
    simpa using h
  have htagSlot :
      (sEval env a ::
          (caps.map (sEval env) ++
            ((tag : Int) :: env))).getD
          (0 + caps.length + 1) 0 = (tag : Int) := by
    have h : (sEval env a ::
          (caps.map (sEval env) ++
            ((tag : Int) :: env))).getD
          (0 + caps.length + 1) 0 =
        (caps.map (sEval env) ++
          [(tag : Int), sEval env a] ++ env).getD
          (caps.map (sEval env)).length 0 := by
      simp [List.append_assoc]
    rw [h]
    exact (curry_parked_getD env (tag : Int)
      (sEval env a) (caps.map (sEval env))).1
  have htag : ((tag : Int)).toNat = tag :=
    Int.toNat_natCast tag
  simp [curryEval, henv, hrange, htag, hbody]

/-- Inverting a partial-application shape: the
    partially applied expression is `clos2`-shaped
    and the result is `part`-shaped at the same
    capture width. -/
theorem CurryExpr.shapeOf_papp_inv
    {f : CurryExpr} {arg : SExpr} {s : CurryShape}
    (h : (CurryExpr.papp f arg).shapeOf = some s) :
    ∃ w, f.shapeOf = some (.clos2 w) ∧
      s = .part w := by
  cases hf : f.shapeOf with
  | none => simp [CurryExpr.shapeOf, hf] at h
  | some sh =>
      cases sh with
      | part w => simp [CurryExpr.shapeOf, hf] at h
      | int => simp [CurryExpr.shapeOf, hf] at h
      | clos2 w =>
          simp only [CurryExpr.shapeOf, hf] at h
          injection h with h
          exact ⟨w, rfl, h.symm⟩

/-- Inverting a second-application shape: the
    applied expression is `part`-shaped and the
    result is the integer shape. -/
theorem CurryExpr.shapeOf_app2_inv
    {f : CurryExpr} {arg : SExpr} {s : CurryShape}
    (h : (CurryExpr.app2 f arg).shapeOf = some s) :
    ∃ w, f.shapeOf = some (.part w) ∧ s = .int := by
  cases hf : f.shapeOf with
  | none => simp [CurryExpr.shapeOf, hf] at h
  | some sh =>
      cases sh with
      | clos2 w => simp [CurryExpr.shapeOf, hf] at h
      | int => simp [CurryExpr.shapeOf, hf] at h
      | part w =>
          simp only [CurryExpr.shapeOf, hf] at h
          injection h with h
          exact ⟨w, rfl, h.symm⟩

/-- Inverting a branch shape: both sides have the
    branch's shape. -/
theorem CurryExpr.shapeOf_ite_inv {a b : SExpr}
    {t e : CurryExpr} {s : CurryShape}
    (h : (CurryExpr.ite a b t e).shapeOf = some s) :
    t.shapeOf = some s ∧ e.shapeOf = some s := by
  cases ht : t.shapeOf with
  | none => simp [CurryExpr.shapeOf, ht] at h
  | some u =>
      cases he : e.shapeOf with
      | none => simp [CurryExpr.shapeOf, ht, he] at h
      | some v =>
          by_cases huv : u = v
          · subst huv
            simp only [CurryExpr.shapeOf, ht, he] at h
            injection h with h
            exact ⟨congrArg some h,
              congrArg some h⟩
          · simp [CurryExpr.shapeOf, ht, he, huv] at h

/-- Inverting a let shape: the bound expression
    has a shape and the body has the let's shape. -/
theorem CurryExpr.shapeOf_letC_inv
    {a b : CurryExpr} {s : CurryShape}
    (h : (CurryExpr.letC a b).shapeOf = some s) :
    ∃ u, a.shapeOf = some u ∧ b.shapeOf = some s := by
  cases ha : a.shapeOf with
  | none => simp [CurryExpr.shapeOf, ha] at h
  | some u =>
      simp only [CurryExpr.shapeOf, ha] at h
      exact ⟨u, rfl, h⟩

/-- Inverting an addition shape: both operands are
    integer-shaped. -/
theorem CurryExpr.shapeOf_addC_inv
    {x y : CurryExpr} {s : CurryShape}
    (h : (CurryExpr.addC x y).shapeOf = some s) :
    x.shapeOf = some .int ∧
    y.shapeOf = some .int ∧ s = .int := by
  cases hx : x.shapeOf with
  | none => simp [CurryExpr.shapeOf, hx] at h
  | some u =>
      cases hy : y.shapeOf with
      | none => simp [CurryExpr.shapeOf, hx, hy] at h
      | some v =>
          cases u with
          | clos2 w =>
              simp [CurryExpr.shapeOf, hx, hy] at h
          | part w =>
              simp [CurryExpr.shapeOf, hx, hy] at h
          | int =>
              cases v with
              | clos2 w =>
                  simp [CurryExpr.shapeOf, hx, hy] at h
              | part w =>
                  simp [CurryExpr.shapeOf, hx, hy] at h
              | int =>
                  simp only [CurryExpr.shapeOf, hx, hy]
                    at h
                  injection h with h
                  exact ⟨rfl, rfl, h.symm⟩

/-- Shape soundness under a static shape and a
    well-shaped lambda table: a well-shaped curry
    expression that evaluates produces a value of
    exactly that shape, so compile-time capture
    widths, shuffle widths and parking widths match
    run-time slot counts.  By fuel induction, since
    a second application's body is a table entry,
    not a subexpression. -/
theorem curryEval_shapeOf {funcs : List CExpr}
    {lams : List KExpr} (hwf : LamWF lams) :
    ∀ (fuel : Nat) (env : List Int) (a : CurryExpr)
      (s : CurryShape) (v : CurryVal),
      a.shapeOf = some s →
      curryEval fuel funcs lams env a = some v →
      v.shape = s := by
  intro fuel
  induction fuel with
  | zero =>
      intro env a s v _ h
      simp [curryEval] at h
  | succ fuel ih =>
      intro env a s v hs h
      cases a with
      | ofS e =>
          simp only [curryEval] at h
          injection h with h
          subst h
          simp only [CurryExpr.shapeOf] at hs
          injection hs with hs
      | lam2 tag caps =>
          simp only [curryEval] at h
          injection h with h
          subst h
          simp only [CurryExpr.shapeOf] at hs
          injection hs with hs
          simp [CurryVal.shape, ← hs]
      | papp f arg =>
          obtain ⟨w, hf, rfl⟩ :=
            CurryExpr.shapeOf_papp_inv hs
          cases hfEval :
              curryEval fuel funcs lams env f with
          | none => simp [curryEval, hfEval] at h
          | some fv =>
              cases fv with
              | part tag arg1 caps =>
                  have hshape := ih env f (.clos2 w)
                    (.part tag arg1 caps) hf hfEval
                  simp [CurryVal.shape] at hshape
              | int n =>
                  have hshape := ih env f (.clos2 w)
                    (.int n) hf hfEval
                  simp [CurryVal.shape] at hshape
              | clos2 tag caps =>
                  have hcaplen : caps.length = w := by
                    have hshape := ih env f (.clos2 w)
                      (.clos2 tag caps) hf hfEval
                    simpa [CurryVal.shape] using hshape
                  simp only [curryEval, hfEval] at h
                  injection h with h
                  subst h
                  simp [CurryVal.shape, hcaplen]
      | app2 f arg =>
          obtain ⟨w, hf, rfl⟩ :=
            CurryExpr.shapeOf_app2_inv hs
          cases hfEval :
              curryEval fuel funcs lams env f with
          | none => simp [curryEval, hfEval] at h
          | some fv =>
              cases fv with
              | clos2 tag caps =>
                  have hshape := ih env f (.part w)
                    (.clos2 tag caps) hf hfEval
                  simp [CurryVal.shape] at hshape
              | int n =>
                  have hshape := ih env f (.part w)
                    (.int n) hf hfEval
                  simp [CurryVal.shape] at hshape
              | part tag arg1 caps =>
                  by_cases htag : 0 ≤ tag
                  · cases hbody : lams[tag.toNat]? with
                    | none =>
                        simp [curryEval, hfEval, htag,
                          hbody] at h
                    | some body =>
                        have hmem : body ∈ lams :=
                          List.mem_of_getElem? hbody
                        simp only [curryEval, hfEval,
                          ite_eq_left htag, hbody] at h
                        cases hk : kEval fuel funcs lams
                            (sEval env arg :: arg1 ::
                              caps) body with
                        | none =>
                            simp [hk] at h
                        | some kv =>
                            simp only [hk,
                              Option.bind_some] at h
                            have hkshape :
                                kv.shape = intKShape :=
                              kEval_shapeOf hwf fuel
                                (sEval env arg ::
                                  arg1 :: caps)
                                body intKShape kv
                                (hwf body hmem) hk
                            exact curryOfK_of_int_shape
                              h hkshape
                  · simp [curryEval, hfEval, htag] at h
      | ite a b t e =>
          obtain ⟨ht, he⟩ :=
            CurryExpr.shapeOf_ite_inv hs
          by_cases hlt : sEval env a < sEval env b
          · simp only [curryEval, ite_eq_left hlt] at h
            exact ih env t s v ht h
          · simp only [curryEval, ite_eq_right hlt] at h
            exact ih env e s v he h
      | letC a b =>
          obtain ⟨u, ha, hb⟩ :=
            CurryExpr.shapeOf_letC_inv hs
          cases haEval :
              curryEval fuel funcs lams env a with
          | none => simp [curryEval, haEval] at h
          | some w =>
              simp only [curryEval, haEval] at h
              exact ih ((currySlots w).reverse ++ env)
                b s v hb h
      | clos2Var i w =>
          simp only [curryEval] at h
          injection h with h
          subst h
          simp only [CurryExpr.shapeOf] at hs
          injection hs with hs
          simp [CurryVal.shape, envRange_length, ← hs]
      | partVar i w =>
          simp only [curryEval] at h
          injection h with h
          subst h
          simp only [CurryExpr.shapeOf] at hs
          injection hs with hs
          simp [CurryVal.shape, envRange_length, ← hs]
      | addC x y =>
          obtain ⟨hx, hy, rfl⟩ :=
            CurryExpr.shapeOf_addC_inv hs
          cases hxEval :
              curryEval fuel funcs lams env x with
          | none => simp [curryEval, hxEval] at h
          | some xv =>
              cases hyEval :
                  curryEval fuel funcs lams env y with
              | none =>
                  simp [curryEval, hxEval, hyEval] at h
              | some yv =>
                  have hxs := ih env x .int xv
                    hx hxEval
                  have hys := ih env y .int yv
                    hy hyEval
                  obtain ⟨m, rfl, -⟩ :=
                    CurryVal.eq_int_of_shape hxs
                  obtain ⟨n, rfl, -⟩ :=
                    CurryVal.eq_int_of_shape hys
                  simp only [curryEval, hxEval, hyEval]
                    at h
                  injection h with h
                  subst h
                  rfl

/-- The partial-application slot shuffle: park the
    `w + 2` stack slots `arg1 :: tag ::
    captures.reverse` in the environment, reload
    them in partial-value layout `tag ::
    captures.reverse ++ [arg1]`, and unbind, so the
    environment is restored.  No new machine
    instruction: binds, loads and unbinds only. -/
def curryShuffle (w : Nat) : List KInstr :=
  ((List.replicate (w + 2) (.base .bind)).map
      CInstr.toK) ++
    ([.base (.load (w + 1))] ++
      ((loadSeq 0 w).map CInstr.toK ++
        ([.base (.load w)] ++
          (List.replicate (w + 2)
            (.base .unbind)).map CInstr.toK)))

theorem curryShuffle_length (w : Nat) :
    (curryShuffle w).length = 3 * w + 6 := by
  simp [curryShuffle, loadSeq_length]
  omega

/-- One embedded load in the closure machine:
    push the environment slot, reading 0 past the
    end exactly as `load` does. -/
theorem kSteps_load_one {funcs : List CExpr}
    {lams : List (List KInstr)} (i : Nat)
    (code : List KInstr) (pc : Nat)
    (env stack : List Int) (frames : List KFrame)
    (hseg : SegK code pc [.base (.load i)]) :
    KSteps ((compileFuncs funcs).map
        (List.map CInstr.toK)) lams
      ⟨code, pc, env, stack, frames⟩
      ⟨code, pc + 1, env, env.getD i 0 :: stack,
        frames⟩ := by
  have hhead := hseg.head
  exact KSteps.one (by
    simp [kStep, hhead, execInstr])

/-- Shuffle preservation: for every capture width,
    tag, captures of that width, stored argument,
    environment, caller stack, frame stack and code
    placement, the shuffle turns the
    closure-plus-argument stack layout into the
    partial value's layout, environment and frames
    restored. -/
theorem curryShuffle_preserves {funcs : List CExpr}
    {lams : List (List KInstr)} {w : Nat}
    {tag arg1 : Int} {caps : List Int}
    (hcaplen : caps.length = w)
    (code : List KInstr) (pc : Nat)
    (env stack : List Int) (frames : List KFrame)
    (hseg : SegK code pc (curryShuffle w)) :
    KSteps ((compileFuncs funcs).map
        (List.map CInstr.toK)) lams
      ⟨code, pc, env,
        arg1 :: tag :: caps.reverse ++ stack,
        frames⟩
      ⟨code, pc + (curryShuffle w).length, env,
        currySlots (.part tag arg1 caps) ++ stack,
        frames⟩ := by
  have hseg' : SegK code pc
      (((List.replicate (w + 2) (.base .bind)).map
          CInstr.toK) ++
        ([.base (.load (w + 1))] ++
          ((loadSeq 0 w).map CInstr.toK ++
            ([.base (.load w)] ++
              (List.replicate (w + 2)
                (.base .unbind)).map
                CInstr.toK)))) := hseg
  have hxslen :
      (arg1 :: tag :: caps.reverse).length = w + 2 := by
    simp [hcaplen]
  have h1 := kSteps_binds (funcs := funcs)
    (lams := lams) (w + 2)
    (arg1 :: tag :: caps.reverse) hxslen code pc env
    stack frames (hseg'.append_left _)
  have henv1 :
      (arg1 :: tag :: caps.reverse).reverse ++ env =
        caps ++ [tag, arg1] ++ env := by
    simp [List.reverse_cons, List.append_assoc]
  rw [henv1] at h1
  have hsegRest := hseg'.append_right
    ([.base (.load (w + 1))] ++
      ((loadSeq 0 w).map CInstr.toK ++
        ([.base (.load w)] ++
          (List.replicate (w + 2)
            (.base .unbind)).map CInstr.toK)))
  simp only [List.length_map,
    List.length_replicate] at hsegRest
  have hget := curry_parked_getD env tag arg1 caps
  rw [hcaplen] at hget
  have h2 := kSteps_load_one (funcs := funcs)
    (lams := lams) (w + 1) code (pc + (w + 2))
    (caps ++ [tag, arg1] ++ env) stack frames
    (hsegRest.append_left _)
  rw [hget.2] at h2
  have hsegRest2 := (hsegRest.append_right
    ((loadSeq 0 w).map CInstr.toK ++
      ([.base (.load w)] ++
        (List.replicate (w + 2)
          (.base .unbind)).map CInstr.toK)))
  simp only [List.length_singleton] at hsegRest2
  have h3 := kSteps_loadSeq_range (funcs := funcs)
    (lams := lams) w 0 code (pc + (w + 2) + 1)
    (caps ++ [tag, arg1] ++ env) (arg1 :: stack)
    frames (hsegRest2.append_left _)
  have hrange :
      envRange (caps ++ [tag, arg1] ++ env) 0 w =
        caps := by
    have h := envRange_append
      ([tag, arg1] ++ env) caps
    rw [hcaplen] at h
    simpa [List.append_assoc] using h
  rw [hrange] at h3
  have hsegRest3 := (hsegRest2.append_right
    ([.base (.load w)] ++
      (List.replicate (w + 2)
        (.base .unbind)).map CInstr.toK))
  simp only [List.length_map, loadSeq_length]
    at hsegRest3
  have h4 := kSteps_load_one (funcs := funcs)
    (lams := lams) w code (pc + (w + 2) + 1 + w)
    (caps ++ [tag, arg1] ++ env)
    (caps.reverse ++ arg1 :: stack) frames
    (hsegRest3.append_left _)
  rw [hget.1] at h4
  have hsegUnbind := (hsegRest3.append_right
    ((List.replicate (w + 2)
      (.base .unbind)).map CInstr.toK))
  simp only [List.length_singleton] at hsegUnbind
  have h5 := kSteps_unbinds (funcs := funcs)
    (lams := lams) (w + 2) (caps ++ [tag, arg1])
    (by simp [hcaplen]) code
    (pc + (w + 2) + 1 + w + 1) env
    (tag :: caps.reverse ++ arg1 :: stack) frames
    hsegUnbind
  have henv2 :
      (caps ++ [tag, arg1]) ++ env =
        caps ++ [tag, arg1] ++ env := by
    simp [List.append_assoc]
  rw [henv2] at h5
  have hsteps := KSteps.trans h1
    (KSteps.trans h2
      (KSteps.trans h3
        (KSteps.trans h4 h5)))
  have hpc : pc + (w + 2) + 1 + w + 1 + (w + 2) =
      pc + (curryShuffle w).length := by
    rw [curryShuffle_length]
    omega
  rw [hpc] at hsteps
  have hstack :
      tag :: caps.reverse ++ arg1 :: stack =
        currySlots (.part tag arg1 caps) ++ stack := by
    simp [currySlots, List.append_assoc]
  rw [hstack] at hsteps
  exact hsteps

/-- Compilation: a scalar leaf is its embedded
    straight-line segment; creation builds the
    captures then pushes the tag, as in the closure
    layer; partial application builds the closure,
    then the first argument, then shuffles the
    slots into partial-value layout; the second
    application builds the partial value, then the
    second argument, then dispatches indirectly
    with capture width `w + 1` (captures plus the
    stored argument); a branch is the existing
    compare-and-jump over the two compiled sides; a
    let parks the bound value's slots in the
    environment while the body runs and unbinds
    them after; `clos2Var`/`partVar` reload the
    parked slots; addition is the base add. -/
def compileCurry : CurryExpr → List KInstr
  | .ofS e =>
      ((compile e).map CInstr.base).map CInstr.toK
  | .lam2 tag caps =>
      compileCaps caps ++ [.base (.push (tag : Int))]
  | .papp f arg =>
      compileCurry f ++
        (((compile arg).map CInstr.base).map
            CInstr.toK ++
          curryShuffle f.clos2Width)
  | .app2 f arg =>
      compileCurry f ++
        (((compile arg).map CInstr.base).map
            CInstr.toK ++
          [.callInd (f.partWidth + 1)])
  | .ite a b t e =>
      (((compile a).map CInstr.base).map CInstr.toK ++
        ((compile b).map CInstr.base).map
          CInstr.toK) ++
        ([.jumpIfLtFwd ((compileCurry e).length + 1)] ++
          (compileCurry e ++
            ([.jumpFwd (compileCurry t).length] ++
              compileCurry t)))
  | .letC a b =>
      compileCurry a ++
        ((List.replicate a.widthOf
            (.base .bind)).map CInstr.toK ++
          (compileCurry b ++
            (List.replicate a.widthOf
              (.base .unbind)).map CInstr.toK))
  | .clos2Var i w =>
      (loadSeq i w).map CInstr.toK ++
        [.base (.load (i + w))]
  | .partVar i w =>
      [.base (.load i)] ++
        ((loadSeq (i + 1) w).map CInstr.toK ++
          [.base (.load (i + w + 1))])
  | .addC x y =>
      compileCurry x ++ (compileCurry y ++ [.base .add])

/-- Curry preservation: a well-shaped compiled
    curry expression, placed anywhere, steps to
    just past itself with exactly the source value's
    slots pushed and environment/frames restored,
    whenever the source evaluates within its fuel
    and the lambda table is well-shaped.  By fuel
    induction: a second application's body is a
    closure-layer table entry evaluated at one less
    fuel, entered by the indirect dispatch and left
    by `ret`, its preservation the closure layer's
    own theorem. -/
theorem compileCurry_preserves {funcs : List CExpr}
    {lams : List KExpr} (hwf : LamWF lams) :
    ∀ (fuel : Nat) (env : List Int) (a : CurryExpr)
      (v : CurryVal),
      a.shapeOf = some v.shape →
      curryEval fuel funcs lams env a = some v →
      ∀ (code : List KInstr) (pc : Nat)
        (stack : List Int) (frames : List KFrame),
        SegK code pc (compileCurry a) →
        KSteps ((compileFuncs funcs).map
            (List.map CInstr.toK)) (compileLams lams)
          ⟨code, pc, env, stack, frames⟩
          ⟨code, pc + (compileCurry a).length, env,
            currySlots v ++ stack, frames⟩ := by
  intro fuel
  induction fuel with
  | zero =>
      intro env a v _ h
      simp [curryEval] at h
  | succ fuel ih =>
      intro env a v hs h code pc stack frames hseg
      cases a with
      | ofS e =>
          simp only [curryEval] at h
          injection h with h
          subst h
          have hsteps := kSteps_base_segment
            (funcs := funcs)
            (lams := compileLams lams) e code pc env
            stack frames hseg
          simpa [compileCurry, currySlots] using hsteps
      | lam2 tag caps =>
          simp only [curryEval] at h
          injection h with h
          subst h
          have hseg' : SegK code pc
              (compileCaps caps ++
                [.base (.push (tag : Int))]) := hseg
          have h1 := compileCaps_preserves
            (funcs := funcs)
            (lams := compileLams lams) caps code pc
            env stack frames (hseg'.append_left _)
          have hhead := (hseg'.append_right
            [.base (.push (tag : Int))]).head
          have hstep : kStep
              ((compileFuncs funcs).map
                (List.map CInstr.toK))
              (compileLams lams)
              ⟨code, pc + (compileCaps caps).length,
                env,
                (caps.map (sEval env)).reverse ++
                  stack, frames⟩ =
              some ⟨code,
                pc + (compileCaps caps).length + 1,
                env,
                (tag : Int) ::
                  (caps.map (sEval env)).reverse ++
                    stack, frames⟩ := by
            simp [kStep, hhead, execInstr]
          have hsteps := KSteps.trans h1
            (KSteps.one hstep)
          have hpc : pc + (compileCaps caps).length +
                1 =
              pc + (compileCurry
                (.lam2 tag caps)).length := by
            simp only [compileCurry,
              List.length_append,
              List.length_singleton]
            omega
          rw [hpc] at hsteps
          simpa [currySlots] using hsteps
      | papp f arg =>
          obtain ⟨w, hfshape, hvshape⟩ :=
            CurryExpr.shapeOf_papp_inv hs
          cases hfEval :
              curryEval fuel funcs lams env f with
          | none => simp [curryEval, hfEval] at h
          | some fv =>
              cases fv with
              | part tag arg1 caps =>
                  have hshape := curryEval_shapeOf hwf
                    fuel env f (.clos2 w)
                    (.part tag arg1 caps) hfshape
                    hfEval
                  simp [CurryVal.shape] at hshape
              | int n =>
                  have hshape := curryEval_shapeOf hwf
                    fuel env f (.clos2 w) (.int n)
                    hfshape hfEval
                  simp [CurryVal.shape] at hshape
              | clos2 tag caps =>
                  simp only [curryEval, hfEval] at h
                  injection h with h
                  subst h
                  have hcaplen : caps.length = w := by
                    have hshape := curryEval_shapeOf
                      hwf fuel env f (.clos2 w)
                      (.clos2 tag caps) hfshape hfEval
                    simpa [CurryVal.shape] using hshape
                  have hwidth : f.clos2Width = w := by
                    simp [CurryExpr.clos2Width, hfshape]
                  have hseg' : SegK code pc
                      (compileCurry f ++
                        (((compile arg).map
                            CInstr.base).map
                            CInstr.toK ++
                          curryShuffle
                            f.clos2Width)) := hseg
                  have h1 := ih env f
                    (.clos2 tag caps)
                    (by rw [hfshape]
                        simp [CurryVal.shape, hcaplen])
                    hfEval code pc stack frames
                    (hseg'.append_left _)
                  have hsegArg := (hseg'.append_right
                    (((compile arg).map
                        CInstr.base).map CInstr.toK ++
                      curryShuffle f.clos2Width))
                  have h2 := kSteps_base_segment
                    (funcs := funcs)
                    (lams := compileLams lams) arg
                    code (pc + (compileCurry f).length)
                    env
                    (currySlots (.clos2 tag caps) ++
                      stack) frames
                    (hsegArg.append_left _)
                  have hsegShuffle :=
                    (hsegArg.append_right
                      (curryShuffle f.clos2Width))
                  simp only [List.length_map]
                    at hsegShuffle
                  rw [hwidth] at hsegShuffle
                  have h3 := curryShuffle_preserves
                    (funcs := funcs)
                    (lams := compileLams lams)
                    (tag := tag)
                    (arg1 := sEval env arg)
                    hcaplen code
                    (pc + (compileCurry f).length +
                      (compile arg).length)
                    env stack frames hsegShuffle
                  have hstack :
                      sEval env arg ::
                          (currySlots
                            (.clos2 tag caps) ++
                          stack) =
                        sEval env arg :: tag ::
                          caps.reverse ++ stack := by
                    simp [currySlots]
                  rw [hstack] at h2
                  have hsteps := KSteps.trans h1
                    (KSteps.trans h2 h3)
                  have hpc :
                      pc + (compileCurry f).length +
                          (compile arg).length +
                          (curryShuffle w).length =
                        pc + (compileCurry
                          (.papp f arg)).length := by
                    simp only [compileCurry,
                      List.length_append,
                      List.length_map, hwidth]
                    omega
                  rw [hpc] at hsteps
                  exact hsteps
      | app2 f arg =>
          obtain ⟨w, hfshape, hvshape⟩ :=
            CurryExpr.shapeOf_app2_inv hs
          cases hfEval :
              curryEval fuel funcs lams env f with
          | none => simp [curryEval, hfEval] at h
          | some fv =>
              cases fv with
              | clos2 tag caps =>
                  have hshape := curryEval_shapeOf hwf
                    fuel env f (.part w)
                    (.clos2 tag caps) hfshape hfEval
                  simp [CurryVal.shape] at hshape
              | int n =>
                  have hshape := curryEval_shapeOf hwf
                    fuel env f (.part w) (.int n)
                    hfshape hfEval
                  simp [CurryVal.shape] at hshape
              | part tag arg1 caps =>
                  by_cases htag : 0 ≤ tag
                  · cases hbody : lams[tag.toNat]? with
                    | none =>
                        simp [curryEval, hfEval, htag,
                          hbody] at h
                    | some body =>
                        simp only [curryEval, hfEval,
                          ite_eq_left htag, hbody] at h
                        cases hk : kEval fuel funcs lams
                            (sEval env arg :: arg1 ::
                              caps) body with
                        | none => simp [hk] at h
                        | some kv =>
                            simp only [hk,
                              Option.bind_some] at h
                            have hmem : body ∈ lams :=
                              List.mem_of_getElem? hbody
                            have hkshape :
                                kv.shape = intKShape :=
                              kEval_shapeOf hwf fuel
                                (sEval env arg ::
                                  arg1 :: caps)
                                body intKShape kv
                                (hwf body hmem) hk
                            obtain ⟨n, rfl, hkslots⟩ :=
                              KVal.eq_int_of_shape
                                hkshape
                            simp [curryOfK] at h
                            subst h
                            have hcaplen :
                                caps.length = w := by
                              have hshape :=
                                curryEval_shapeOf hwf
                                  fuel env f (.part w)
                                  (.part tag arg1 caps)
                                  hfshape hfEval
                              simpa [CurryVal.shape]
                                using hshape
                            have hwidth :
                                f.partWidth = w := by
                              simp [CurryExpr.partWidth,
                                hfshape]
                            have hseg' : SegK code pc
                                (compileCurry f ++
                                  (((compile arg).map
                                      CInstr.base).map
                                      CInstr.toK ++
                                    [.callInd
                                      (f.partWidth +
                                        1)])) := hseg
                            have h1 := ih env f
                              (.part tag arg1 caps)
                              (by rw [hfshape]
                                  simp [CurryVal.shape,
                                    hcaplen])
                              hfEval code pc stack
                              frames
                              (hseg'.append_left _)
                            have hsegArg :=
                              (hseg'.append_right
                                (((compile arg).map
                                    CInstr.base).map
                                    CInstr.toK ++
                                  [.callInd
                                    (f.partWidth +
                                      1)]))
                            have h2 :=
                              kSteps_base_segment
                                (funcs := funcs)
                                (lams :=
                                  compileLams lams)
                                arg code
                                (pc +
                                  (compileCurry
                                    f).length)
                                env
                                (currySlots
                                    (.part tag arg1
                                      caps) ++
                                  stack) frames
                                (hsegArg.append_left _)
                            have hhead :=
                              (hsegArg.append_right
                                [.callInd
                                  (f.partWidth +
                                    1)]).head
                            simp only [List.length_map]
                              at hhead
                            have hsplit :
                                caps.reverse ++
                                    arg1 :: stack =
                                  (caps.reverse ++
                                    [arg1]) ++
                                    stack := by
                              simp [List.append_assoc]
                            have htake :
                                (caps.reverse ++
                                    arg1 :: stack).take
                                    (w + 1) =
                                  caps.reverse ++
                                    [arg1] := by
                              have hlen :
                                  (caps.reverse ++
                                      [arg1]).length =
                                    w + 1 := by
                                simp [hcaplen]
                              rw [hsplit, ← hlen]
                              exact List.take_left
                            have hdrop :
                                (caps.reverse ++
                                    arg1 :: stack).drop
                                    (w + 1) =
                                  stack := by
                              have hlen :
                                  (caps.reverse ++
                                      [arg1]).length =
                                    w + 1 := by
                                simp [hcaplen]
                              rw [hsplit, ← hlen]
                              exact List.drop_left
                            have hstep : kStep
                                ((compileFuncs
                                    funcs).map
                                  (List.map
                                    CInstr.toK))
                                (compileLams lams)
                                ⟨code,
                                  pc +
                                    (compileCurry
                                      f).length +
                                    (compile
                                      arg).length,
                                  env,
                                  sEval env arg ::
                                    currySlots
                                      (.part tag
                                        arg1 caps) ++
                                    stack, frames⟩ =
                                some
                                  ⟨compileK body ++
                                      [.ret], 0,
                                    sEval env arg ::
                                      arg1 :: caps,
                                    stack,
                                    ⟨code,
                                      pc +
                                        (compileCurry
                                          f).length +
                                        (compile
                                          arg).length +
                                        1, env⟩ ::
                                      frames⟩ := by
                              have hrev :
                                  (caps.reverse ++
                                      [arg1]).reverse =
                                    arg1 :: caps := by
                                simp [List.reverse_append]
                              simp [kStep, hhead,
                                currySlots, hwidth,
                                htake, hdrop, hrev,
                                compileLams_get hbody,
                                htag, hcaplen,
                                List.append_assoc]
                            have h3 :=
                              compileK_preserves hwf
                                fuel
                                (sEval env arg ::
                                  arg1 :: caps)
                                body
                                (.ofV (.ofD (.ofN
                                  (.int n))))
                                (by
                                  rw [hwf body hmem]
                                  rfl)
                                hk
                                (compileK body ++
                                  [.ret]) 0 stack
                                (⟨code,
                                  pc +
                                    (compileCurry
                                      f).length +
                                    (compile
                                      arg).length +
                                    1, env⟩ :: frames)
                                ((SegK.self
                                  (compileK body ++
                                    [.ret])).append_left
                                  _)
                            simp only [Nat.zero_add]
                              at h3
                            have hret : kStep
                                ((compileFuncs
                                    funcs).map
                                  (List.map
                                    CInstr.toK))
                                (compileLams lams)
                                ⟨compileK body ++
                                    [.ret],
                                  (compileK
                                    body).length,
                                  sEval env arg ::
                                    arg1 :: caps,
                                  kSlots
                                      (.ofV (.ofD
                                        (.ofN
                                          (.int n)))) ++
                                    stack,
                                  ⟨code,
                                    pc +
                                      (compileCurry
                                        f).length +
                                      (compile
                                        arg).length +
                                      1, env⟩ ::
                                    frames⟩ =
                                some ⟨code,
                                  pc +
                                    (compileCurry
                                      f).length +
                                    (compile
                                      arg).length +
                                    1, env,
                                  kSlots
                                      (.ofV (.ofD
                                        (.ofN
                                          (.int n)))) ++
                                    stack, frames⟩ := by
                              simp [kStep]
                            have hsteps :=
                              KSteps.trans h1
                                (KSteps.trans h2
                                  (KSteps.trans
                                    (KSteps.one
                                      hstep)
                                    (KSteps.trans h3
                                      (KSteps.one
                                        hret))))
                            have hpc :
                                pc +
                                    (compileCurry
                                      f).length +
                                    (compile
                                      arg).length +
                                    1 =
                                  pc + (compileCurry
                                    (.app2 f
                                      arg)).length := by
                              simp only [compileCurry,
                                List.length_append,
                                List.length_singleton,
                                List.length_map]
                              omega
                            rw [hpc] at hsteps
                            simpa [currySlots, kSlots,
                              vSlots, dSlots, nSlots]
                              using hsteps
                  · simp [curryEval, hfEval, htag] at h
      | ite a b t e =>
          obtain ⟨ht, he⟩ :=
            CurryExpr.shapeOf_ite_inv hs
          have hseg' : SegK code pc
              ((((compile a).map CInstr.base).map
                  CInstr.toK ++
                ((compile b).map CInstr.base).map
                  CInstr.toK) ++
                ([.jumpIfLtFwd
                    ((compileCurry e).length + 1)] ++
                  (compileCurry e ++
                    ([.jumpFwd
                        (compileCurry t).length] ++
                      compileCurry t)))) := hseg
          have hsegCond := hseg'.append_left _
          have h1 := kSteps_base_segment
            (funcs := funcs)
            (lams := compileLams lams) a code pc env
            stack frames (hsegCond.append_left _)
          have hsegB := hsegCond.append_right
            (((compile b).map CInstr.base).map
              CInstr.toK)
          simp only [List.length_map] at hsegB
          have h2 := kSteps_base_segment
            (funcs := funcs)
            (lams := compileLams lams) b code
            (pc + (compile a).length) env
            (sEval env a :: stack) frames hsegB
          have hsegRest := hseg'.append_right
            ([.jumpIfLtFwd
                ((compileCurry e).length + 1)] ++
              (compileCurry e ++
                ([.jumpFwd (compileCurry t).length] ++
                  compileCurry t)))
          simp only [List.length_append,
            List.length_map] at hsegRest
          have hhead : code[pc + (compile a).length +
                (compile b).length]? =
              some (.jumpIfLtFwd
                ((compileCurry e).length + 1)) := by
            have h := hsegRest.head
            have hpc : pc + (compile a).length +
                  (compile b).length =
                pc + ((compile a).length +
                  (compile b).length) := by omega
            rw [hpc]
            exact h
          by_cases hlt : sEval env a < sEval env b
          · simp only [curryEval, ite_eq_left hlt] at h
            have hstep : kStep
                ((compileFuncs funcs).map
                  (List.map CInstr.toK))
                (compileLams lams)
                ⟨code,
                  pc + (compile a).length +
                    (compile b).length, env,
                  sEval env b :: sEval env a :: stack,
                  frames⟩ =
                some ⟨code,
                  pc + (compile a).length +
                    (compile b).length + 1 +
                    ((compileCurry e).length + 1), env,
                  stack, frames⟩ := by
              simp [kStep, hhead, hlt]
            have hsegT := (hsegRest.tail.append_right
              ([.jumpFwd (compileCurry t).length] ++
                compileCurry t)).append_right
              (compileCurry t)
            simp only [List.length_singleton] at hsegT
            have h3 := ih env t v ht h code
              (pc + (compile a).length +
                (compile b).length + 1 +
                ((compileCurry e).length + 1)) stack
              frames (by
                have hpc : pc + (compile a).length +
                      (compile b).length + 1 +
                      ((compileCurry e).length + 1) =
                    pc + ((compile a).length +
                      (compile b).length) + 1 +
                      (compileCurry e).length + 1 := by
                  omega
                rw [hpc]
                exact hsegT)
            have hsteps := KSteps.trans h1
              (KSteps.trans h2
                (KSteps.trans (KSteps.one hstep) h3))
            have hpc : pc + (compile a).length +
                  (compile b).length + 1 +
                  ((compileCurry e).length + 1) +
                  (compileCurry t).length =
                pc + (compileCurry
                  (.ite a b t e)).length := by
              simp [compileCurry, List.length_append]
              omega
            rw [hpc] at hsteps
            exact hsteps
          · simp only [curryEval, ite_eq_right hlt] at h
            have hstep : kStep
                ((compileFuncs funcs).map
                  (List.map CInstr.toK))
                (compileLams lams)
                ⟨code,
                  pc + (compile a).length +
                    (compile b).length, env,
                  sEval env b :: sEval env a :: stack,
                  frames⟩ =
                some ⟨code,
                  pc + (compile a).length +
                    (compile b).length + 1, env,
                  stack, frames⟩ := by
              simp [kStep, hhead, hlt]
            have hsegE := hsegRest.tail.append_left
              (compileCurry e)
            have h3 := ih env e v he h code
              (pc + (compile a).length +
                (compile b).length + 1) stack frames
              (by
                have hpc : pc + (compile a).length +
                      (compile b).length + 1 =
                    pc + ((compile a).length +
                      (compile b).length) + 1 := by
                  omega
                rw [hpc]
                exact hsegE)
            have hsegJump := (hsegRest.tail.append_right
              ([.jumpFwd (compileCurry t).length] ++
                compileCurry t)).head
            have hjump : kStep
                ((compileFuncs funcs).map
                  (List.map CInstr.toK))
                (compileLams lams)
                ⟨code,
                  pc + (compile a).length +
                    (compile b).length + 1 +
                    (compileCurry e).length, env,
                  currySlots v ++ stack, frames⟩ =
                some ⟨code,
                  pc + (compile a).length +
                    (compile b).length + 1 +
                    (compileCurry e).length + 1 +
                    (compileCurry t).length, env,
                  currySlots v ++ stack, frames⟩ := by
              have hsegJump' :
                  code[pc + (compile a).length +
                      (compile b).length + 1 +
                      (compileCurry e).length]? =
                    some (.jumpFwd
                      (compileCurry t).length) := by
                have hpc : pc + (compile a).length +
                      (compile b).length + 1 +
                      (compileCurry e).length =
                    pc + ((compile a).length +
                      (compile b).length) + 1 +
                      (compileCurry e).length := by omega
                rw [hpc]
                exact hsegJump
              simp [kStep, hsegJump']
            have hsteps := KSteps.trans h1
              (KSteps.trans h2
                (KSteps.trans (KSteps.one hstep)
                  (KSteps.trans h3
                    (KSteps.one hjump))))
            have hpc : pc + (compile a).length +
                  (compile b).length + 1 +
                  (compileCurry e).length + 1 +
                  (compileCurry t).length =
                pc + (compileCurry
                  (.ite a b t e)).length := by
              simp [compileCurry, List.length_append]
              omega
            rw [hpc] at hsteps
            exact hsteps
      | letC a b =>
          obtain ⟨u, ha, hb⟩ :=
            CurryExpr.shapeOf_letC_inv hs
          cases haEval :
              curryEval fuel funcs lams env a with
          | none => simp [curryEval, haEval] at h
          | some w =>
              simp only [curryEval, haEval] at h
              have hwshape : w.shape = u :=
                curryEval_shapeOf hwf fuel env a u w ha
                  haEval
              have hwidth : a.widthOf = u.width := by
                simp [CurryExpr.widthOf, ha]
              have hlen : (currySlots w).length =
                  a.widthOf := by
                rw [currySlots_length, hwshape, hwidth]
              have hseg' : SegK code pc
                  (compileCurry a ++
                    ((List.replicate a.widthOf
                        (.base .bind)).map
                        CInstr.toK ++
                      (compileCurry b ++
                        (List.replicate a.widthOf
                          (.base .unbind)).map
                          CInstr.toK))) := hseg
              have h1 := ih env a w
                (by rw [ha, hwshape]) haEval code pc
                stack frames (hseg'.append_left _)
              have hsegRest := hseg'.append_right
                ((List.replicate a.widthOf
                    (.base .bind)).map CInstr.toK ++
                  (compileCurry b ++
                    (List.replicate a.widthOf
                      (.base .unbind)).map
                      CInstr.toK))
              have h2 := kSteps_binds
                (funcs := funcs)
                (lams := compileLams lams) a.widthOf
                (currySlots w) hlen code
                (pc + (compileCurry a).length) env stack
                frames (hsegRest.append_left _)
              have hsegB := (hsegRest.append_right
                (compileCurry b ++
                  (List.replicate a.widthOf
                    (.base .unbind)).map
                    CInstr.toK)).append_left _
              simp only [List.length_map,
                List.length_replicate] at hsegB
              have h3 := ih
                ((currySlots w).reverse ++ env) b v hb h
                code
                (pc + (compileCurry a).length +
                  a.widthOf)
                stack frames hsegB
              have hsegUnbind := (hsegRest.append_right
                (compileCurry b ++
                  (List.replicate a.widthOf
                    (.base .unbind)).map
                    CInstr.toK)).append_right
                ((List.replicate a.widthOf
                    (.base .unbind)).map CInstr.toK)
              simp only [List.length_map,
                List.length_replicate] at hsegUnbind
              have h4 := kSteps_unbinds
                (funcs := funcs)
                (lams := compileLams lams) a.widthOf
                (currySlots w).reverse
                (by simp [hlen]) code
                (pc + (compileCurry a).length +
                  a.widthOf + (compileCurry b).length)
                env (currySlots v ++ stack) frames
                hsegUnbind
              have hsteps := KSteps.trans h1
                (KSteps.trans h2
                  (KSteps.trans h3 h4))
              have hpc : pc + (compileCurry a).length +
                    a.widthOf + (compileCurry b).length +
                    a.widthOf =
                  pc + (compileCurry
                    (.letC a b)).length := by
                simp [compileCurry, List.length_append]
                omega
              rw [hpc] at hsteps
              exact hsteps
      | clos2Var i w =>
          simp only [curryEval] at h
          injection h with h
          subst h
          have hseg' : SegK code pc
              ((loadSeq i w).map CInstr.toK ++
                [.base (.load (i + w))]) := hseg
          have h1 := kSteps_loadSeq_range
            (funcs := funcs)
            (lams := compileLams lams) w i code pc env
            stack frames (hseg'.append_left _)
          have hhead := (hseg'.append_right
            [.base (.load (i + w))]).head
          simp only [List.length_map, loadSeq_length]
            at hhead
          have hstep : kStep
              ((compileFuncs funcs).map
                (List.map CInstr.toK))
              (compileLams lams)
              ⟨code, pc + w, env,
                (envRange env i w).reverse ++ stack,
                frames⟩ =
              some ⟨code, pc + w + 1, env,
                env.getD (i + w) 0 ::
                  (envRange env i w).reverse ++ stack,
                frames⟩ := by
            simp [kStep, hhead, execInstr]
          have hsteps := KSteps.trans h1
            (KSteps.one hstep)
          have hpc : pc + w + 1 =
              pc + (compileCurry
                (.clos2Var i w)).length := by
            simp only [compileCurry,
              List.length_append,
              List.length_singleton, List.length_map,
              loadSeq_length]
            omega
          rw [hpc] at hsteps
          simpa [currySlots] using hsteps
      | partVar i w =>
          simp only [curryEval] at h
          injection h with h
          subst h
          have hseg' : SegK code pc
              ([.base (.load i)] ++
                ((loadSeq (i + 1) w).map CInstr.toK ++
                  [.base (.load (i + w + 1))])) := hseg
          have h1 := kSteps_load_one (funcs := funcs)
            (lams := compileLams lams) i code pc env
            stack frames (hseg'.append_left _)
          have hsegRest := hseg'.append_right
            ((loadSeq (i + 1) w).map CInstr.toK ++
              [.base (.load (i + w + 1))])
          simp only [List.length_singleton] at hsegRest
          have h2 := kSteps_loadSeq_range
            (funcs := funcs)
            (lams := compileLams lams) w (i + 1) code
            (pc + 1) env (env.getD i 0 :: stack) frames
            (hsegRest.append_left _)
          have hhead := (hsegRest.append_right
            [.base (.load (i + w + 1))]).head
          simp only [List.length_map, loadSeq_length]
            at hhead
          have hstep : kStep
              ((compileFuncs funcs).map
                (List.map CInstr.toK))
              (compileLams lams)
              ⟨code, pc + 1 + w, env,
                (envRange env (i + 1) w).reverse ++
                  env.getD i 0 :: stack, frames⟩ =
              some ⟨code, pc + 1 + w + 1, env,
                env.getD (i + w + 1) 0 ::
                  (envRange env (i + 1) w).reverse ++
                  env.getD i 0 :: stack, frames⟩ := by
            simp [kStep, hhead, execInstr]
          have hsteps := KSteps.trans h1
            (KSteps.trans h2 (KSteps.one hstep))
          have hpc : pc + 1 + w + 1 =
              pc + (compileCurry
                (.partVar i w)).length := by
            simp only [compileCurry,
              List.length_append,
              List.length_singleton, List.length_map,
              loadSeq_length]
            omega
          rw [hpc] at hsteps
          have hstack :
              env.getD (i + w + 1) 0 ::
                  (envRange env (i + 1) w).reverse ++
                  env.getD i 0 :: stack =
                currySlots
                    (.part (env.getD (i + w + 1) 0)
                      (env.getD i 0)
                      (envRange env (i + 1) w)) ++
                  stack := by
            simp [currySlots, List.append_assoc]
          rw [hstack] at hsteps
          exact hsteps
      | addC x y =>
          obtain ⟨hx, hy, hvshape⟩ :=
            CurryExpr.shapeOf_addC_inv hs
          cases hxEval :
              curryEval fuel funcs lams env x with
          | none => simp [curryEval, hxEval] at h
          | some xv =>
              cases hyEval :
                  curryEval fuel funcs lams env y with
              | none =>
                  simp [curryEval, hxEval, hyEval] at h
              | some yv =>
                  have hxs := curryEval_shapeOf hwf fuel
                    env x .int xv hx hxEval
                  have hys := curryEval_shapeOf hwf fuel
                    env y .int yv hy hyEval
                  obtain ⟨m, rfl, hmslots⟩ :=
                    CurryVal.eq_int_of_shape hxs
                  obtain ⟨n, rfl, hnslots⟩ :=
                    CurryVal.eq_int_of_shape hys
                  simp only [curryEval, hxEval, hyEval]
                    at h
                  injection h with h
                  subst h
                  have hseg' : SegK code pc
                      (compileCurry x ++
                        (compileCurry y ++
                          [.base .add])) := hseg
                  have h1 := ih env x (.int m) hx
                    hxEval code pc stack frames
                    (hseg'.append_left _)
                  have hsegRest := hseg'.append_right
                    (compileCurry y ++ [.base .add])
                  have h2 := ih env y (.int n) hy
                    hyEval code
                    (pc + (compileCurry x).length)
                    (currySlots (.int m) ++ stack)
                    frames (hsegRest.append_left _)
                  have hhead := (hsegRest.append_right
                    [.base .add]).head
                  have hstep : kStep
                      ((compileFuncs funcs).map
                        (List.map CInstr.toK))
                      (compileLams lams)
                      ⟨code,
                        pc + (compileCurry x).length +
                          (compileCurry y).length, env,
                        currySlots (.int n) ++
                          currySlots (.int m) ++ stack,
                        frames⟩ =
                      some ⟨code,
                        pc + (compileCurry x).length +
                          (compileCurry y).length + 1,
                        env,
                        currySlots (.int (m + n)) ++
                          stack, frames⟩ := by
                    simp [kStep, hhead, execInstr,
                      currySlots]
                  have hsteps := KSteps.trans h1
                    (KSteps.trans h2
                      (KSteps.one hstep))
                  have hpc : pc +
                        (compileCurry x).length +
                        (compileCurry y).length + 1 =
                      pc + (compileCurry
                        (.addC x y)).length := by
                    simp [compileCurry,
                      List.length_append]
                    omega
                  rw [hpc] at hsteps
                  exact hsteps

/-- Whole-program form: the compiled well-shaped
    curry program steps to a halted state holding
    exactly the source value's slots. -/
theorem compileCurry_program_halts {fuel : Nat}
    {funcs : List CExpr} {lams : List KExpr}
    {env : List Int} {a : CurryExpr} {v : CurryVal}
    (hwf : LamWF lams)
    (hs : a.shapeOf = some v.shape)
    (h : curryEval fuel funcs lams env a = some v) :
    KSteps ((compileFuncs funcs).map
        (List.map CInstr.toK)) (compileLams lams)
      ⟨compileCurry a, 0, env, [], []⟩
      ⟨compileCurry a, (compileCurry a).length, env,
        currySlots v, []⟩ ∧
    kStep ((compileFuncs funcs).map
        (List.map CInstr.toK)) (compileLams lams)
      ⟨compileCurry a, (compileCurry a).length, env,
        currySlots v, []⟩ = none := by
  constructor
  · have hsteps := compileCurry_preserves hwf fuel
      env a v hs h (compileCurry a) 0 [] []
      (SegK.self _)
    simpa using hsteps
  · simp [kStep]

/-- Two curried bodies over one capture: second
    argument plus stored first argument plus
    capture, or second argument times their sum. -/
def curryLams : List KExpr :=
  [.ofV (.ofD (.ofN (.ofC
      (.base (.add (.var 0)
        (.add (.var 1) (.var 2))))))),
   .ofV (.ofD (.ofN (.ofC
      (.base (.mul (.var 0)
        (.add (.var 1) (.var 2)))))))]

theorem curryLams_wf : LamWF curryLams := by
  intro body h
  simp only [curryLams, List.mem_cons,
    List.not_mem_nil, or_false] at h
  cases h with
  | inl h => rw [h]; rfl
  | inr h => rw [h]; rfl

-- Partial-value layout: tag on top, captures
-- last-first, stored first argument below them.
example :
    currySlots (.part 2 7 [10, 20]) = [2, 20, 10, 7] :=
  rfl

-- Currying end to end: the branch chooses between
-- the add-body and the multiply-body, both
-- capturing the let-bound 100; 10 < 20 picks add,
-- partial application stores 10, and the second
-- application to 1 is 1 + 10 + 100, source and
-- machine.
example :
    curryEval 100 [] curryLams []
        (.letC (.ofS (.lit 100))
          (.app2
            (.papp
              (.ite (.var 0) (.lit 200)
                (.lam2 0 [.var 0]) (.lam2 1 [.var 0]))
              (.lit 10))
            (.lit 1))) =
      some (.int 111) := by
  decide

example :
    KSteps ((compileFuncs []).map
        (List.map CInstr.toK)) (compileLams curryLams)
      ⟨compileCurry
          (.letC (.ofS (.lit 100))
            (.app2
              (.papp
                (.ite (.var 0) (.lit 200)
                  (.lam2 0 [.var 0])
                  (.lam2 1 [.var 0]))
                (.lit 10))
              (.lit 1))), 0, [], [], []⟩
      ⟨compileCurry
          (.letC (.ofS (.lit 100))
            (.app2
              (.papp
                (.ite (.var 0) (.lit 200)
                  (.lam2 0 [.var 0])
                  (.lam2 1 [.var 0]))
                (.lit 10))
              (.lit 1))),
        (compileCurry
          (.letC (.ofS (.lit 100))
            (.app2
              (.papp
                (.ite (.var 0) (.lit 200)
                  (.lam2 0 [.var 0])
                  (.lam2 1 [.var 0]))
                (.lit 10))
              (.lit 1)))).length, [], [111], []⟩ :=
  (compileCurry_program_halts (fuel := 100)
    (funcs := []) (lams := curryLams) (env := [])
    (a := .letC (.ofS (.lit 100))
      (.app2
        (.papp
          (.ite (.var 0) (.lit 200)
            (.lam2 0 [.var 0]) (.lam2 1 [.var 0]))
          (.lit 10))
        (.lit 1)))
    (v := .int 111) curryLams_wf (by decide)
    (by decide)).1

-- One partial value, two second arguments: the
-- let-bound partial application (stored 10,
-- captured 100) read back with `partVar` and
-- applied to 1 and to 2 is 111 + 112; the stored
-- argument and capture are the snapshot, reused.
example :
    curryEval 100 [] curryLams []
        (.letC
          (.papp (.lam2 0 [.lit 100]) (.lit 10))
          (.addC
            (.app2 (.partVar 0 1) (.lit 1))
            (.app2 (.partVar 0 1) (.lit 2)))) =
      some (.int 223) := by
  decide

-- Snapshot: the partial application stores 10 and
-- captures 3, a later let binds 1000 over both,
-- and the parked partial value still computes
-- 4 + 10 + 3, not anything with 1000.
example :
    curryEval 100 [] curryLams []
        (.letC (.ofS (.lit 3))
          (.letC
            (.papp (.lam2 0 [.var 0]) (.lit 10))
            (.letC (.ofS (.lit 1000))
              (.app2 (.partVar 1 1) (.lit 4))))) =
      some (.int 17) := by
  decide

end BackendControl

end XPhageCore
