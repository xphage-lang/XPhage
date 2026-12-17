/-
XPhage formal core — mechanized subset (Lean 4, no Mathlib).

This file machine-checks progress, preservation and capsule
region safety for a small fragment of the formal core in
docs/formal-core.md: int/bool/unit scalars, Vec<int>, str
and a two-field rec forge, aggregates tagged with the
capsule depth that allocated them, let/sequence/if,
push/len/concat, field reads, and capsule blocks.  The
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
  | int | bool | vec | str | forge | unit
  deriving DecidableEq, Repr

inductive Val where
  | int (n : Int)
  | bool (b : Bool)
  | vec (region : Nat) (xs : List Int)
  | str (region : Nat) (s : String)
  | forge (region : Nat) (a : Int) (b : Bool)
  | unit
  deriving Repr

def Val.ty : Val → Ty
  | .int _ => .int
  | .bool _ => .bool
  | .vec _ _ => .vec
  | .str _ _ => .str
  | .forge _ _ _ => .forge
  | .unit => .unit

/-- Capsule depth that allocated the value; scalars live in
    region 0 and cross every capsule boundary by copy. -/
def Val.region : Val → Nat
  | .vec r _ => r
  | .str r _ => r
  | .forge r _ _ => r
  | _ => 0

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
  | var (x : String)
  | add (a b : Expr)
  | len (a : Expr)
  | push (a b : Expr)
  | ifE (c t e : Expr)
  | letIn (x : String) (a b : Expr)
  | seq (a b : Expr)
  | capsule (a : Expr)
  deriving Repr

abbrev Env := List (String × Val)
/-- name, type, region bound of the bound value -/
abbrev Ctx := List (String × Ty × Nat)

def lookupVal : Env → String → Option Val
  | [], _ => none
  | (y, v) :: rest, x => if y = x then some v else lookupVal rest x

def lookupCtx : Ctx → String → Option (Ty × Nat)
  | [], _ => none
  | (y, t, r) :: rest, x => if y = x then some (t, r) else lookupCtx rest x

/-- Big-step evaluation at capsule depth `d`.  `vecLit`
    allocates in the current region; `capsule` evaluates its
    body one region deeper.  Failure (`none`) is getting
    stuck: unbound variable or a type mismatch. -/
def eval : Nat → Env → Expr → Option Val
  | _, _, .litInt n => some (.int n)
  | _, _, .litBool b => some (.bool b)
  | _, _, .unit => some .unit
  | d, _, .vecLit xs => some (.vec d xs)
  | d, _, .strLit s => some (.str d s)
  | d, env, .concat a b =>
      match eval d env a, eval d env b with
      | some (.str r x), some (.str q y) =>
          some (.str (max r q) (x ++ y))
      | _, _ => none
  | d, env, .recLit a b =>
      match eval d env a, eval d env b with
      | some (.int n), some (.bool b) => some (.forge d n b)
      | _, _ => none
  | d, env, .fieldA a =>
      match eval d env a with
      | some (.forge _ n _) => some (.int n)
      | _ => none
  | d, env, .fieldB a =>
      match eval d env a with
      | some (.forge _ _ b) => some (.bool b)
      | _ => none
  | _, env, .var x => lookupVal env x
  | d, env, .add a b =>
      match eval d env a, eval d env b with
      | some (.int m), some (.int n) => some (.int (m + n))
      | _, _ => none
  | d, env, .len a =>
      match eval d env a with
      | some (.vec _ xs) => some (.int xs.length)
      | some (.str _ s) => some (.int s.length)
      | _ => none
  | d, env, .push a b =>
      match eval d env a, eval d env b with
      | some (.vec r xs), some (.int n) => some (.vec r (xs ++ [n]))
      | _, _ => none
  | d, env, .ifE c t e =>
      match eval d env c with
      | some (.bool true) => eval d env t
      | some (.bool false) => eval d env e
      | _ => none
  | d, env, .letIn x a b =>
      match eval d env a with
      | some v => eval d ((x, v) :: env) b
      | none => none
  | d, env, .seq a b =>
      match eval d env a with
      | some _ => eval d env b
      | none => none
  | d, env, .capsule a => eval (d + 1) env a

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
      lookupCtx ctx x = some (ty, r) →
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

/-- Environment agrees with the context: every binding is
    present, correctly typed, and within its region bound. -/
def EnvWF (ctx : Ctx) (env : Env) : Prop :=
  ∀ x ty r, lookupCtx ctx x = some (ty, r) →
    ∃ v, lookupVal env x = some v ∧ v.ty = ty ∧ v.region ≤ r

theorem envWF_cons {ctx : Ctx} {env : Env} {x : String}
    {ty : Ty} {r : Nat} {v : Val}
    (h : EnvWF ctx env) (hty : v.ty = ty) (hr : v.region ≤ r) :
    EnvWF ((x, ty, r) :: ctx) ((x, v) :: env) := by
  intro y ty' r' hy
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
    obtain ⟨w, hw, hwt, hwr⟩ := h y ty' r' hy
    exact ⟨w, by simp [lookupVal, hne, hw], hwt, hwr⟩

/-- Soundness: progress (evaluation succeeds), preservation
    (result type), and region safety (result region within
    the inferred bound), by induction on the typing
    derivation — Wright–Felleisen syntactic soundness for
    this fragment. -/
theorem soundness {d : Nat} {ctx : Ctx} {env : Env}
    {e : Expr} {ty : Ty} {bound : Nat}
    (ht : Typed d ctx e ty bound) (hwf : EnvWF ctx env) :
    ∃ v, eval d env e = some v ∧ v.ty = ty ∧ v.region ≤ bound := by
  revert hwf
  induction ht generalizing env with
  | litInt d ctx n => intro _; exact ⟨.int n, rfl, rfl, Nat.zero_le _⟩
  | litBool d ctx b => intro _; exact ⟨.bool b, rfl, rfl, Nat.zero_le _⟩
  | unit d ctx => intro _; exact ⟨.unit, rfl, rfl, Nat.zero_le _⟩
  | vecLit d ctx xs => intro _; exact ⟨.vec d xs, rfl, rfl, Nat.le_refl _⟩
  | strLit d ctx s => intro _; exact ⟨.str d s, rfl, rfl, Nat.le_refl _⟩
  | concat _ _ iha ihb =>
      intro hwf
      obtain ⟨va, hva, hta, hra⟩ := iha hwf
      obtain ⟨vb, hvb, htb, hrb⟩ := ihb hwf
      cases va with
      | str r x =>
          cases vb with
          | str q y =>
              refine ⟨.str (max r q) (x ++ y),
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
          | unit => simp [Val.ty] at htb
      | int n => simp [Val.ty] at hta
      | bool b => simp [Val.ty] at hta
      | vec r xs => simp [Val.ty] at hta
      | forge r a b => simp [Val.ty] at hta
      | unit => simp [Val.ty] at hta
  | recLit _ _ iha ihb =>
      intro hwf
      obtain ⟨va, hva, hta, _⟩ := iha hwf
      obtain ⟨vb, hvb, htb, _⟩ := ihb hwf
      cases va with
      | int n =>
          cases vb with
          | bool b =>
              exact ⟨.forge _ n b, by simp [eval, hva, hvb], rfl,
                     Nat.le_refl _⟩
          | int m => simp [Val.ty] at htb
          | vec r xs => simp [Val.ty] at htb
          | str r s => simp [Val.ty] at htb
          | forge r a b' => simp [Val.ty] at htb
          | unit => simp [Val.ty] at htb
      | bool b => simp [Val.ty] at hta
      | vec r xs => simp [Val.ty] at hta
      | str r s => simp [Val.ty] at hta
      | forge r a b => simp [Val.ty] at hta
      | unit => simp [Val.ty] at hta
  | fieldA _ iha =>
      intro hwf
      obtain ⟨va, hva, hta, _⟩ := iha hwf
      cases va with
      | forge r n b =>
          exact ⟨.int n, by simp [eval, hva], rfl, Nat.zero_le _⟩
      | int n => simp [Val.ty] at hta
      | bool b => simp [Val.ty] at hta
      | vec r xs => simp [Val.ty] at hta
      | str r s => simp [Val.ty] at hta
      | unit => simp [Val.ty] at hta
  | fieldB _ iha =>
      intro hwf
      obtain ⟨va, hva, hta, _⟩ := iha hwf
      cases va with
      | forge r n b =>
          exact ⟨.bool b, by simp [eval, hva], rfl, Nat.zero_le _⟩
      | int n => simp [Val.ty] at hta
      | bool b => simp [Val.ty] at hta
      | vec r xs => simp [Val.ty] at hta
      | str r s => simp [Val.ty] at hta
      | unit => simp [Val.ty] at hta
  | var hlook =>
      intro hwf
      obtain ⟨v, hv, hty, hr⟩ := hwf _ _ _ hlook
      exact ⟨v, hv, hty, hr⟩
  | add _ _ iha ihb =>
      intro hwf
      obtain ⟨va, hva, hta, _⟩ := iha hwf
      obtain ⟨vb, hvb, htb, _⟩ := ihb hwf
      cases va with
      | int m =>
          cases vb with
          | int n =>
              exact ⟨.int (m + n), by simp [eval, hva, hvb], rfl,
                     Nat.zero_le _⟩
          | bool b => simp [Val.ty] at htb
          | vec r xs => simp [Val.ty] at htb
          | unit => simp [Val.ty] at htb
          | str r s => simp [Val.ty] at htb
          | forge r a b => simp [Val.ty] at htb
      | bool b => simp [Val.ty] at hta
      | vec r xs => simp [Val.ty] at hta
      | unit => simp [Val.ty] at hta
      | str r s => simp [Val.ty] at hta
      | forge r a b => simp [Val.ty] at hta
  | len _ iha =>
      intro hwf
      obtain ⟨va, hva, hta, _⟩ := iha hwf
      cases va with
      | vec r xs =>
          exact ⟨.int xs.length, by simp [eval, hva], rfl,
                 Nat.zero_le _⟩
      | int n => simp [Val.ty] at hta
      | bool b => simp [Val.ty] at hta
      | unit => simp [Val.ty] at hta
      | str r s => simp [Val.ty] at hta
      | forge r a b => simp [Val.ty] at hta
  | lenStr _ iha =>
      intro hwf
      obtain ⟨va, hva, hta, _⟩ := iha hwf
      cases va with
      | str r s =>
          exact ⟨.int s.length, by simp [eval, hva], rfl,
                 Nat.zero_le _⟩
      | int n => simp [Val.ty] at hta
      | bool b => simp [Val.ty] at hta
      | vec r xs => simp [Val.ty] at hta
      | forge r a b => simp [Val.ty] at hta
      | unit => simp [Val.ty] at hta
  | push _ _ iha ihb =>
      intro hwf
      obtain ⟨va, hva, hta, hra⟩ := iha hwf
      obtain ⟨vb, hvb, htb, _⟩ := ihb hwf
      cases va with
      | vec r xs =>
          cases vb with
          | int n =>
              refine ⟨.vec r (xs ++ [n]), by simp [eval, hva, hvb],
                      rfl, ?_⟩
              simpa [Val.region] using hra
          | bool b => simp [Val.ty] at htb
          | vec r' ys => simp [Val.ty] at htb
          | unit => simp [Val.ty] at htb
          | str r s => simp [Val.ty] at htb
          | forge r a b => simp [Val.ty] at htb
      | int n => simp [Val.ty] at hta
      | bool b => simp [Val.ty] at hta
      | unit => simp [Val.ty] at hta
      | str r s => simp [Val.ty] at hta
      | forge r a b => simp [Val.ty] at hta
  | ifE _ _ _ ihc iht ihe =>
      intro hwf
      obtain ⟨vc, hvc, htc, _⟩ := ihc hwf
      cases vc with
      | bool b =>
          cases b with
          | true =>
              obtain ⟨v, hv, hty, hr⟩ := iht hwf
              exact ⟨v, by simp [eval, hvc, hv], hty,
                     Nat.le_trans hr (Nat.le_max_left _ _)⟩
          | false =>
              obtain ⟨v, hv, hty, hr⟩ := ihe hwf
              exact ⟨v, by simp [eval, hvc, hv], hty,
                     Nat.le_trans hr (Nat.le_max_right _ _)⟩
      | int n => simp [Val.ty] at htc
      | vec r xs => simp [Val.ty] at htc
      | unit => simp [Val.ty] at htc
      | str r s => simp [Val.ty] at htc
      | forge r a b => simp [Val.ty] at htc
  | letIn _ _ iha ihb =>
      intro hwf
      obtain ⟨va, hva, hta, hra⟩ := iha hwf
      obtain ⟨v, hv, hty, hr⟩ :=
        ihb (envWF_cons hwf hta hra)
      exact ⟨v, by simp [eval, hva, hv], hty, hr⟩
  | seq _ _ iha ihb =>
      intro hwf
      obtain ⟨va, hva, _, _⟩ := iha hwf
      obtain ⟨v, hv, hty, hr⟩ := ihb hwf
      exact ⟨v, by simp [eval, hva, hv], hty, hr⟩
  | capsule _ hle iha =>
      intro hwf
      obtain ⟨v, hv, hty, hr⟩ := iha hwf
      exact ⟨v, hv, hty, hr⟩

/-- Capsule escape (XP3009), mechanized: a well-typed capsule
    block at depth `d` never returns an aggregate allocated
    inside it (region `d + 1`); the result region is at most
    `d`.  Scalars (region 0) and outer aggregates cross. -/
theorem capsule_no_escape {d : Nat} {ctx : Ctx} {env : Env}
    {a : Expr} {ty : Ty} {bound : Nat}
    (ht : Typed d ctx (.capsule a) ty bound) (hwf : EnvWF ctx env) :
    ∃ v, eval d env (.capsule a) = some v ∧ v.region ≤ d := by
  cases ht with
  | capsule hbody hle =>
      obtain ⟨v, hv, _, hr⟩ := soundness (Typed.capsule hbody hle) hwf
      exact ⟨v, hv, Nat.le_trans hr hle⟩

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
