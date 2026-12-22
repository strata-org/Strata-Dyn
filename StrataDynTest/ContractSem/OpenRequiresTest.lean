/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDynTest.ContractSem.OpenModels
import StrataDyn.DSL
import all StrataDynTest.ContractSem.OpenEnv
import all StrataDynTest.ContractSem.Helpers
import all StrataDyn.Base
import all StrataDyn.Env

-- `#guard` runs the checker as compiled code.
meta import StrataDynTest.ContractSem.OpenModels

set_option autoImplicit false

/-!
# Preconditions that a module verdict must decide

Hand-built modules over `OpenTest`, run in models of its theory (`OpenTheory.theory`), whose
`requires` clause, or an extern's `ensures` clause, is not always a Boolean:

* `main() requires pick() == 0 { assert(false) }`: the clause is unsupported, since `pick` may
  give `0` or `1`, so that its value depends on the choice. So the precondition is not decided,
  and the module is not verified over the full family (`pick_not_verified`); the whole program
  admits the empty state and refutes the `assert` (`pick_whole_refuted`).
* `x = pick(); one = 1; q = safeDiv(one, x); t = true; ret t`: the run where `pick` gives `0`
  fails and the others return `true`, so the region is unsupported (`pickDiv_chosen`).
* `sd(x : Int) requires safeDiv(1, x) == 1 || true { ret safeDiv(1, x) }`: the clause fails at
  `x = 0`, so the precondition is not decided, and the module is not verified
  (`or_not_verified`); the whole program admits `sd(0)` and refutes the division in the body
  (`or_whole_refuted`).
* `sd(x : Int) requires x != 0 && safeDiv(1, x) == 1 { ret safeDiv(1, x) }`, with `&&` as a
  branch: the clause is a Boolean at every integer, so the precondition is decided over the full
  family (`guarded_requiresDecided`); it is false at `x = 0`, so `sd(0)` is not admitted, and the
  whole program doesn't start `sd` at `0` (`g_zero_not_admitted`).
* the extern `q() -> Int ensures safeDiv(1, r) == 1`, called by
  `main() { r = q(); ret safeDiv(1, r) }`: as a checked clause, it breaks the clause modes
  (`ext_checked_not_verified`) and allows no reply `0` (`checked_not_allowed`); as a free clause,
  it allows the reply `0` (`free_allowed`), so the division in `main` is refuted, and the module is
  not verified (`ext_free_not_verified`).
* `r(x : Int) requires forallGap(...) { assert(false) }`: the clause is unsupported, so the
  precondition is not decided, and the module is not verified (`gap_not_verified`); the whole
  program admits `r(0)` and refutes the `assert` (`gap_whole_refuted`).
* `p(c : Ref Int) requires get(c) == 0`: at every sound entry, `c` names a live integer cell, so
  the clause is a Boolean, and the precondition is decided over the full family
  (`cell_requiresDecided`).

The proofs use `Run.any_inv` (a run from an `any` request answers it) and the verdicts of a
function's only `requires` clause (`not_reqDecided_of_one`, `reqDecided_of_one`).
-/

namespace Strata.Dyn.ContractSemTest.OpenRequires

open Exec ContractSem Helpers OpenTheory OpenVerdict

@[expose] public section

/-! ## General lemmas -/

/-- **Every call of the only function `f` of `oneFn n f`**, whose signature is `ps` to `Int`, is
the call of `f` on some arguments of the tags `ps`. -/
theorem oneFn_call {Γ : ContractSem.Interp} {n : String} {f : Func E Unit} {ps : List Ty}
    (hs : Γ.sig f = some (ps, M.int)) (c : Invocation Γ (oneFn n f)) :
    ∃ xs : Args Γ.I ps, c = ⟨0, Nat.zero_lt_one, ps, M.int, hs, xs⟩ := by
  obtain ⟨idx, lt, params, ret, sig, args⟩ := c
  obtain rfl : idx = 0 := by simpa [oneFn] using lt
  have h2 := sig.symm.trans hs
  simp only [Option.some.injEq, Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  exact ⟨args, rfl⟩

/-! ## Builders -/

attribute [local simp] Base.Int Base.Internal.Int.toRaw_ty

/-- The type `Ref Int`. -/
def tyRefInt : TypeExpr E :=
  lit (Base.Ref Base.Int) (.app Base.Ref.name #[.app Base.Int.name #[]])
    (by simp [Base.Internal.Ref.toRaw_ty])

/-- `name(p) -> Int`, with the contract `c`, whose entry block takes `p`, runs `is` and returns
`x`, with its `valueNames`. -/
def fn1 (name : String) (p : ValDecl E) (is : Array (Instruction E Unit)) (x : Nat)
    (c : Contract E Unit) : Func E Unit :=
  let f : Func E Unit :=
    { name := .str .base name, params := #[p], retType := tyInt, extern := false,
      blocks := #[block "entry" #[p] is x], contract := c, names := #[], info := () }
  { f with names := valueNames f }

/-- The call of the only function of `oneFn n f` on the value `x`. -/
def call1 {Γ : ContractSem.Interp} {n : String} {f : Func E Unit} {t : Ty}
    (hs : Γ.sig f = some ([t], M.int)) (x : Γ.I t) : Invocation Γ (oneFn n f) :=
  ⟨0, Nat.zero_lt_one, [t], M.int, hs, .cons x .nil⟩

/-- `b = false; u = assert(b); z = 0`. -/
def assertFalse : Array (Instruction E Unit) := #[
  .const () (val 1 tyBool) (.bool false),
  app (val 2 tyUnit) (OpenTest.assert.ref (e := E)) ⟨#[], rfl⟩ [1],
  .const () (val 3 tyInt) (.int 0)]

/-- `z = 0`. -/
def zeroBody : Array (Instruction E Unit) := #[.const () (val 1 tyInt) (.int 0)]

/-- The failure of `safeDiv` at a zero divisor. -/
def divZero : Cause := .fault (.failure "ot.safeDiv: division by zero")

/-! ## A choice in a `requires`

`main() requires pick() == 0 { b = false; u = assert(b); z = 0; ret z }`. -/

/-- `x = pick(); z = 0; e = eq(x, z); ret e`. -/
def pickIsZero : Region E Unit :=
  ⟨#[block "clause" #[] #[
    app (val 10 tyInt) (OpenTest.pick.ref (e := E)) ⟨#[], rfl⟩ [],
    .const () (val 11 tyInt) (.int 0),
    app (val 12 tyBool) (OpenTest.eq.ref (e := E)) ⟨#[], rfl⟩ [10, 11]] 12]⟩

def pickMain : Func E Unit :=
  fn "main" tyInt (some (block "entry" #[] assertFalse 3))
    { requires := #[{ region := pickIsZero }] }

def pickMod : Module.Raw E Unit := oneFn "pickReq" pickMain

#guard checks pickMod

/-- `main` of `pickMod`, called from the state `s`. -/
def pickE (m : theory.Model) (s : m.interp.S) : Entry m.interp pickMod :=
  ⟨inv 0 Nat.zero_lt_one M.int ((sig_eq m _).trans (by dyn_kernel_rfl)), s⟩

/-- The context of `pickIsZero` at the call `pickE m s`. -/
def pCtx (m : theory.Model) (s : m.interp.S) : ContractSem.Ctx (Dyn m.interp.I) m.interp.S :=
  ⟨(pickE m s).call.vals, s, s, 0⟩

noncomputable def pStart (m : theory.Model) (s : m.interp.S) : Conf m.interp E Unit :=
  (Conf.region? pickIsZero (pCtx m s) []).getD (Conf.idle s)
noncomputable abbrev pD (m : theory.Model) := Region.nestedDen m.interp pickMod pickIsZero
abbrev pR (m : theory.Model) : Root m.interp pickMod := .spec
/-- Where `pickIsZero` asks for `pick`'s value. -/
noncomputable def pAny (m : theory.Model) (s : m.interp.S) : Conf m.interp E Unit :=
  (pStart m s).after (pD m) (pR m) 1
/-- Where `pickIsZero` goes on after `pick` gives `v`. -/
noncomputable def pAfter (m : theory.Model) (s : m.interp.S) (v : Int) : Conf m.interp E Unit :=
  ((pAny m s).anyAt? M.int v).getD (Conf.idle s)
/-- Where `pickIsZero` goes on after it learns whether `v = 0`. -/
noncomputable def pRes (m : theory.Model) (s : m.interp.S) (v : Int) : Conf m.interp E Unit :=
  (((pAfter m s v).after (pD m) (pR m) 3).resumeEq? (decide (v = 0))).getD (Conf.idle s)

/-- `pickIsZero` starts at `pStart` at the call `pickE m s`. -/
private theorem p_start : ∀ (m : theory.Model) (s : m.interp.S),
    Conf.region? pickIsZero (pCtx m s) [] = some (pStart m s) := by kernel_rfl_forall
/-- One step in, `pickIsZero` asks for `pick`'s value. -/
private theorem p_one : ∀ (m : theory.Model) (s : m.interp.S),
    (pStart m s).detN m.interp (pD m) (pR m) 1 = some (.running (pAny m s)) := by
  kernel_rfl_forall
/-- `pick`'s request in `pickIsZero` takes `0`. -/
private theorem p_any_some : ∀ (m : theory.Model) (s : m.interp.S),
    ((pAny m s).anyAt? M.int (0 : Int)).isSome = true := by kernel_rfl_forall
/-- `pick`'s request in `pickIsZero` takes every integer `v`. -/
private theorem p_after : ∀ (m : theory.Model) (s : m.interp.S) (v : Int),
    (pAny m s).anyAt? M.int v = some (pAfter m s v) := by kernel_rfl_forall
/-- The three steps of `pickIsZero` after `pick` gives `v` are deterministic. -/
private theorem p_eq_at : ∀ (m : theory.Model) (s : m.interp.S) (v : Int),
    (pAfter m s v).detN m.interp (pD m) (pR m) 3 =
      some (.running ((pAfter m s v).after (pD m) (pR m) 3)) := by kernel_rfl_forall
/-- Three steps after `pick` gives `v`, `pickIsZero` asks whether `v = 0`. -/
private theorem p_eq : ∀ (m : theory.Model) (s : m.interp.S) (v : Int),
    ((pAfter m s v).after (pD m) (pR m) 3).eq? = some ⟨M.int, v, (0 : Int)⟩ := by
  kernel_rfl_forall
/-- `pickIsZero` takes the answer to whether `v = 0`. -/
private theorem p_resume : ∀ (m : theory.Model) (s : m.interp.S) (v : Int),
    ((pAfter m s v).after (pD m) (pR m) 3).resumeEq? (decide (v = 0)) = some (pRes m s v) := by
  kernel_rfl_forall
/-- After the answer to whether `v = 0`, `pickIsZero` returns it. -/
private theorem p_rest : ∀ (m : theory.Model) (s : m.interp.S) (v : Int),
    (pRes m s v).detN m.interp (pD m) (pR m) 10 =
      some (.ended (.done ⟨M.bool, decide (v = 0)⟩ s)) := by kernel_rfl_forall

/-- After `pick` gives `v`, `pickIsZero` returns whether `v = 0`. -/
private theorem p_detN (m : theory.Model) (s : m.interp.S) (v : Int) :
    (pAfter m s v).detN m.interp (pD m) (pR m) (3 + 1 + 10) =
      some (.ended (.done ⟨M.bool, decide (v = 0)⟩ s)) :=
  Conf.detN_past_eq (p_eq_at m s v) (p_eq m s v) (decide_eq_true_iff (p := @Eq Int v 0)).symm
    (p_resume m s v) (p_rest m s v)

/-- Where `pick` gives `v`, a run of `pickIsZero` returns whether `v = 0`. -/
private theorem p_run (m : theory.Model) (s : m.interp.S) (v : Int) :
    Run m.interp pickMod (pD m) (noCalls _ _) (pR m) (pStart m s)
      (.ended (.done ⟨M.bool, decide (v = 0)⟩ s)) :=
  Run.trans (Run.of_detN 1 (p_one m s))
    (.cons (Step.of_anyAt? (noHandle_int _ _ v) (p_after m s v)) (Run.of_detN _ (p_detN m s v)))

/-- Every run of `pickIsZero` to an end returns a value. -/
private theorem p_ends (m : theory.Model) (s : m.interp.S) (y : Final m.interp)
    (hr : Run m.interp pickMod (pD m) (noCalls _ _) (pR m) (pStart m s) (.ended y)) :
    ∃ v s', y = .done v s' := by
  obtain ⟨v, a', -, ha, hr'⟩ :=
    Run.any_inv (noHandle_int _ _ 0) (p_any_some m s) (Run.ends_after_detN 1 (p_one m s) hr)
  rw [p_after m s v] at ha
  cases ha
  exact ⟨_, _, Run.end_of_detN _ (p_detN m s v) hr'⟩

/-- **`pick() == 0` is unsupported** in every model and state: one run returns `true`, another
`false`. -/
theorem pick_chosen (m : theory.Model) (s : m.interp.S) :
    den m.interp pickMod pickIsZero (pCtx m s) [] = .unsupported .chosen :=
  Region.den_chosen_of_ends (p_start m s) (p_ends m s) (p_run m s 0) (p_run m s 1) (by
    intro h
    have := eq_of_heq (Sigma.mk.inj h).2
    simp at this)

/-- The precondition of `main` of `pickMod`, called from the empty state, is not decided. -/
private theorem pick_not_decided :
    ¬ ReqDecided (const 0).interp pickMod (pickE (const 0) (s₀ _)) :=
  not_reqDecided_of_one (k := { region := pickIsZero }) rfl (.inr ⟨_, pick_chosen _ _⟩)

/-- **The preconditions of `pickMod` are not decided** over the full family. -/
theorem pick_not_requiresDecided : ¬ theory.RequiresDecided pickMod theory.full := fun h =>
  pick_not_decided (h (const 0) trivial _ (by dyn_kernel_rfl)
    (And.intro (fun _ hx => nomatch hx) (s₀_ok _)))

/-- **`pickMod` is not verified** over the full family, since its preconditions are not
decided. -/
theorem pick_not_verified : ¬ theory.ModuleVerified pickMod law noHeads theory.full :=
  fun h => pick_not_requiresDecided h.2.2.1

/-- `main` of `pickMod` fails at its `assert`, from the empty state. -/
private theorem pick_body_detN :
    (pickE (const 0) (s₀ _)).detN 10 = some (.ended (.failed [] (site "main" 1) assertFails)) := by
  dyn_kernel_rfl

/-- **The whole program `pickMod` refutes `main`'s `assert`** over the full family: its
precondition is not decided, so the empty state is an admitted entry. -/
theorem pick_whole_refuted : Refuted theory.full (whole pickMod) fun _ => .check (site "main" 1) :=
  ⟨const 0, trivial, pickE (const 0) (s₀ _),
    ⟨trivial, by dyn_kernel_rfl, .inr pick_not_decided,
      And.intro (fun _ hx => nomatch hx) (s₀_ok _)⟩,
    trivial, pickE (const 0) (s₀ _), [], .root, .inl ⟨_, (Entry.ends_only 10 pick_body_detN _).1⟩⟩

/-! ## A choice that fails in some runs

`x = pick(); one = 1; q = safeDiv(one, x); t = true; ret t`, read at the call of `main` in
`pickMod`: where `pick` gives a nonzero integer, the run returns `true`; where it gives `0`, the run
fails at the division. -/

/-- `x = pick(); one = 1; q = safeDiv(one, x); t = true; ret t`. -/
def pickDiv : Region E Unit :=
  ⟨#[block "clause" #[] #[
    app (val 70 tyInt) (OpenTest.pick.ref (e := E)) ⟨#[], rfl⟩ [],
    .const () (val 71 tyInt) (.int 1),
    app (val 72 tyInt) (OpenTest.safeDiv.ref (e := E)) ⟨#[], rfl⟩ [71, 70],
    .const () (val 73 tyBool) (.bool true)] 73]⟩

noncomputable def dStart (m : theory.Model) (s : m.interp.S) : Conf m.interp E Unit :=
  (Conf.region? pickDiv (pCtx m s) []).getD (Conf.idle s)
noncomputable abbrev dD (m : theory.Model) := Region.nestedDen m.interp pickMod pickDiv
/-- Where `pickDiv` asks for `pick`'s value. -/
noncomputable def dAny (m : theory.Model) (s : m.interp.S) : Conf m.interp E Unit :=
  (dStart m s).after (dD m) (pR m) 1
/-- Where `pickDiv` goes on after `pick` gives `v`. -/
noncomputable def dAfter (m : theory.Model) (s : m.interp.S) (v : Int) : Conf m.interp E Unit :=
  ((dAny m s).anyAt? M.int v).getD (Conf.idle s)

/-- `pickDiv` starts at `dStart` at the call `pickE m s`. -/
private theorem d_start : ∀ (m : theory.Model) (s : m.interp.S),
    Conf.region? pickDiv (pCtx m s) [] = some (dStart m s) := by kernel_rfl_forall
/-- One step in, `pickDiv` asks for `pick`'s value. -/
private theorem d_one : ∀ (m : theory.Model) (s : m.interp.S),
    (dStart m s).detN m.interp (dD m) (pR m) 1 = some (.running (dAny m s)) := by
  kernel_rfl_forall
/-- `pick`'s request in `pickDiv` takes `0`. -/
private theorem d_any_some : ∀ (m : theory.Model) (s : m.interp.S),
    ((dAny m s).anyAt? M.int (0 : Int)).isSome = true := by kernel_rfl_forall
/-- `pick`'s request in `pickDiv` takes every integer `v`. -/
private theorem d_after : ∀ (m : theory.Model) (s : m.interp.S) (v : Int),
    (dAny m s).anyAt? M.int v = some (dAfter m s v) := by kernel_rfl_forall
/-- After `pick` gives `0`, `pickDiv` fails at its division. -/
private theorem d_zero : ∀ (m : theory.Model) (s : m.interp.S),
    (dAfter m s 0).detN m.interp (dD m) (pR m) 10 =
      some (.ended (.failed [] ⟨.base, [], ⟨lbl "clause", 2⟩⟩ divZero)) := by kernel_rfl_forall
/-- After `pick` gives a positive integer, `pickDiv` returns `true`. -/
private theorem d_pos : ∀ (m : theory.Model) (s : m.interp.S) (n : Nat),
    (dAfter m s (Int.ofNat (n + 1))).detN m.interp (dD m) (pR m) 10 =
      some (.ended (.done ⟨M.bool, true⟩ s)) := by kernel_rfl_forall
/-- After `pick` gives a negative integer, `pickDiv` returns `true`. -/
private theorem d_neg : ∀ (m : theory.Model) (s : m.interp.S) (n : Nat),
    (dAfter m s (Int.negSucc n)).detN m.interp (dD m) (pR m) 10 =
      some (.ended (.done ⟨M.bool, true⟩ s)) := by kernel_rfl_forall

/-- Where `pick` gives `v`, a run of `pickDiv` ends where the run from `dAfter m s v` ends. -/
private theorem d_run (m : theory.Model) (s : m.interp.S) (v : Int) {n : Nat} {y : Final m.interp}
    (h : (dAfter m s v).detN m.interp (dD m) (pR m) n = some (.ended y)) :
    Run m.interp pickMod (dD m) (noCalls _ _) (pR m) (dStart m s) (.ended y) :=
  Run.trans (Run.of_detN 1 (d_one m s))
    (.cons (Step.of_anyAt? (noHandle_int _ _ v) (d_after m s v)) (Run.of_detN _ h))

/-- No run of `pickDiv` ends unsupported: each one returns `true` or fails at the division. -/
private theorem d_supported (m : theory.Model) (s : m.interp.S) (via : List Site) (q : Site)
    (w : Why) :
    ¬ Run m.interp pickMod (dD m) (noCalls _ _) (pR m) (dStart m s)
      (.ended (.unsupported via q w)) := fun hr => by
  obtain ⟨v, a', -, ha, hr'⟩ :=
    Run.any_inv (noHandle_int _ _ 0) (d_any_some m s) (Run.ends_after_detN 1 (d_one m s) hr)
  rw [d_after m s v] at ha
  cases ha
  rcases v with (_ | n) | n
  · cases Run.end_of_detN _ (d_zero m s) hr'
  · cases Run.end_of_detN _ (d_pos m s n) hr'
  · cases Run.end_of_detN _ (d_neg m s n) hr'

/-- **`pickDiv` is unsupported** in every model and state: one run returns `true`, and another
fails, so its value depends on the choice. -/
theorem pickDiv_chosen (m : theory.Model) (s : m.interp.S) :
    den m.interp pickMod pickDiv (pCtx m s) [] = .unsupported .chosen :=
  Region.den_chosen_of_runs (d_start m s) (d_supported m s) (d_run m s _ (d_pos m s 0))
    (d_run m s 0 (d_zero m s)) fun _ h => by cases h

/-! ## A failure in a `requires`

`sd(x : Int) requires safeDiv(1, x) == 1 || true { one = 1; q = safeDiv(one, x); ret q }`. -/

/-- `one = 1; q = safeDiv(one, x); e = eq(q, one)`, then `e`, or `true` where `e` is false. -/
def orTrue : Region E Unit := ⟨#[
  { label := lbl "clause", params := #[], instrs := #[
      .const () (val 40 tyInt) (.int 1),
      app (val 41 tyInt) (OpenTest.safeDiv.ref (e := E)) ⟨#[], rfl⟩ [40, 0],
      app (val 42 tyBool) (OpenTest.eq.ref (e := E)) ⟨#[], rfl⟩ [41, 40]],
    term := .branch () ⟨42⟩ ⟨lbl "done", #[⟨42⟩]⟩ ⟨lbl "rhs", #[]⟩, info := () },
  { label := lbl "rhs", params := #[], instrs := #[.const () (val 43 tyBool) (.bool true)],
    term := .jump () ⟨lbl "done", #[⟨43⟩]⟩, info := () },
  block "done" #[val 44 tyBool] #[] 44]⟩

/-- `one = 1; q = safeDiv(one, x)`. -/
def divBody : Array (Instruction E Unit) := #[
  .const () (val 1 tyInt) (.int 1),
  app (val 2 tyInt) (OpenTest.safeDiv.ref (e := E)) ⟨#[], rfl⟩ [1, 0]]

def orFn : Func E Unit :=
  fn1 "sd" (val 0 tyInt) divBody 2 { requires := #[{ region := orTrue }] }
def orMod : Module.Raw E Unit := oneFn "orReq" orFn

#guard checks orMod

/-- `sd` of `orMod` takes an integer and returns one. -/
theorem or_sig (m : theory.Model) : m.interp.sig orFn = some ([M.int], M.int) :=
  (sig_eq m _).trans (by dyn_kernel_rfl)

/-- `sd(x)` of `orMod`, called from the state `s`. -/
def orE (m : theory.Model) (s : m.interp.S) (x : Int) : Entry m.interp orMod :=
  ⟨call1 (or_sig m) x, s⟩

/-- At `x = 0`, `orTrue` fails at its division. -/
private theorem or_zero_run : ∀ (m : theory.Model) (s : m.interp.S),
    Region.detN m.interp orMod orTrue ⟨(orE m s 0).call.vals, s, s, 0⟩ [] 10 =
      some (.ended (.failed [] ⟨.base, [], ⟨lbl "clause", 1⟩⟩ divZero)) := by kernel_rfl_forall

/-- The precondition of `sd(0)` of `orMod` is not decided. -/
private theorem or_not_decided (m : theory.Model) (s : m.interp.S) :
    ¬ ReqDecided m.interp orMod (orE m s 0) :=
  not_reqDecided_of_one (k := { region := orTrue }) rfl
    (.inl (Region.den_failed_of_run (or_zero_run m s)))

/-- **The preconditions of `orMod` are not decided** over the full family: `sd(0)` from the
empty state is a sound entry, where the clause fails. -/
theorem or_not_requiresDecided : ¬ theory.RequiresDecided orMod theory.full := fun h =>
  or_not_decided (const 0) (s₀ _) (h (const 0) trivial _ (by dyn_kernel_rfl)
    (And.intro (fun _ hx => by obtain rfl := List.mem_singleton.mp hx; exact valid_int _ 0)
      (s₀_ok _)))

/-- **`orMod` is not verified** over the full family, since its preconditions are not
decided. -/
theorem or_not_verified : ¬ theory.ModuleVerified orMod law noHeads theory.full :=
  fun h => or_not_requiresDecided h.2.2.1

/-- `sd(0)` of `orMod` fails at its division, from the empty state. -/
private theorem or_body_detN :
    (orE (const 0) (s₀ _) 0).detN 10 = some (.ended (.failed [] (site "sd" 1) divZero)) := by
  dyn_kernel_rfl

/-- **The whole program `orMod` refutes the division in `sd`** over the full family: the
precondition of `sd(0)` is not decided, so `sd(0)` from the empty state is an admitted entry,
although the division fails at no other argument. -/
theorem or_whole_refuted : Refuted theory.full (whole orMod) fun _ => .check (site "sd" 1) :=
  ⟨const 0, trivial, orE (const 0) (s₀ _) 0,
    ⟨trivial, by dyn_kernel_rfl, .inr (or_not_decided (const 0) (s₀ _)),
      And.intro (fun _ hx => by obtain rfl := List.mem_singleton.mp hx; exact valid_int _ 0)
        (s₀_ok _)⟩,
    trivial, orE (const 0) (s₀ _) 0, [], .root, .inl ⟨_, (Entry.ends_only 10 or_body_detN _).1⟩⟩

/-! ## A guarded `requires`

`sd(x : Int) requires x != 0 && safeDiv(1, x) == 1 { one = 1; q = safeDiv(one, x); ret q }`, with
`&&` as a branch. -/

/-- `z = 0; c = eq(x, z)`; where `c` holds, `false`; else
`one = 1; q = safeDiv(one, x); e = eq(q, one)`, then `e`. -/
def guarded : Region E Unit := ⟨#[
  { label := lbl "clause", params := #[], instrs := #[
      .const () (val 50 tyInt) (.int 0),
      app (val 51 tyBool) (OpenTest.eq.ref (e := E)) ⟨#[], rfl⟩ [0, 50]],
    term := .branch () ⟨51⟩ ⟨lbl "no", #[]⟩ ⟨lbl "yes", #[]⟩, info := () },
  block "no" #[] #[.const () (val 52 tyBool) (.bool false)] 52,
  block "yes" #[] #[
    .const () (val 53 tyInt) (.int 1),
    app (val 54 tyInt) (OpenTest.safeDiv.ref (e := E)) ⟨#[], rfl⟩ [53, 0],
    app (val 55 tyBool) (OpenTest.eq.ref (e := E)) ⟨#[], rfl⟩ [54, 53]] 55]⟩

def gFn : Func E Unit :=
  fn1 "sd" (val 0 tyInt) divBody 2 { requires := #[{ region := guarded }] }
def gMod : Module.Raw E Unit := oneFn "guardedReq" gFn

#guard checks gMod

/-- `sd` of `gMod` takes an integer and returns one. -/
theorem g_sig (m : theory.Model) : m.interp.sig gFn = some ([M.int], M.int) :=
  (sig_eq m _).trans (by dyn_kernel_rfl)

/-- `sd(x)` of `gMod`, called from the state `s`. -/
def gE (m : theory.Model) (s : m.interp.S) (x : Int) : Entry m.interp gMod :=
  ⟨call1 (g_sig m) x, s⟩
/-- The context of `guarded` at the call `gE m s x`. -/
def gCtx (m : theory.Model) (s : m.interp.S) (x : Int) :
    ContractSem.Ctx (Dyn m.interp.I) m.interp.S :=
  ⟨(gE m s x).call.vals, s, s, 0⟩

noncomputable abbrev gD (m : theory.Model) := Region.nestedDen m.interp gMod guarded
abbrev gR (m : theory.Model) : Root m.interp gMod := .spec
noncomputable def gStart (m : theory.Model) (s : m.interp.S) (x : Int) : Conf m.interp E Unit :=
  (Conf.region? guarded (gCtx m s x) []).getD (Conf.idle s)
/-- Where `guarded` asks whether `x = 0`. -/
noncomputable def gEq₁ (m : theory.Model) (s : m.interp.S) (x : Int) : Conf m.interp E Unit :=
  (gStart m s x).after (gD m) (gR m) 2
/-- Where `guarded` goes on after the answer `b` to whether `x = 0`. -/
noncomputable def gRes₁ (m : theory.Model) (s : m.interp.S) (x : Int) (b : Bool) :
    Conf m.interp E Unit :=
  ((gEq₁ m s x).resumeEq? b).getD (Conf.idle s)
/-- Where `guarded` asks whether `1 / x = 1`. -/
noncomputable def gEq₂ (m : theory.Model) (s : m.interp.S) (x : Int) : Conf m.interp E Unit :=
  (gRes₁ m s x false).after (gD m) (gR m) 7
/-- Where `guarded` goes on after the answer `b` to whether `1 / x = 1`. -/
noncomputable def gRes₂ (m : theory.Model) (s : m.interp.S) (x : Int) (b : Bool) :
    Conf m.interp E Unit :=
  ((gEq₂ m s x).resumeEq? b).getD (Conf.idle s)

/-- `guarded` starts at `gStart` at the call `gE m s x`. -/
private theorem g_start : ∀ (m : theory.Model) (s : m.interp.S) (x : Int),
    Conf.region? guarded (gCtx m s x) [] = some (gStart m s x) := by kernel_rfl_forall
/-- The first two steps of `guarded` are deterministic. -/
private theorem g_eq₁_at : ∀ (m : theory.Model) (s : m.interp.S) (x : Int),
    (gStart m s x).detN m.interp (gD m) (gR m) 2 = some (.running (gEq₁ m s x)) := by
  kernel_rfl_forall
/-- Two steps in, `guarded` asks whether `x = 0`. -/
private theorem g_eq₁ : ∀ (m : theory.Model) (s : m.interp.S) (x : Int),
    (gEq₁ m s x).eq? = some ⟨M.int, x, (0 : Int)⟩ := by kernel_rfl_forall
/-- `guarded` takes every answer to whether `x = 0`. -/
private theorem g_res₁ : ∀ (m : theory.Model) (s : m.interp.S) (x : Int) (b : Bool),
    (gEq₁ m s x).resumeEq? b = some (gRes₁ m s x b) := by kernel_rfl_forall
/-- After the answer that `x = 0`, `guarded` returns `false`. -/
private theorem g_no : ∀ (m : theory.Model) (s : m.interp.S) (x : Int),
    (gRes₁ m s x true).detN m.interp (gD m) (gR m) 10 =
      some (.ended (.done ⟨M.bool, false⟩ s)) := by kernel_rfl_forall

/-- At a positive `x`, the seven steps of `guarded` after the answer that `x ≠ 0` are
deterministic. -/
private theorem g_eq₂_at_pos : ∀ (m : theory.Model) (s : m.interp.S) (n : Nat),
    (gRes₁ m s (Int.ofNat (n + 1)) false).detN m.interp (gD m) (gR m) 7 =
      some (.running (gEq₂ m s (Int.ofNat (n + 1)))) := by kernel_rfl_forall
/-- At a positive `x`, seven steps after the answer that `x ≠ 0`, `guarded` asks whether
`1 / x = 1`. -/
private theorem g_eq₂_pos : ∀ (m : theory.Model) (s : m.interp.S) (n : Nat),
    (gEq₂ m s (Int.ofNat (n + 1))).eq? =
      some ⟨M.int, (1 : Int) / Int.ofNat (n + 1), (1 : Int)⟩ := by kernel_rfl_forall
/-- At a positive `x`, `guarded` takes every answer to whether `1 / x = 1`. -/
private theorem g_res₂_pos : ∀ (m : theory.Model) (s : m.interp.S) (n : Nat) (b : Bool),
    (gEq₂ m s (Int.ofNat (n + 1))).resumeEq? b = some (gRes₂ m s (Int.ofNat (n + 1)) b) := by
  kernel_rfl_forall
/-- At a positive `x`, after the answer `b` to whether `1 / x = 1`, `guarded` returns `b`. -/
private theorem g_rest_pos : ∀ (m : theory.Model) (s : m.interp.S) (n : Nat) (b : Bool),
    (gRes₂ m s (Int.ofNat (n + 1)) b).detN m.interp (gD m) (gR m) 10 =
      some (.ended (.done ⟨M.bool, b⟩ s)) := by kernel_rfl_forall
/-- At a negative `x`, the seven steps of `guarded` after the answer that `x ≠ 0` are
deterministic. -/
private theorem g_eq₂_at_neg : ∀ (m : theory.Model) (s : m.interp.S) (n : Nat),
    (gRes₁ m s (Int.negSucc n) false).detN m.interp (gD m) (gR m) 7 =
      some (.running (gEq₂ m s (Int.negSucc n))) := by kernel_rfl_forall
/-- At a negative `x`, seven steps after the answer that `x ≠ 0`, `guarded` asks whether
`1 / x = 1`. -/
private theorem g_eq₂_neg : ∀ (m : theory.Model) (s : m.interp.S) (n : Nat),
    (gEq₂ m s (Int.negSucc n)).eq? =
      some ⟨M.int, (1 : Int) / Int.negSucc n, (1 : Int)⟩ := by kernel_rfl_forall
/-- At a negative `x`, `guarded` takes every answer to whether `1 / x = 1`. -/
private theorem g_res₂_neg : ∀ (m : theory.Model) (s : m.interp.S) (n : Nat) (b : Bool),
    (gEq₂ m s (Int.negSucc n)).resumeEq? b = some (gRes₂ m s (Int.negSucc n) b) := by
  kernel_rfl_forall
/-- At a negative `x`, after the answer `b` to whether `1 / x = 1`, `guarded` returns `b`. -/
private theorem g_rest_neg : ∀ (m : theory.Model) (s : m.interp.S) (n : Nat) (b : Bool),
    (gRes₂ m s (Int.negSucc n) b).detN m.interp (gD m) (gR m) 10 =
      some (.ended (.done ⟨M.bool, b⟩ s)) := by kernel_rfl_forall

/-- After the answer that `x ≠ 0`, `guarded` returns whether `1 / x = 1`. -/
private theorem g_nonzero (m : theory.Model) (s : m.interp.S) (x : Int) (hx : x ≠ 0) :
    (gRes₁ m s x false).detN m.interp (gD m) (gR m) (7 + 1 + 10) =
      some (.ended (.done ⟨M.bool, decide ((1 : Int) / x = 1)⟩ s)) := by
  rcases x with (_ | n) | n
  · exact absurd rfl hx
  · exact Conf.detN_past_eq (g_eq₂_at_pos m s n) (g_eq₂_pos m s n)
      (decide_eq_true_iff (p := @Eq Int _ 1)).symm (g_res₂_pos m s n _) (g_rest_pos m s n _)
  · exact Conf.detN_past_eq (g_eq₂_at_neg m s n) (g_eq₂_neg m s n)
      (decide_eq_true_iff (p := @Eq Int _ 1)).symm (g_res₂_neg m s n _) (g_rest_neg m s n _)

/-- At `x = 0`, `guarded` is `false`, in every model and state. -/
private theorem guarded_zero (m : theory.Model) (s : m.interp.S) :
    den m.interp gMod guarded (gCtx m s 0) [] = .value ⟨M.bool, false⟩ :=
  Region.den_of_detN (g_start m s 0) (Conf.detN_past_eq (g_eq₁_at m s 0)
    (g_eq₁ m s 0) (iff_of_true rfl rfl) (g_res₁ m s 0 true) (g_no m s 0))

/-- **`guarded` is a Boolean** at every integer, in every model and state. -/
theorem guarded_den (m : theory.Model) (s : m.interp.S) (x : Int) : ∃ b : Bool,
    den m.interp gMod guarded (gCtx m s x) [] = .value ⟨M.bool, b⟩ := by
  by_cases hx : x = 0
  · subst hx
    exact ⟨false, guarded_zero m s⟩
  · exact ⟨_, Region.den_of_detN (g_start m s x) (Conf.detN_past_eq (g_eq₁_at m s x)
      (g_eq₁ m s x) (iff_of_false hx Bool.false_ne_true) (g_res₁ m s x false)
      (g_nonzero m s x hx))⟩

/-- **The preconditions of `gMod` are decided** over the full family, at every entry. -/
theorem guarded_requiresDecided : theory.RequiresDecided gMod theory.full := by
  intro m _ ⟨c, s⟩ _ _
  obtain ⟨xs, rfl⟩ := oneFn_call (g_sig m) c
  cases xs with
  | cons x xs =>
    cases xs
    obtain ⟨b, hb⟩ := guarded_den m s x
    exact reqDecided_of_one (k := { region := guarded }) (b := b) rfl hb

/-- **`sd(0)` of `gMod` is not admitted**, in any model and state: its `requires` is decided false
there, so the whole program doesn't start `sd` at `0`. -/
theorem g_zero_not_admitted (m : theory.Model) (s : m.interp.S) :
    ¬ Admitted m.interp gMod (gE m s 0) := fun h =>
  h.pre.elim
    (not_pre_of_one (k := { region := guarded }) rfl (by
      change SpecVal.bool m.interp (den m.interp gMod guarded (gCtx m s 0) []) ≠ _
      rw [show den m.interp gMod guarded (gCtx m s 0) [] =
          .value ⟨m.interp.bool, m.interp.ofBool false⟩ from guarded_zero m s,
        SpecVal.bool_ofBool]
      simp))
    fun hn =>
      hn (reqDecided_of_one (k := { region := guarded }) (b := false) rfl (guarded_zero m s))

/-! ## An extern's `ensures` that fails

`main() { f = @q; r = callCode(f); one = 1; d = safeDiv(one, r); ret d }`, where the extern
`q() -> Int` has the clause `ensures safeDiv(1, r) == 1`, checked or free. -/

/-- `one = 1; d = safeDiv(one, r); e = eq(d, one); ret e`, on the result `r`. -/
def safeEnsures : Region E Unit := ⟨#[block "clause" #[val 60 tyInt] #[
  .const () (val 61 tyInt) (.int 1),
  app (val 62 tyInt) (OpenTest.safeDiv.ref (e := E)) ⟨#[], rfl⟩ [61, 60],
  app (val 63 tyBool) (OpenTest.eq.ref (e := E)) ⟨#[], rfl⟩ [62, 61]] 63]⟩

/-- The module, where `q`'s clause is free exactly where `free` holds. -/
def extMod (free : Bool) : Module.Raw E Unit :=
  { name := .str .base "extEnsures", info := (), funcs := #[
    fn "main" tyInt (some (block "entry" #[] (callOf "q" ++ #[
      .const () (val 2 tyInt) (.int 1),
      app (val 3 tyInt) (OpenTest.safeDiv.ref (e := E)) ⟨#[], rfl⟩ [2, 1]]) 3)),
    fn "q" tyInt none { ensures := #[{ region := safeEnsures, free := free }] }] }

#guard checks (extMod true)
-- The checker rejects `extMod false`, as `ClauseModes` does: an extern's `ensures` clauses are
-- free.
#guard !checks (extMod false)

/-- **A checked `ensures` clause of the extern `q` breaks the clause modes** of
`extMod false`. -/
theorem ext_checked_modes : ¬ ClauseModes (extMod false) := fun h => by
  have hq := (h (fn "q" tyInt none { ensures := #[{ region := safeEnsures }] })
    (by simp [extMod])).2 { region := safeEnsures } (by simp [fn])
  simp [fn] at hq

/-- **A free `ensures` clause of the extern `q` keeps the clause modes** of `extMod true`. -/
theorem ext_free_modes : ClauseModes (extMod true) := by
  intro f hf
  simp [extMod] at hf
  rcases hf with rfl | rfl <;> exact ⟨by simp [fn], by simp [fn]⟩

/-- **`extMod false`, with the checked clause, is not verified**, under every call law and
head invariants, over every family, since it breaks the clause modes. -/
theorem ext_checked_not_verified (H : Heads) (law : Law OpenTheory.base (extMod false))
    (fam : theory.Family) : ¬ theory.ModuleVerified (extMod false) law H fam :=
  fun h => ext_checked_modes h.2.1

noncomputable abbrev eΓ := (const 0).interp

/-- `q` is the second function of `extMod b`. -/
theorem q_lt (b : Bool) : 1 < (extMod b).funcs.size := by cases b <;> decide

/-- `q` of `extMod b` takes nothing and returns an integer. -/
theorem q_sig (b : Bool) :
    OpenTheory.base.sig ((extMod b).funcs[1]'(q_lt b)) = some ([], M.int) := by
  cases b <;> dyn_kernel_rfl

/-- The call of `q` of `extMod b`. -/
noncomputable def qCall (b : Bool) : Invocation eΓ (extMod b) :=
  inv 1 (q_lt b) M.int ((sig_eq _ _).trans (q_sig b))

/-- At the reply `0` of `q`, `safeEnsures` fails at its division. -/
private theorem q_zero_run : ∀ b : Bool,
    Region.detN eΓ (extMod b) safeEnsures ⟨(qCall b).vals, s₀ _, s₀ _, 0⟩ [⟨M.int, (0 : Int)⟩] 10 =
      some (.ended (.failed [] ⟨.base, [], ⟨lbl "clause", 1⟩⟩ divZero)) := by kernel_rfl_forall

/-- **`q`'s clause `safeEnsures` is undefined at the reply `0`.** -/
theorem q_zero_undefined (b : Bool) :
    Region.den eΓ (extMod b) safeEnsures ⟨(qCall b).vals, s₀ _, s₀ _, 0⟩ [⟨M.int, (0 : Int)⟩] =
      .undefined :=
  Region.den_failed_of_run (q_zero_run b)

/-- Every integer reply of `q` from the empty state keeps what every call keeps, under the call
law of cells. -/
private theorem q_lawful (b : Bool) (n : Int) :
    Lawful eΓ (extMod b) ((const 0).law (cellLaw _ _)) (qCall b) (s₀ _) n (s₀ _) := by
  refine And.intro (And.intro (fun _ h => absurd rfl h) (fun _ h => absurd rfl h))
    (And.intro (And.intro (fun _ x h => ⟨x, h, rfl⟩) (fun _ _ h => h))
      (fun _ => And.intro (fun x hx => ?_) (s₀_ok _)))
  rcases List.mem_cons.mp hx with rfl | hx
  · exact valid_int _ n
  · exact nomatch hx

/-- `q` has no `writes` frame, so its frame holds from the empty state to itself. -/
private theorem q_frame (b : Bool) : FrameOk eΓ (extMod b) (qCall b) (s₀ _) (s₀ _) := by
  have hframe : frameOf eΓ (den eΓ (extMod b)) (qCall b) (s₀ _) = .none := by
    cases b <;> dyn_kernel_rfl
  unfold FrameOk; rw [hframe]; trivial

/-- **With the free clause, `q` may reply `0`** from the empty state, under the call law of
cells: the free clause assumes nothing where it is undefined. -/
theorem free_allowed : Allowed eΓ (extMod true) ((const 0).law (cellLaw _ _)) (qCall true)
    (s₀ _) (0 : Int) (s₀ _) := by
  refine ⟨fun k hk => ?_, q_frame true, q_lawful true 0⟩
  obtain rfl := List.mem_singleton.mp hk
  exact Or.inl (q_zero_undefined true)

/-- **With the checked clause, `q` may not reply `0`** from the empty state: a checked clause
holds at every reply, and this one is undefined at `0`. -/
theorem checked_not_allowed : ¬ Allowed eΓ (extMod false) ((const 0).law (cellLaw _ _))
    (qCall false) (s₀ _) (0 : Int) (s₀ _) := by
  rintro ⟨hp, -, -⟩
  have hk : SpecVal.bool eΓ (Region.den eΓ (extMod false) safeEnsures
      ⟨(qCall false).vals, s₀ _, s₀ _, 0⟩ [⟨M.int, (0 : Int)⟩]) = .value true :=
    hp { region := safeEnsures } (List.mem_singleton.mpr rfl)
  rw [q_zero_undefined false] at hk
  cases hk

/-- `main` of `extMod true`, called from the empty state. -/
noncomputable def extE : Entry eΓ (extMod true) := mainE (by decide) (by dyn_kernel_rfl) (const 0)
noncomputable abbrev xD := den eΓ (extMod true)
noncomputable abbrev xR : Root eΓ (extMod true) := .fn extE.call extE.state
/-- The calls of the whole program `extMod true`, under the call law of cells. -/
noncomputable abbrev xC : Calls eΓ (extMod true) :=
  callsBy eΓ (extMod true) ((const 0).law (cellLaw _ _)) allFns
/-- Where `main` of `extMod true` goes on after `q` replies `0`. -/
noncomputable def extA : Conf eΓ E Unit :=
  ((extE.at 2).resumeCall? ⟨M.int, (0 : Int)⟩ (s₀ _)).getD (Conf.idle (s₀ _))

/-- Under the call law of cells, `q` of `extMod true` replies `0` from the empty state. -/
private theorem q_reply : xC (qCall true) (s₀ _) (.ends (.done (0 : Int) (s₀ _))) :=
  ⟨0, by dyn_kernel_rfl, free_allowed⟩

/-- **Where `q` replies `0`, `main` of `extMod true` fails at its division.** -/
theorem ext_ends : Ends eΓ (extMod true) xC extE (.failed [] (site "main" 3) divZero) := by
  have hc : (extE.at 2).nextCall? xD xR = some (qCall true) := by dyn_kernel_rfl
  have hnow : (extE.at 2).now = s₀ _ := by dyn_kernel_rfl
  have hr : (extE.at 2).resumeCall? ⟨M.int, (0 : Int)⟩ (s₀ _) = some extA := by dyn_kernel_rfl
  exact Entry.ends_of_run 2 (by dyn_kernel_rfl : extE.detN 2 = some (.running (extE.at 2))) <|
    .cons (Step.of_call_done hc (hnow ▸ q_reply) hr) <|
    Run.of_detN 10 (by dyn_kernel_rfl : extA.detN _ xD xR 10 =
      some (.ended (.failed [] (site "main" 3) divZero)))

/-- **The division in `main` of `extMod true` is refuted** over the full family, under the
call law of cells. -/
theorem ext_free_refuted : Refuted theory.full
    (fun m => Whole m.interp (extMod true) (m.law (cellLaw _ _)) noHeads allRoots)
    fun _ => .check (site "main" 3) :=
  ⟨const 0, trivial, extE,
    ⟨trivial, (by dyn_kernel_rfl), Admitted.mk (.inl (by unfold Pre; dyn_kernel_rfl))
      (And.intro (fun _ hx => nomatch hx) (s₀_ok _))⟩,
    trivial, extE, [], .root, .inl ⟨_, ext_ends⟩⟩

/-- **`extMod true`, with the free clause, is not verified** over the full family, under the
call law of cells. -/
theorem ext_free_not_verified :
    ¬ theory.ModuleVerified (extMod true) (cellLaw _ _) noHeads theory.full :=
  Refuted.not_moduleVerified ext_free_refuted

/-! ## A gap in a function's own `requires`

`r(x : Int) requires forallGap(isZeroBody) { b = false; u = assert(b); z = 0; ret z }`. -/

/-- `body(i : Int) { z = 0; e = eq(i, z); ret e }`. -/
def isZeroBody : Region E Unit :=
  ⟨#[block "body" #[val 21 tyInt] #[.const () (val 22 tyInt) (.int 0),
    app (val 23 tyBool) (OpenTest.eq.ref (e := E)) ⟨#[], rfl⟩ [21, 22]] 23]⟩

/-- `b = forallGap(isZeroBody); ret b`. -/
def gapReq : Region E Unit := ⟨#[block "clause" #[] #[
  .apply () (val 20 tyBool) (OpenTest.forallGap.ref (e := E)) ⟨#[], rfl⟩ #[] #[] #[isZeroBody]]
  20]⟩

def gapFn : Func E Unit :=
  fn1 "r" (val 0 tyInt) assertFalse 3 { requires := #[{ region := gapReq }] }
def gapReqMod : Module.Raw E Unit := oneFn "gapReq" gapFn

#guard checks gapReqMod

/-- `r` of `gapReqMod` takes an integer and returns one. -/
theorem gap_sig (m : theory.Model) : m.interp.sig gapFn = some ([M.int], M.int) :=
  (sig_eq m _).trans (by dyn_kernel_rfl)

/-- `r(x)` of `gapReqMod`, called from the state `s`. -/
def gapE (m : theory.Model) (s : m.interp.S) (x : Int) : Entry m.interp gapReqMod :=
  ⟨call1 (gap_sig m) x, s⟩

/-- At every `x`, `gapReq` ends unsupported at `forallGap`, which has no reading. -/
private theorem gap_req_run : ∀ (m : theory.Model) (s : m.interp.S) (x : Int),
    Region.detN m.interp gapReqMod gapReq ⟨(gapE m s x).call.vals, s, s, 0⟩ [] 10 =
      some (.ended (.unsupported [] ⟨.base, [], ⟨lbl "clause", 0⟩⟩ .illTyped)) := by
  kernel_rfl_forall

/-- The precondition of `r(x)` of `gapReqMod` is not decided. -/
private theorem gap_not_decided (m : theory.Model) (s : m.interp.S) (x : Int) :
    ¬ ReqDecided m.interp gapReqMod (gapE m s x) :=
  not_reqDecided_of_one (k := { region := gapReq }) rfl
    (.inr ⟨_, Region.den_unsupported_of_run (gap_req_run m s x)⟩)

/-- **The preconditions of `gapReqMod` are not decided** over the full family: `r(0)` from
the empty state is a sound entry, where the clause is unsupported. -/
theorem gap_not_requiresDecided : ¬ theory.RequiresDecided gapReqMod theory.full := fun h =>
  gap_not_decided (const 0) (s₀ _) 0 (h (const 0) trivial _ (by dyn_kernel_rfl)
    (And.intro (fun _ hx => by obtain rfl := List.mem_singleton.mp hx; exact valid_int _ 0)
      (s₀_ok _)))

/-- **`gapReqMod` is not verified** over the full family, since its preconditions are not
decided. -/
theorem gap_not_verified : ¬ theory.ModuleVerified gapReqMod law noHeads theory.full :=
  fun h => gap_not_requiresDecided h.2.2.1

/-- `r(0)` of `gapReqMod` fails at its `assert`, from the empty state. -/
private theorem gap_body_detN :
    (gapE (const 0) (s₀ _) 0).detN 10 = some (.ended (.failed [] (site "r" 1) assertFails)) := by
  dyn_kernel_rfl

/-- **The whole program `gapReqMod` refutes `r`'s `assert`** over the full family: its
precondition is not decided, so `r(0)` from the empty state is an admitted entry. -/
theorem gap_whole_refuted : Refuted theory.full (whole gapReqMod) fun _ => .check (site "r" 1) :=
  ⟨const 0, trivial, gapE (const 0) (s₀ _) 0,
    ⟨trivial, by dyn_kernel_rfl, .inr (gap_not_decided (const 0) (s₀ _) 0),
      And.intro (fun _ hx => by obtain rfl := List.mem_singleton.mp hx; exact valid_int _ 0)
        (s₀_ok _)⟩,
    trivial, gapE (const 0) (s₀ _) 0, [], .root, .inl ⟨_, (Entry.ends_only 10 gap_body_detN _).1⟩⟩

/-! ## A `requires` that reads a cell parameter

`p(c : Ref Int) requires get(c) == 0 { z = 0; ret z }`. -/

/-- `v = refGet(c); z = 0; e = eq(v, z); ret e`. -/
def cellReq : Region E Unit := ⟨#[block "clause" #[] #[
  app (val 70 tyInt) (Base.refGet.ref (e := E)) ⟨#[.ty tyInt], rfl⟩ [0],
  .const () (val 71 tyInt) (.int 0),
  app (val 72 tyBool) (OpenTest.eq.ref (e := E)) ⟨#[], rfl⟩ [70, 71]] 72]⟩

def cellFn : Func E Unit :=
  fn1 "p" (val 0 tyRefInt) zeroBody 1 { requires := #[{ region := cellReq }] }
def cellMod : Module.Raw E Unit := oneFn "cellReq" cellFn

#guard checks cellMod

/-- `p` of `cellMod` takes a ref of an integer and returns an integer. -/
theorem cell_sig (m : theory.Model) : m.interp.sig cellFn = some ([Ty.ref M.int], M.int) :=
  (sig_eq m _).trans (by dyn_kernel_rfl)

/-- `p(r)` of `cellMod`, called from the state `s`. -/
def cellE (m : theory.Model) (s : m.interp.S) (r : m.interp.I (Ty.ref M.int)) :
    Entry m.interp cellMod :=
  ⟨call1 (cell_sig m) r, s⟩
/-- The context of `cellReq` at the call `cellE m s r`. -/
def cCtx (m : theory.Model) (s : m.interp.S) (r : m.interp.I (Ty.ref M.int)) :
    ContractSem.Ctx (Dyn m.interp.I) m.interp.S :=
  ⟨(cellE m s r).call.vals, s, s, 0⟩

noncomputable abbrev cD (m : theory.Model) := Region.nestedDen m.interp cellMod cellReq
abbrev cR (m : theory.Model) : Root m.interp cellMod := .spec
noncomputable def cStart (m : theory.Model) (s : m.interp.S) (r : m.interp.I (Ty.ref M.int)) :
    Conf m.interp E Unit :=
  (Conf.region? cellReq (cCtx m s r) []).getD (Conf.idle s)
/-- Where `cellReq` reads the cell that `r` names. -/
noncomputable def cGet (m : theory.Model) (s : m.interp.S) (r : m.interp.I (Ty.ref M.int)) :
    Conf m.interp E Unit :=
  (cStart m s r).after (cD m) (cR m) 1
/-- Where `cellReq` goes on after the read gives `n`. -/
noncomputable def cAfter (m : theory.Model) (s : m.interp.S) (r : m.interp.I (Ty.ref M.int))
    (n : Int) : Conf m.interp E Unit :=
  ((cGet m s r).getAt? ⟨M.int, n⟩).getD (Conf.idle s)
/-- Where `cellReq` goes on after it learns whether `n = 0`. -/
noncomputable def cRes (m : theory.Model) (s : m.interp.S) (r : m.interp.I (Ty.ref M.int))
    (n : Int) : Conf m.interp E Unit :=
  (((cAfter m s r n).after (cD m) (cR m) 3).resumeEq? (decide (n = 0))).getD (Conf.idle s)

/-- `cellReq` starts at `cStart` at the call `cellE m s r`. -/
private theorem c_start : ∀ (m : theory.Model) (s : m.interp.S) (r : m.interp.I (Ty.ref M.int)),
    Conf.region? cellReq (cCtx m s r) [] = some (cStart m s r) := by kernel_rfl_forall
/-- The first step of `cellReq` is deterministic. -/
private theorem c_get_at : ∀ (m : theory.Model) (s : m.interp.S) (r : m.interp.I (Ty.ref M.int)),
    (cStart m s r).detN m.interp (cD m) (cR m) 1 = some (.running (cGet m s r)) := by
  kernel_rfl_forall
/-- One step in, `cellReq` reads the cell that `r` names, as an integer. -/
private theorem c_reads : ∀ (m : theory.Model) (s : m.interp.S) (r : m.interp.I (Ty.ref M.int)),
    (cGet m s r).reads? = some (M.int, Ref.loc (σ := Run) r) := by kernel_rfl_forall
/-- One step in, the state of `cellReq` is the state of the call. -/
private theorem c_cur : ∀ (m : theory.Model) (s : m.interp.S) (r : m.interp.I (Ty.ref M.int)),
    (cGet m s r).cur = s := by kernel_rfl_forall
/-- The read of `cellReq` takes every integer `n`. -/
private theorem c_getAt : ∀ (m : theory.Model) (s : m.interp.S)
    (r : m.interp.I (Ty.ref M.int)) (n : Int),
    (cGet m s r).getAt? ⟨M.int, n⟩ = some (cAfter m s r n) := by kernel_rfl_forall
/-- The three steps of `cellReq` after the read are deterministic. -/
private theorem c_eq_at : ∀ (m : theory.Model) (s : m.interp.S)
    (r : m.interp.I (Ty.ref M.int)) (n : Int),
    (cAfter m s r n).detN m.interp (cD m) (cR m) 3 =
      some (.running ((cAfter m s r n).after (cD m) (cR m) 3)) := by kernel_rfl_forall
/-- Three steps after the read gives `n`, `cellReq` asks whether `n = 0`. -/
private theorem c_eq : ∀ (m : theory.Model) (s : m.interp.S)
    (r : m.interp.I (Ty.ref M.int)) (n : Int),
    ((cAfter m s r n).after (cD m) (cR m) 3).eq? = some ⟨M.int, n, (0 : Int)⟩ := by
  kernel_rfl_forall
/-- `cellReq` takes the answer to whether `n = 0`. -/
private theorem c_res : ∀ (m : theory.Model) (s : m.interp.S)
    (r : m.interp.I (Ty.ref M.int)) (n : Int),
    ((cAfter m s r n).after (cD m) (cR m) 3).resumeEq? (decide (n = 0)) =
      some (cRes m s r n) := by
  kernel_rfl_forall
/-- After the answer to whether `n = 0`, `cellReq` returns it. -/
private theorem c_rest : ∀ (m : theory.Model) (s : m.interp.S)
    (r : m.interp.I (Ty.ref M.int)) (n : Int),
    (cRes m s r n).detN m.interp (cD m) (cR m) 10 =
      some (.ended (.done ⟨M.bool, decide (n = 0)⟩ s)) := by kernel_rfl_forall

/-- **Where the cell that `r` names holds the integer `n`, `cellReq` returns whether
`n = 0`.** -/
theorem cell_den (m : theory.Model) (s : m.interp.S) (r : m.interp.I (Ty.ref M.int)) (n : Int)
    (hc : s.cells (Ref.loc (σ := Run) r) = some ⟨M.int, n⟩) :
    den m.interp cellMod cellReq (cCtx m s r) [] = .value ⟨M.bool, decide (n = 0)⟩ :=
  Region.den_of_detN (c_start m s r) <|
    Conf.detN_trans (1 + 1) (Conf.detN_succ_of 1 (c_get_at m s r)
      (Conf.det_get (c_reads m s r) ((c_cur m s r).symm ▸ hc) (c_getAt m s r n))) <|
    Conf.detN_past_eq (c_eq_at m s r n) (c_eq m s r n)
      (decide_eq_true_iff (p := @Eq Int n 0)).symm (c_res m s r n) (c_rest m s r n)

/-- **The preconditions of `cellMod` are decided** over the full family: at a sound entry,
the argument names a live cell that holds an integer. -/
theorem cell_requiresDecided : theory.RequiresDecided cellMod theory.full := by
  rintro m - ⟨c, s⟩ - ⟨hv, -⟩
  obtain ⟨xs, rfl⟩ := oneFn_call (cell_sig m) c
  cases xs with
  | cons r xs =>
    cases xs
    obtain ⟨⟨t, n⟩, hc, ht⟩ :=
      hv ⟨_, r⟩ (List.mem_singleton.mpr rfl) ⟨_, r⟩ (.root (List.mem_singleton.mpr rfl))
    cases ht
    exact reqDecided_of_one (k := { region := cellReq }) rfl (cell_den m s r n hc)

end

/-! ## Axioms

The key results use only Lean's standard axioms. -/

/--
info: 'Strata.Dyn.ContractSemTest.OpenRequires.pick_not_verified'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms pick_not_verified

/--
info: 'Strata.Dyn.ContractSemTest.OpenRequires.pick_whole_refuted'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms pick_whole_refuted

/--
info: 'Strata.Dyn.ContractSemTest.OpenRequires.pickDiv_chosen'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms pickDiv_chosen

/--
info: 'Strata.Dyn.ContractSemTest.OpenRequires.or_not_verified'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms or_not_verified

/--
info: 'Strata.Dyn.ContractSemTest.OpenRequires.or_whole_refuted'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms or_whole_refuted

/--
info: 'Strata.Dyn.ContractSemTest.OpenRequires.guarded_requiresDecided'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms guarded_requiresDecided

/--
info: 'Strata.Dyn.ContractSemTest.OpenRequires.g_zero_not_admitted'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms g_zero_not_admitted

/--
info: 'Strata.Dyn.ContractSemTest.OpenRequires.ext_checked_not_verified'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms ext_checked_not_verified

/--
info: 'Strata.Dyn.ContractSemTest.OpenRequires.checked_not_allowed'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms checked_not_allowed

/--
info: 'Strata.Dyn.ContractSemTest.OpenRequires.free_allowed'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms free_allowed

/--
info: 'Strata.Dyn.ContractSemTest.OpenRequires.ext_free_not_verified'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms ext_free_not_verified

/--
info: 'Strata.Dyn.ContractSemTest.OpenRequires.gap_not_verified'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms gap_not_verified

/--
info: 'Strata.Dyn.ContractSemTest.OpenRequires.gap_whole_refuted'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms gap_whole_refuted

/--
info: 'Strata.Dyn.ContractSemTest.OpenRequires.cell_requiresDecided'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms cell_requiresDecided

end Strata.Dyn.ContractSemTest.OpenRequires
