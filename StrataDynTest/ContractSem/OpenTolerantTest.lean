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
# A choice in the body of a tolerant universal

`main() { b = Q(i => x = pick(); e = eq(x, i); ret e); u = assert(b); z = 0; ret z }`, where `Q`
is the strict universal `forallI` or the tolerant `forallT`.  At every index `i`, the body returns
`true` where `pick` gives `i` and `false` elsewhere, so its runs disagree and it is undefined
(`body_undefined`).  The strict universal is then undefined, and `main` fails at it
(`strict_refuted`).  The tolerant universal is true unless its body is false at some index, so it
ignores every index, and the module is verified over the full family (`tolerant_verified`),
although at each index some run makes the body false.

This pins a known gap of the contract semantics: a tolerant universal in a checked position counts
as holding where a choice makes its body undefined.
-/

namespace Strata.Dyn.ContractSemTest.OpenTolerant

open Exec ContractSem Helpers OpenTheory OpenVerdict

@[expose] public section

/-- The body `x = pick(); e = eq(x, i); ret e` over the index `i`. -/
def pickEq : Region E Unit :=
  ⟨#[block "body" #[val 20 tyInt] #[
    app (val 21 tyInt) (OpenTest.pick.ref (e := E)) ⟨#[], rfl⟩ [],
    app (val 22 tyBool) (OpenTest.eq.ref (e := E)) ⟨#[], rfl⟩ [21, 20]] 22]⟩

/-- `b = Q(pickEq)`, with `Q` the strict universal or the tolerant one. -/
def quantInsn (strict : Bool) : Instruction E Unit :=
  if strict then
    .apply () (val 0 tyBool) (OpenTest.forallI.ref (e := E)) ⟨#[], rfl⟩ #[] #[] #[pickEq]
  else
    .apply () (val 0 tyBool) (OpenTest.forallT.ref (e := E)) ⟨#[], rfl⟩ #[] #[] #[pickEq]

def uMain (strict : Bool) : Func E Unit := fn "main" tyInt (some (block "entry" #[] #[
  quantInsn strict,
  app (val 1 tyUnit) (OpenTest.assert.ref (e := E)) ⟨#[], rfl⟩ [0],
  .const () (val 2 tyInt) (.int 0)] 2))

def uMod (strict : Bool) : Module.Raw E Unit := oneFn "universal" (uMain strict)

#guard checks (uMod true)
#guard checks (uMod false)

/-- `main`'s signature. -/
theorem u_sig (strict : Bool) : OpenTheory.base.sig (uMain strict) = some ([], M.int) := by
  cases strict <;> dyn_kernel_rfl

/-- `main` of `uMod strict`, from the state `s`. -/
def uE (strict : Bool) (m : theory.Model) (s : m.interp.S) : Entry m.interp (uMod strict) :=
  ⟨inv 0 (by cases strict <;> decide) M.int ((sig_eq m _).trans (u_sig strict)), s⟩

/-! ## The body -/

/-- One step in, `main` is still running. -/
theorem u_at (strict : Bool) : ∀ (m : theory.Model) (s : m.interp.S),
    (uE strict m s).detN 1 = some (.running ((uE strict m s).at 1)) := by
  cases strict <;> kernel_rfl_forall
/-- There, `main` asks for the universal of `pickEq` over the integers, strict or tolerant. -/
theorem u_quant (strict : Bool) : ∀ (m : theory.Model) (s : m.interp.S),
    ((uE strict m s).at 1).quant? = some (pickEq, strict, .int) := by
  cases strict <;> kernel_rfl_forall

/-- The context the body sees. -/
noncomputable abbrev bctx (strict : Bool) (m : theory.Model) (s : m.interp.S) :
    ContractSem.Ctx (Dyn m.interp.I) m.interp.S :=
  ((uE strict m s).at 1).binderCtx

noncomputable abbrev bD (strict : Bool) (m : theory.Model) : Den m.interp E Unit :=
  Region.nestedDen m.interp (uMod strict) pickEq
abbrev bR (strict : Bool) (m : theory.Model) : Root m.interp (uMod strict) := .spec

/-- Where the body starts at the index `x`. -/
noncomputable def bodyAt (strict : Bool) (m : theory.Model) (s : m.interp.S) (x : Int) :
    Conf m.interp E Unit :=
  (Conf.region? pickEq (bctx strict m s) [IndexSort.int.val m.interp x]).getD (Conf.idle s)

/-- At every index `x`, the body starts in the context of `main`'s universal, at `bodyAt`. -/
theorem body_start (strict : Bool) : ∀ (m : theory.Model) (s : m.interp.S) (x : Int),
    Conf.region? pickEq (bctx strict m s) [IndexSort.int.val m.interp x] =
      some (bodyAt strict m s x) := by
  cases strict <;> kernel_rfl_forall

/-- One step in, the body is still running, at `pick`. -/
theorem body_any_at (strict : Bool) : ∀ (m : theory.Model) (s : m.interp.S) (x : Int),
    (bodyAt strict m s x).detN m.interp (bD strict m) (bR strict m) 1 =
      some (.running ((bodyAt strict m s x).after (bD strict m) (bR strict m) 1)) := by
  cases strict <;> kernel_rfl_forall

/-- Where the body goes on after `pick` gives `v`. -/
noncomputable def bodyV (strict : Bool) (m : theory.Model) (s : m.interp.S) (x v : Int) :
    Conf m.interp E Unit :=
  (((bodyAt strict m s x).after (bD strict m) (bR strict m) 1).anyAt? M.int v).getD (Conf.idle s)

/-- There, `pick` may give any integer `v`, and the body goes on at `bodyV`. -/
theorem body_any (strict : Bool) : ∀ (m : theory.Model) (s : m.interp.S) (x v : Int),
    ((bodyAt strict m s x).after (bD strict m) (bR strict m) 1).anyAt? M.int v =
      some (bodyV strict m s x v) := by
  cases strict <;> kernel_rfl_forall

/-- Two steps after `pick` gives `v`, the body is still running. -/
theorem bodyV_eq_at (strict : Bool) : ∀ (m : theory.Model) (s : m.interp.S) (x v : Int),
    (bodyV strict m s x v).detN m.interp (bD strict m) (bR strict m) 2 =
      some (.running ((bodyV strict m s x v).after (bD strict m) (bR strict m) 2)) := by
  cases strict <;> kernel_rfl_forall
/-- There, the body asks whether `v = x`. -/
theorem bodyV_eq (strict : Bool) : ∀ (m : theory.Model) (s : m.interp.S) (x v : Int),
    ((bodyV strict m s x v).after (bD strict m) (bR strict m) 2).eq? = some ⟨M.int, v, x⟩ := by
  cases strict <;> kernel_rfl_forall

/-- Where the body goes on after the answer. -/
noncomputable def bodyAns (strict : Bool) (m : theory.Model) (s : m.interp.S) (x v : Int) :
    Conf m.interp E Unit :=
  (((bodyV strict m s x v).after (bD strict m) (bR strict m) 2).resumeEq?
    (decide (v = x))).getD (Conf.idle s)

/-- After the answer to whether `v = x`, the body goes on at `bodyAns`. -/
theorem bodyV_resume (strict : Bool) : ∀ (m : theory.Model) (s : m.interp.S) (x v : Int),
    ((bodyV strict m s x v).after (bD strict m) (bR strict m) 2).resumeEq? (decide (v = x)) =
      some (bodyAns strict m s x v) := by
  cases strict <;> kernel_rfl_forall
/-- Then the body returns that answer in at most 10 steps, in the state `s`. -/
theorem bodyAns_rest (strict : Bool) : ∀ (m : theory.Model) (s : m.interp.S) (x v : Int),
    (bodyAns strict m s x v).detN m.interp (bD strict m) (bR strict m) 10 =
      some (.ended (.done ⟨M.bool, decide (v = x)⟩ s)) := by
  cases strict <;> kernel_rfl_forall

/-- **After `pick` gives `v`, the body returns whether `v = x`.** -/
theorem bodyV_detN (strict : Bool) (m : theory.Model) (s : m.interp.S) (x v : Int) :
    (bodyV strict m s x v).detN m.interp (bD strict m) (bR strict m) (2 + 1 + 10) =
      some (.ended (.done ⟨M.bool, decide (v = x)⟩ s)) :=
  Conf.detN_past_eq (bodyV_eq_at strict m s x v) (bodyV_eq strict m s x v)
    (decide_eq_true_iff (p := @Eq Int v x)).symm (bodyV_resume strict m s x v)
    (bodyAns_rest strict m s x v)

/-- A run of the body where `pick` gives `v`. -/
theorem body_run (strict : Bool) (m : theory.Model) (s : m.interp.S) (x v : Int) :
    Run m.interp (uMod strict) (bD strict m) (noCalls m.interp (uMod strict)) (bR strict m)
      (bodyAt strict m s x) (.ended (.done ⟨M.bool, decide (v = x)⟩ s)) :=
  Run.trans (Run.of_detN 1 (body_any_at strict m s x)) <|
    .cons (Step.of_anyAt? (noHandle_int m _ v) (body_any strict m s x v)) <|
      Run.of_detN _ (bodyV_detN strict m s x v)

/-- **The body is undefined at every index**: one run returns `true`, another `false`, and every
run that ends returns a value. -/
theorem body_undefined (strict : Bool) (m : theory.Model) (s : m.interp.S) (x : Int) :
    den m.interp (uMod strict) pickEq (bctx strict m s) [IndexSort.int.val m.interp x] =
      .undefined := by
  refine Region.den_undefined_of_ends (body_start strict m s x) (fun y hr => ?_)
    (body_run strict m s x x) (body_run strict m s x (x + 1))
    (fun h => by
      have h' : decide (x = x) = decide (x + 1 = x) := eq_of_heq (Sigma.mk.inj h).2
      rw [decide_eq_true rfl, decide_eq_false (by omega : ¬ x + 1 = x)] at h'
      cases h')
  obtain ⟨v, a', -, ha', hr'⟩ := Run.any_inv (noHandle_int m _ 0)
    (by rw [body_any strict m s x 0]; rfl) (Run.ends_after_detN 1 (body_any_at strict m s x) hr)
  rw [body_any strict m s x v] at ha'
  cases ha'
  exact ⟨_, _, Run.end_of_detN _ (bodyV_detN strict m s x v) hr'⟩

/-- So no index makes the body's Boolean value supported. -/
theorem body_bool (strict : Bool) (m : theory.Model) (s : m.interp.S) (x : Int) :
    SpecVal.bool m.interp
      (den m.interp (uMod strict) pickEq (bctx strict m s) [IndexSort.int.val m.interp x]) =
      .undefined := by
  rw [body_undefined]; rfl

/-! ## The strict universal -/

/-- **The strict universal is undefined, so `main` fails at it**, in every model. -/
theorem strict_detN (m : theory.Model) (s : m.interp.S) :
    (uE true m s).detN (1 + 1) =
      some (.ended (.failed [] (((uE true m s).at 1).site (.fn (uE true m s).call s)) .domain)) := by
  have hk := u_at true m s
  unfold Entry.detN at hk ⊢
  cases ha : Conf.start? (uE true m s).call (uE true m s).state with
  | none => rw [ha] at hk; cases hk
  | some a =>
    rw [ha] at hk
    exact Conf.detN_succ_of 1 hk (Conf.det_quant_undefined (u_quant true m s)
      (quantVal_strict_undefined ⟨(0 : Int), body_undefined true m s 0⟩
        fun i w => by rw [body_bool true m s i]; nofun))

/-- **So the check at the strict universal is refuted** over the full family. -/
theorem strict_refuted :
    Refuted theory.full (whole (uMod true)) fun _ => .check (site "main" 0) :=
  refuted_of_detN (h := by decide) (hs := u_sig true) (const 0) (by dyn_kernel_rfl)
    (by unfold Pre; dyn_kernel_rfl) (strict_detN (const 0) (s₀ _)) (.inl ⟨.domain, by dyn_kernel_rfl⟩)

/-! ## The tolerant universal -/

/-- **The tolerant universal is true**: its body is false at no index. -/
theorem tolerant_true (m : theory.Model) (s : m.interp.S) :
    quantVal m.interp false (fun x : IndexSort.int.Vals m.interp =>
      den m.interp (uMod false) pickEq (bctx false m s) [IndexSort.int.val m.interp x]) =
      .value true := by
  rw [quantVal_tolerant fun i w => by rw [body_bool false m s i]; nofun]
  congr 1
  simp only [decide_eq_true_eq]
  rintro ⟨i, hi⟩
  rw [body_bool false m s i] at hi
  cases hi

/-- Where `main` goes on after the universal. -/
noncomputable def tAfter (m : theory.Model) (s : m.interp.S) : Conf m.interp E Unit :=
  (((uE false m s).at 1).resumeQuant? true).getD (Conf.idle s)

/-- After the answer `true` to the tolerant universal, `main` goes on at `tAfter`. -/
theorem t_resume : ∀ (m : theory.Model) (s : m.interp.S),
    ((uE false m s).at 1).resumeQuant? true = some (tAfter m s) := by
  kernel_rfl_forall
/-- Then `main` passes its `assert` and returns `0` in at most 10 steps, in the state `s`. -/
theorem t_rest : ∀ (m : theory.Model) (s : m.interp.S),
    (tAfter m s).detN m.interp (den m.interp (uMod false)) (.fn (uE false m s).call s) 10 =
      some (.ended (.done ⟨M.int, (0 : Int)⟩ s)) := by
  kernel_rfl_forall

/-- **In every model and from every state, `main` passes its `assert` and returns `0`.** -/
theorem tolerant_detN (m : theory.Model) (s : m.interp.S) :
    (uE false m s).detN (1 + 1 + 10) = some (.ended (.done ⟨M.int, (0 : Int)⟩ s)) := by
  have hk := u_at false m s
  unfold Entry.detN at hk ⊢
  cases ha : Conf.start? (uE false m s).call (uE false m s).state with
  | none => rw [ha] at hk; cases hk
  | some a =>
    rw [ha] at hk
    exact Conf.detN_trans (1 + 1) (Conf.detN_succ_of 1 hk
      (Conf.det_quant_value (u_quant false m s) (tolerant_true m s) (t_resume m s))) (t_rest m s)

/-- **So the module is verified over the full family**, although at every index some run of the
universal's body is false. -/
theorem tolerant_verified : theory.ModuleVerified (uMod false) law noHeads theory.full := by
  refine ⟨by dyn_kernel_rfl, clauseModes_one _ _ rfl rfl, requiresDecided_one _ _ rfl _,
    ⟨const 0, trivial⟩, fun m _ o _ => Sys.SafeAt.of_detN (fun _ h => h) (fun d _ => ?_) o⟩
  obtain ⟨⟨idx, lt, params, ret, sig, args⟩, s⟩ := d
  obtain rfl : idx = 0 := by simpa [uMod, oneFn] using lt
  have h2 := sig.symm.trans ((sig_eq m _).trans (u_sig false))
  simp only [Option.some.injEq, Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  cases args
  exact ⟨_, _, _, tolerant_detN m s⟩

end

/-! Both verdicts rest on Lean's standard axioms only. -/

/-- info: 'Strata.Dyn.ContractSemTest.OpenTolerant.strict_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms strict_refuted

/-- info: 'Strata.Dyn.ContractSemTest.OpenTolerant.tolerant_verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tolerant_verified

end Strata.Dyn.ContractSemTest.OpenTolerant
