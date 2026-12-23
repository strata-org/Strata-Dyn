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
# A choice in the body of a universal

`main() { b = Q(i => x = pick(); e = eq(x, i); ret e); u = assert(b); z = 0; ret z }`, where `Q`
is the strict universal `forallI` or the tolerant `forallT`.  At every index `i`, the body returns
`true` where `pick` gives `i` and `false` elsewhere, so its value depends on the choice and it is
unsupported, in any module and context (`body_chosen`).  Both universals are then unsupported, so
`main` ends unsupported at them, and the check at either one is refuted over the full family
(`quant_refuted`).

A strict universal over that body, inside a tolerant one, is unsupported too, and so is the
tolerant universal around it: the check at the tolerant universal of
`main() { b = forallT(j => c = forallI(i => …); ret c); u = assert(b); z = 0; ret z }` is refuted
(`nest_refuted`).  A tolerant universal ignores an index only where no run of its body returns.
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

/-! ## The body, in any module and context -/

abbrev bR (Mod : Module.Raw E Unit) (m : theory.Model) : Root m.interp Mod := .spec
noncomputable abbrev bD (Mod : Module.Raw E Unit) (m : theory.Model) : Den m.interp E Unit :=
  Region.nestedDen m.interp Mod pickEq

/-- Where the body starts at the index `x`, in the context `ctx`. -/
noncomputable def bodyAt (m : theory.Model) (ctx : ContractSem.Ctx (Dyn m.interp.I) m.interp.S)
    (x : Int) : Conf m.interp E Unit :=
  (Conf.region? pickEq ctx [IndexSort.int.val m.interp x]).getD (Conf.idle ctx.now)

/-- At every index `x`, the body starts at `bodyAt`. -/
theorem body_start : ∀ (m : theory.Model) (ctx : ContractSem.Ctx (Dyn m.interp.I) m.interp.S)
    (x : Int), Conf.region? pickEq ctx [IndexSort.int.val m.interp x] = some (bodyAt m ctx x) := by
  kernel_rfl_forall

/-- One step in, the body is still running, at `pick`. -/
theorem body_any_at : ∀ (Mod : Module.Raw E Unit) (m : theory.Model)
    (ctx : ContractSem.Ctx (Dyn m.interp.I) m.interp.S) (x : Int),
    (bodyAt m ctx x).detN m.interp (bD Mod m) (bR Mod m) 1 =
      some (.running ((bodyAt m ctx x).after (bD Mod m) (bR Mod m) 1)) := by
  kernel_rfl_forall

/-- Where the body goes on after `pick` gives `v`. -/
noncomputable def bodyV (Mod : Module.Raw E Unit) (m : theory.Model)
    (ctx : ContractSem.Ctx (Dyn m.interp.I) m.interp.S) (x v : Int) : Conf m.interp E Unit :=
  (((bodyAt m ctx x).after (bD Mod m) (bR Mod m) 1).anyAt? M.int v).getD (Conf.idle ctx.now)

/-- There, `pick` may give any integer `v`, and the body goes on at `bodyV`. -/
theorem body_any : ∀ (Mod : Module.Raw E Unit) (m : theory.Model)
    (ctx : ContractSem.Ctx (Dyn m.interp.I) m.interp.S) (x v : Int),
    ((bodyAt m ctx x).after (bD Mod m) (bR Mod m) 1).anyAt? M.int v =
      some (bodyV Mod m ctx x v) := by
  kernel_rfl_forall

/-- Two steps after `pick` gives `v`, the body is still running. -/
theorem bodyV_eq_at : ∀ (Mod : Module.Raw E Unit) (m : theory.Model)
    (ctx : ContractSem.Ctx (Dyn m.interp.I) m.interp.S) (x v : Int),
    (bodyV Mod m ctx x v).detN m.interp (bD Mod m) (bR Mod m) 2 =
      some (.running ((bodyV Mod m ctx x v).after (bD Mod m) (bR Mod m) 2)) := by
  kernel_rfl_forall
/-- There, the body asks whether `v = x`. -/
theorem bodyV_eq : ∀ (Mod : Module.Raw E Unit) (m : theory.Model)
    (ctx : ContractSem.Ctx (Dyn m.interp.I) m.interp.S) (x v : Int),
    ((bodyV Mod m ctx x v).after (bD Mod m) (bR Mod m) 2).eq? = some ⟨M.int, v, x⟩ := by
  kernel_rfl_forall

/-- Where the body goes on after the answer. -/
noncomputable def bodyAns (Mod : Module.Raw E Unit) (m : theory.Model)
    (ctx : ContractSem.Ctx (Dyn m.interp.I) m.interp.S) (x v : Int) : Conf m.interp E Unit :=
  (((bodyV Mod m ctx x v).after (bD Mod m) (bR Mod m) 2).resumeEq?
    (decide (v = x))).getD (Conf.idle ctx.now)

/-- After the answer to whether `v = x`, the body goes on at `bodyAns`. -/
theorem bodyV_resume : ∀ (Mod : Module.Raw E Unit) (m : theory.Model)
    (ctx : ContractSem.Ctx (Dyn m.interp.I) m.interp.S) (x v : Int),
    ((bodyV Mod m ctx x v).after (bD Mod m) (bR Mod m) 2).resumeEq? (decide (v = x)) =
      some (bodyAns Mod m ctx x v) := by
  kernel_rfl_forall
/-- Then the body returns that answer in at most 10 steps, in the context's current state. -/
theorem bodyAns_rest : ∀ (Mod : Module.Raw E Unit) (m : theory.Model)
    (ctx : ContractSem.Ctx (Dyn m.interp.I) m.interp.S) (x v : Int),
    (bodyAns Mod m ctx x v).detN m.interp (bD Mod m) (bR Mod m) 10 =
      some (.ended (.done ⟨M.bool, decide (v = x)⟩ ctx.now)) := by
  kernel_rfl_forall

/-- **After `pick` gives `v`, the body returns whether `v = x`.** -/
theorem bodyV_detN (Mod : Module.Raw E Unit) (m : theory.Model)
    (ctx : ContractSem.Ctx (Dyn m.interp.I) m.interp.S) (x v : Int) :
    (bodyV Mod m ctx x v).detN m.interp (bD Mod m) (bR Mod m) (2 + 1 + 10) =
      some (.ended (.done ⟨M.bool, decide (v = x)⟩ ctx.now)) :=
  Conf.detN_past_eq (bodyV_eq_at Mod m ctx x v) (bodyV_eq Mod m ctx x v)
    (decide_eq_true_iff (p := @Eq Int v x)).symm (bodyV_resume Mod m ctx x v)
    (bodyAns_rest Mod m ctx x v)

/-- A run of the body where `pick` gives `v`. -/
theorem body_run (Mod : Module.Raw E Unit) (m : theory.Model)
    (ctx : ContractSem.Ctx (Dyn m.interp.I) m.interp.S) (x v : Int) :
    Run m.interp Mod (bD Mod m) (noCalls m.interp Mod) (bR Mod m) (bodyAt m ctx x)
      (.ended (.done ⟨M.bool, decide (v = x)⟩ ctx.now)) :=
  Run.trans (Run.of_detN 1 (body_any_at Mod m ctx x)) <|
    .cons (Step.of_anyAt? (allNoHandle_int m) (body_any Mod m ctx x v)) <|
      Run.of_detN _ (bodyV_detN Mod m ctx x v)

/-- **The body is unsupported at every index**, in any module and context: one run returns
`true`, another `false`, and every run that ends returns a value, so its runs choose its value. -/
theorem body_chosen (Mod : Module.Raw E Unit) (m : theory.Model)
    (ctx : ContractSem.Ctx (Dyn m.interp.I) m.interp.S) (x : Int) :
    den m.interp Mod pickEq ctx [IndexSort.int.val m.interp x] = .unsupported .chosen := by
  refine Region.den_chosen_of_ends (body_start m ctx x) (fun y hr => ?_)
    (body_run Mod m ctx x x) (body_run Mod m ctx x (x + 1))
    (fun h => by
      have h' : decide (x = x) = decide (x + 1 = x) := eq_of_heq (Sigma.mk.inj h).2
      rw [decide_eq_true rfl, decide_eq_false (by omega : ¬ x + 1 = x)] at h'
      cases h')
  obtain ⟨v, a', ha', hr'⟩ := Run.any_inv (v₀ := (0 : Int)) (allNoHandle_int m)
    (by rw [body_any Mod m ctx x 0]; rfl) (Run.ends_after_detN 1 (body_any_at Mod m ctx x) hr)
  rw [body_any Mod m ctx x v] at ha'
  cases ha'
  exact ⟨_, _, Run.end_of_detN _ (bodyV_detN Mod m ctx x v) hr'⟩

/-- So no index makes the body's Boolean value supported. -/
theorem body_bool (Mod : Module.Raw E Unit) (m : theory.Model)
    (ctx : ContractSem.Ctx (Dyn m.interp.I) m.interp.S) (x : Int) :
    SpecVal.bool m.interp (den m.interp Mod pickEq ctx [IndexSort.int.val m.interp x]) =
      .unsupported .chosen := by
  rw [body_chosen]; rfl

/-- **A function whose first step asks for a universal over a body that is unsupported at every
index ends unsupported there.** -/
theorem detN_chosen {Mod : Module.Raw E Unit} {m : theory.Model} (e : Entry m.interp Mod)
    {r : Region E Unit} {strict : Bool} (hk : e.detN 1 = some (.running (e.at 1)))
    (hq : (e.at 1).quant? = some (r, strict, .int))
    (hb : ∀ x : Int, SpecVal.bool m.interp
      (den m.interp Mod r (e.at 1).binderCtx [IndexSort.int.val m.interp x]) =
        .unsupported .chosen) :
    e.detN (1 + 1) =
      some (.ended (.unsupported [] ((e.at 1).site (.fn e.call e.state)) .chosen)) := by
  unfold Entry.detN at hk ⊢
  cases ha : Conf.start? e.call e.state with
  | none => rw [ha] at hk; cases hk
  | some a =>
    rw [ha] at hk
    exact Conf.detN_succ_of 1 hk
      (Conf.det_quant_unsupported hq (quantVal_unsupported (X := Int) hb))

/-! ## The strict and the tolerant universal -/

/-- One step in, `main` is still running. -/
theorem u_at (strict : Bool) : ∀ (m : theory.Model) (s : m.interp.S),
    (uE strict m s).detN 1 = some (.running ((uE strict m s).at 1)) := by
  cases strict <;> kernel_rfl_forall
/-- There, `main` asks for the universal of `pickEq` over the integers, strict or tolerant. -/
theorem u_quant (strict : Bool) : ∀ (m : theory.Model) (s : m.interp.S),
    ((uE strict m s).at 1).quant? = some (pickEq, strict, .int) := by
  cases strict <;> kernel_rfl_forall

/-- **Both universals are unsupported, so `main` ends unsupported at them**, in every model. -/
theorem quant_detN (strict : Bool) (m : theory.Model) (s : m.interp.S) :
    (uE strict m s).detN (1 + 1) =
      some (.ended (.unsupported [] (((uE strict m s).at 1).site (.fn (uE strict m s).call s))
        .chosen)) :=
  detN_chosen _ (u_at strict m s) (u_quant strict m s) (body_bool _ m _)

/-- **So the check at either universal is refuted** over the full family. -/
theorem quant_refuted (strict : Bool) :
    Refuted theory.full (whole (uMod strict)) fun _ => .check (site "main" 0) := by
  cases strict
  · exact refuted_of_detN (h := by decide) (hs := u_sig false) (const 0) (by dyn_kernel_rfl)
      (by unfold Pre; dyn_kernel_rfl) (quant_detN false (const 0) (s₀ _))
      (.inr ⟨.chosen, by dyn_kernel_rfl⟩)
  · exact refuted_of_detN (h := by decide) (hs := u_sig true) (const 0) (by dyn_kernel_rfl)
      (by unfold Pre; dyn_kernel_rfl) (quant_detN true (const 0) (s₀ _))
      (.inr ⟨.chosen, by dyn_kernel_rfl⟩)

/-- **The tolerant module is not verified.** -/
theorem tolerant_not_verified : ¬ theory.ModuleVerified (uMod false) law noHeads theory.full :=
  (quant_refuted false).not_moduleVerified

/-! ## A strict universal inside a tolerant one

`main() { b = forallT(j => c = forallI(pickEq); ret c); u = assert(b); z = 0; ret z }`. -/

/-- The body `c = forallI(pickEq); ret c` over the index `j`. -/
def outerBody : Region E Unit :=
  ⟨#[block "outer" #[val 30 tyInt] #[
    .apply () (val 31 tyBool) (OpenTest.forallI.ref (e := E)) ⟨#[], rfl⟩ #[] #[] #[pickEq]] 31]⟩

def nestMain : Func E Unit := fn "main" tyInt (some (block "entry" #[] #[
  .apply () (val 0 tyBool) (OpenTest.forallT.ref (e := E)) ⟨#[], rfl⟩ #[] #[] #[outerBody],
  app (val 1 tyUnit) (OpenTest.assert.ref (e := E)) ⟨#[], rfl⟩ [0],
  .const () (val 2 tyInt) (.int 0)] 2))

def nestMod : Module.Raw E Unit := oneFn "nested" nestMain

#guard checks nestMod

/-- `main`'s signature. -/
theorem nest_sig : OpenTheory.base.sig nestMain = some ([], M.int) := by dyn_kernel_rfl

noncomputable abbrev oD (m : theory.Model) : Den m.interp E Unit :=
  Region.nestedDen m.interp nestMod outerBody

/-- Where the outer body starts at the index `x`, in the context `ctx`. -/
noncomputable def outerAt (m : theory.Model) (ctx : ContractSem.Ctx (Dyn m.interp.I) m.interp.S)
    (x : Int) : Conf m.interp E Unit :=
  (Conf.region? outerBody ctx [IndexSort.int.val m.interp x]).getD (Conf.idle ctx.now)

/-- At every index `x`, the outer body starts at `outerAt`. -/
theorem outer_start : ∀ (m : theory.Model) (ctx : ContractSem.Ctx (Dyn m.interp.I) m.interp.S)
    (x : Int), Conf.region? outerBody ctx [IndexSort.int.val m.interp x] =
      some (outerAt m ctx x) := by
  kernel_rfl_forall
/-- One step in, the outer body is still running. -/
theorem outer_at : ∀ (m : theory.Model) (ctx : ContractSem.Ctx (Dyn m.interp.I) m.interp.S)
    (x : Int), (outerAt m ctx x).detN m.interp (oD m) (bR nestMod m) 1 =
      some (.running ((outerAt m ctx x).after (oD m) (bR nestMod m) 1)) := by
  kernel_rfl_forall
/-- There, it asks for the strict universal of `pickEq` over the integers. -/
theorem outer_quant : ∀ (m : theory.Model) (ctx : ContractSem.Ctx (Dyn m.interp.I) m.interp.S)
    (x : Int), ((outerAt m ctx x).after (oD m) (bR nestMod m) 1).quant? =
      some (pickEq, true, .int) := by
  kernel_rfl_forall

/-- **The outer body is unsupported at every index**, in any context: its strict universal is,
since `pickEq` is at every index. -/
theorem outer_chosen (m : theory.Model) (ctx : ContractSem.Ctx (Dyn m.interp.I) m.interp.S)
    (x : Int) :
    den m.interp nestMod outerBody ctx [IndexSort.int.val m.interp x] = .unsupported .chosen := by
  have hd : ∀ ctx' args, oD m pickEq ctx' args = den m.interp nestMod pickEq ctx' args :=
    fun _ _ => dite_eq_left (by decide)
  refine Region.den_unsupported_of_detN (outer_start m ctx x)
    (Conf.detN_succ_of 1 (outer_at m ctx x) (Conf.det_quant_unsupported (outer_quant m ctx x) ?_))
  simp only [hd]
  exact quantVal_unsupported (X := Int) (body_bool nestMod m _)

/-- `main` of `nestMod`, from the state `s`. -/
def nestE (m : theory.Model) (s : m.interp.S) : Entry m.interp nestMod :=
  ⟨inv 0 (by decide) M.int ((sig_eq m _).trans nest_sig), s⟩

/-- One step in, `main` is still running. -/
theorem nest_at : ∀ (m : theory.Model) (s : m.interp.S),
    (nestE m s).detN 1 = some (.running ((nestE m s).at 1)) := by
  kernel_rfl_forall
/-- There, `main` asks for the tolerant universal of `outerBody` over the integers. -/
theorem nest_quant : ∀ (m : theory.Model) (s : m.interp.S),
    ((nestE m s).at 1).quant? = some (outerBody, false, .int) := by
  kernel_rfl_forall

/-- **The check at the tolerant universal is refuted** over the full family: `main` ends
unsupported there. -/
theorem nest_refuted : Refuted theory.full (whole nestMod) fun _ => .check (site "main" 0) :=
  refuted_of_detN (Mod := nestMod) (h := by decide) (hs := nest_sig) (const 0)
    (by dyn_kernel_rfl) (by unfold Pre; dyn_kernel_rfl)
    (detN_chosen _ (nest_at (const 0) (s₀ _)) (nest_quant (const 0) (s₀ _))
      fun x => by rw [outer_chosen]; rfl)
    (.inr ⟨.chosen, by dyn_kernel_rfl⟩)

/-- **The nested module is not verified.** -/
theorem nest_not_verified : ¬ theory.ModuleVerified nestMod law noHeads theory.full :=
  nest_refuted.not_moduleVerified

end

/-! The verdicts rest on Lean's standard axioms only. -/

/-- info: 'Strata.Dyn.ContractSemTest.OpenTolerant.quant_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms quant_refuted

/-- info: 'Strata.Dyn.ContractSemTest.OpenTolerant.tolerant_not_verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tolerant_not_verified

/-- info: 'Strata.Dyn.ContractSemTest.OpenTolerant.nest_not_verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nest_not_verified

end Strata.Dyn.ContractSemTest.OpenTolerant
