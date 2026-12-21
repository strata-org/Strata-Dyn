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
# The head invariants are trusted

`main() { z = 0; jump head(z) }`, where `head(i) { u = loopInvariant(false); t = true;
branch(t) done() body() }`, `body() { jump head(i) }` and `done() { ret i }`, states the loop
invariant `false`.  Whether its head obligation fails depends only on `H`, the heads that the
translation states:

* where the invariant is conditional on no other, it fails at its first visit (`owed_refuted`);
* where it is conditional on itself, it never fails (`not_headFailsAt_self`), so the module is
  verified over the full family (`self_verified`).

So a verdict holds only as far as `H` is right.
-/

namespace Strata.Dyn.ContractSemTest.OpenGuard

open Exec ContractSem Helpers OpenTheory OpenVerdict

@[expose] public section

/-- The loop invariant `false`. -/
def falseInv : Region E Unit := ⟨#[block "inv" #[] #[.const () (val 3 tyBool) (.bool false)] 3]⟩

/-- `z = 0; jump head(z)`. -/
def entryBlk : Block E Unit :=
  { label := lbl "entry", params := #[], instrs := #[.const () (val 0 tyInt) (.int 0)],
    term := .jump () ⟨lbl "head", #[⟨0⟩]⟩, info := () }
/-- `head(i) { u = loopInvariant(false); t = true; branch(t) done() body() }`. -/
def headBlk : Block E Unit :=
  { label := lbl "head", params := #[val 1 tyInt],
    instrs := #[.apply () (val 2 tyUnit) (Base.loopInvariant.ref (e := E)) ⟨#[], rfl⟩ #[] #[]
        #[falseInv],
      .const () (val 4 tyBool) (.bool true)],
    term := .branch () ⟨4⟩ ⟨lbl "done", #[]⟩ ⟨lbl "body", #[]⟩, info := () }
/-- `body() { jump head(i) }`, the loop's back edge. -/
def bodyBlk : Block E Unit :=
  { label := lbl "body", params := #[], instrs := #[], term := .jump () ⟨lbl "head", #[⟨1⟩]⟩,
    info := () }

def loopMain : Func E Unit :=
  let f := { fn "main" tyInt (some entryBlk) with
    blocks := #[entryBlk, headBlk, bodyBlk, block "done" #[] #[] 1] }
  { f with names := valueNames f }

def loopMod : Module.Raw E Unit := oneFn "loop" loopMain

#guard checks loopMod

def loopE : (m : theory.Model) → Entry m.interp loopMod := mainE (by decide) (by dyn_kernel_rfl)

/-- The head invariant's site. -/
def headSite : Site := ⟨.str .base "main", [], ⟨lbl "head", 0⟩⟩

/-- The loop's entry from the state `s`. -/
def loopAt (m : theory.Model) (s : m.interp.S) : Entry m.interp loopMod := ⟨(loopE m).call, s⟩

/-- Three steps in, the run is at the head invariant. -/
theorem loop_head : ∀ (m : theory.Model) (s : m.interp.S),
    (loopAt m s).detN 3 = some (.running ((loopAt m s).at 3)) := by
  kernel_rfl_forall

/-- The loop runs once and returns `0`. -/
theorem loop_done : ∀ (m : theory.Model) (s : m.interp.S),
    (loopAt m s).detN 20 = some (.ended (.done ⟨M.int, (0 : Int)⟩ s)) := by
  kernel_rfl_forall

/-- Where the invariant's region starts at the head. -/
noncomputable def invStart (m : theory.Model) (s : m.interp.S) : Conf m.interp E Unit :=
  (Conf.region? falseInv ((loopAt m s).at 3).binderCtx []).getD (Conf.idle s)

/-- The invariant's region starts, with no arguments, at the head. -/
theorem inv_start : ∀ (m : theory.Model) (s : m.interp.S),
    Conf.region? falseInv ((loopAt m s).at 3).binderCtx [] = some (invStart m s) := by
  kernel_rfl_forall
/-- The region returns `false`. -/
theorem inv_run : ∀ (m : theory.Model) (s : m.interp.S),
    (invStart m s).detN m.interp (Region.nestedDen m.interp loopMod falseInv)
      (Root.spec : Root m.interp loopMod) 10 = some (.ended (.done ⟨M.bool, false⟩ s)) := by
  kernel_rfl_forall

/-- **The invariant is false at the head**, in every model and from every state. -/
theorem inv_not_true (m : theory.Model) (s : m.interp.S) :
    SpecVal.bool m.interp (den m.interp loopMod falseInv ((loopAt m s).at 3).binderCtx []) ≠
      .value true := by
  have hv : den m.interp loopMod falseInv ((loopAt m s).at 3).binderCtx [] =
      .value ⟨M.bool, false⟩ := Region.den_of_detN (inv_start m s) (inv_run m s)
  rw [hv]
  exact fun h => by cases h.symm.trans (SpecVal.bool_ofBool (Γ := m.interp) false)

/-! ## The heads -/

/-- The head invariant is owed, and conditional on no other. -/
def owedH : Heads := ⟨fun p => p = headSite, fun _ => []⟩

/-- The same, but each invariant is conditional on itself. -/
def selfH : Heads := ⟨fun p => p = headSite, fun p => [p.point]⟩

/-- The whole program of `loopMod` in the model `m`, under the heads `H`. -/
abbrev wholeH (H : Heads) (m : theory.Model) : Sys :=
  Whole m.interp loopMod (m.law law) H allRoots

/-- **Without a guard, the head invariant fails at its first visit**, so it is refuted. -/
theorem owed_refuted : Refuted theory.full (wholeH owedH) fun _ => .head headSite := by
  obtain ⟨a₀, h₀, hrun⟩ := Entry.reach_at (C := callsBy (const 0).interp loopMod
    ((const 0).law law) allFns) 3 (loop_head (const 0) (s₀ _))
  refine ⟨const 0, trivial, loopAt (const 0) (s₀ _), main_admitted (Mod := loopMod) (h := by decide)
    (hs := by dyn_kernel_rfl) (const 0) (by dyn_kernel_rfl)
    (by unfold Pre; dyn_kernel_rfl), rfl, loopAt (const 0) (s₀ _), [], .root, a₀, _, h₀, hrun,
    by dyn_kernel_rfl, by dyn_kernel_rfl, falseInv, by dyn_kernel_rfl, fun _ hq => by simp [owedH] at hq,
    inv_not_true (const 0) (s₀ _)⟩

/-- So the module isn't verified under `owedH`. -/
theorem owed_not_verified : ¬ theory.ModuleVerified loopMod law owedH theory.full :=
  Refuted.not_moduleVerified owed_refuted

/-- **With the guard, the same loop is verified over the full family**: the head invariant
`false` is never a failure, so `H` is trusted. -/
theorem self_verified : theory.ModuleVerified loopMod law selfH theory.full := by
  refine ⟨by dyn_kernel_rfl, clauseModes_one _ _ rfl rfl, requiresDecided_one _ _ rfl _,
    ⟨const 0, trivial⟩, fun m _ o _ => Sys.SafeAt.of_detN_heads
      (fun p _ root a => not_headFailsAt_self (List.mem_singleton_self _) root a) (fun d _ => ?_) o⟩
  obtain ⟨⟨idx, lt, params, ret, sig, args⟩, s⟩ := d
  obtain rfl : idx = 0 := by simpa [loopMod, oneFn] using lt
  have h2 := sig.symm.trans ((sig_eq m _).trans
    (by dyn_kernel_rfl : OpenTheory.base.sig loopMain = some ([], M.int)))
  simp only [Option.some.injEq, Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  cases args
  exact ⟨_, _, _, loop_done m s⟩

end

/-! Both verdicts rest on Lean's standard axioms only. -/

/-- info: 'Strata.Dyn.ContractSemTest.OpenGuard.owed_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms owed_refuted

/-- info: 'Strata.Dyn.ContractSemTest.OpenGuard.self_verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms self_verified

end Strata.Dyn.ContractSemTest.OpenGuard
