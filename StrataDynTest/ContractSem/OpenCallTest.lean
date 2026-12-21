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
# One value per open point, across a call

`main() { fp = @g; r = callCode(fp); a = 1; x = f(a); e = eq(x, r); u = assert(e); ret x }`, where
`g() { a = 1; y = f(a); ret y }`, is verified over the full family of `OpenTest`'s theory
(`call_verified`): in every model, `f(1)` in the caller and in its callee is one value.  The whole
program reads `g` by its body, so the proof inverts `main`'s run at the call (`m_reached`,
`m_ends`).
-/

namespace Strata.Dyn.ContractSemTest.OpenCall

open Exec ContractSem Helpers OpenTheory OpenVerdict

@[expose] public section

def gFn : Func E Unit := fn "g" tyInt (some (block "entry" #[] #[
  .const () (val 0 tyInt) (.int 1),
  app (val 1 tyInt) (OpenTest.f.ref (e := E)) ⟨#[], rfl⟩ [0]] 1))

def callMain : Func E Unit := fn "main" tyInt (some (block "entry" #[] (callOf "g" ++ #[
  .const () (val 2 tyInt) (.int 1),
  app (val 3 tyInt) (OpenTest.f.ref (e := E)) ⟨#[], rfl⟩ [2],
  app (val 4 tyBool) (OpenTest.eq.ref (e := E)) ⟨#[], rfl⟩ [3, 1],
  app (val 5 tyUnit) (OpenTest.assert.ref (e := E)) ⟨#[], rfl⟩ [4]]) 3))

def callMod : Module.Raw E Unit :=
  { name := .str .base "call", info := (), funcs := #[callMain, gFn] }

#guard checks callMod

/-- The calls of `main` and `g` with no arguments. -/
def mInv (m : theory.Model) : Invocation m.interp callMod :=
  inv 0 (by decide) M.int ((sig_eq m _).trans (by dyn_kernel_rfl))
def gInv (m : theory.Model) : Invocation m.interp callMod :=
  inv 1 (by decide) M.int ((sig_eq m _).trans (by dyn_kernel_rfl))

/-- The activations of `main` and `g` from the state `s`. -/
def mE (m : theory.Model) (s : m.interp.S) : Entry m.interp callMod := ⟨mInv m, s⟩
def gE (m : theory.Model) (s : m.interp.S) : Entry m.interp callMod := ⟨gInv m, s⟩

/-- `f`'s declaration at its key. -/
theorem decl_f : decl (pos OpenTest.f.name, #[]) = some (.open fDecl) := by dyn_kernel_rfl

/-- The model's value of `f` at `1`. -/
def fOne (m : theory.Model) : OpenTheory.base.I M.int :=
  m.val (pos OpenTest.f.name, #[]) fDecl decl_f (1 : Int)

/-- **`g` returns `f(1)`**, in every model and from every state. -/
theorem g_detN : ∀ (m : theory.Model) (s : m.interp.S),
    (gE m s).detN 10 = some (.ended (.done ⟨M.int, fOne m⟩ s)) := by
  kernel_rfl_forall

/-- Two steps in, `main` is still running. -/
theorem m_at : ∀ (m : theory.Model) (s : m.interp.S),
    (mE m s).detN 2 = some (.running ((mE m s).at 2)) := by
  kernel_rfl_forall
/-- Two steps in, the call that `main` makes next is the call of `g` with no arguments. -/
theorem m_calls : ∀ (m : theory.Model) (s : m.interp.S),
    ((mE m s).at 2).nextCall? (den m.interp callMod) (.fn (mE m s).call s) = some (gInv m) := by
  kernel_rfl_forall
/-- Two steps in, `main` is still in the state `s` that it started in. -/
theorem m_now : ∀ (m : theory.Model) (s : m.interp.S), ((mE m s).at 2).now = s := by
  kernel_rfl_forall

/-- The root of `main`'s run, and its denotation. -/
noncomputable abbrev mR (m : theory.Model) (s : m.interp.S) : Root m.interp callMod :=
  .fn (mE m s).call s
noncomputable abbrev mD (m : theory.Model) : Den m.interp E Unit := den m.interp callMod

/-- Where `main` goes on after `g` replies `f(1)` in the state `s`. -/
noncomputable def mAfter (m : theory.Model) (s : m.interp.S) : Conf m.interp E Unit :=
  (((mE m s).at 2).resumeCall? ⟨M.int, fOne m⟩ s).getD (Conf.idle s)

/-- After `g`'s reply `f(1)` in the state `s`, `main` resumes, at `mAfter m s`. -/
theorem m_resume : ∀ (m : theory.Model) (s : m.interp.S),
    ((mE m s).at 2).resumeCall? ⟨M.int, fOne m⟩ s = some (mAfter m s) := by
  kernel_rfl_forall

/-- Five steps after `g`'s reply, `main` is still running. -/
theorem m_eq_at : ∀ (m : theory.Model) (s : m.interp.S),
    (mAfter m s).detN m.interp (mD m) (mR m s) 5 =
      some (.running ((mAfter m s).after (mD m) (mR m s) 5)) := by
  kernel_rfl_forall

/-- Five steps after the reply, `main` asks whether `f(1)` and the reply are equal. -/
theorem m_eq : ∀ (m : theory.Model) (s : m.interp.S),
    ((mAfter m s).after (mD m) (mR m s) 5).eq? = some ⟨M.int, fOne m, fOne m⟩ := by
  kernel_rfl_forall

/-- Where `main` goes on after the answer `true`. -/
noncomputable def mEqAfter (m : theory.Model) (s : m.interp.S) : Conf m.interp E Unit :=
  (((mAfter m s).after (mD m) (mR m s) 5).resumeEq? true).getD (Conf.idle s)

/-- After the answer `true` to whether `f(1)` and `g`'s reply are equal, `main` resumes, at
`mEqAfter m s`. -/
theorem m_eq_resume : ∀ (m : theory.Model) (s : m.interp.S),
    ((mAfter m s).after (mD m) (mR m s) 5).resumeEq? true = some (mEqAfter m s) := by
  kernel_rfl_forall

/-- After the answer `true`, `main` returns `f(1)` in at most 10 steps, in the state `s`. -/
theorem m_rest : ∀ (m : theory.Model) (s : m.interp.S),
    (mEqAfter m s).detN m.interp (mD m) (mR m s) 10 = some (.ended (.done ⟨M.int, fOne m⟩ s)) := by
  kernel_rfl_forall

/-- **After `g`'s reply `f(1)`, `main` returns `f(1)`.** -/
theorem m_after_detN (m : theory.Model) (s : m.interp.S) :
    (mAfter m s).detN m.interp (mD m) (mR m s) (5 + 1 + 10) =
      some (.ended (.done ⟨M.int, fOne m⟩ s)) :=
  Conf.detN_past_eq (m_eq_at m s) (m_eq m s) ⟨fun _ => rfl, fun _ => rfl⟩ (m_eq_resume m s)
    (m_rest m s)

/-- The whole program's call reading in the model `m`: every function by its body. -/
noncomputable abbrev C (m : theory.Model) : Calls m.interp callMod :=
  callsBy m.interp callMod (m.law law) allFns

/-- In every model, the whole program's call reading reads `g` by its body. -/
theorem g_transparent : ∀ m : theory.Model, Transparent m.interp callMod allFns (gInv m) = true := by
  kernel_rfl_forall

/-- **Read by its body, `g` replies `f(1)`** and leaves the state as it is. -/
theorem g_reply {m : theory.Model} {s : m.interp.S} {o : Reply m.interp callMod (gInv m)}
    (h : C m (gInv m) s o) : o = .ends (.done (fOne m) s) := by
  replace h := (callsBy_transparent (g_transparent m)).mp h
  cases o with
  | unread w => exact h.elim
  | ends o =>
    have he := (Entry.ends_only (e := gE m s) 10 (g_detN m s) (C m)).2 _ h
    cases o with
    | done v s' =>
      simp only [End.map, End.done.injEq] at he
      obtain ⟨hv, rfl⟩ := he
      cases eq_of_heq (Sigma.mk.inj hv).2
      rfl
    | failed => cases he
    | unsupported => cases he
    | blocked => cases he

/-- The run of `main` from its start, and of `g`. -/
theorem m_start {m : theory.Model} {s : m.interp.S} {a₀ : Conf m.interp E Unit}
    (h : Conf.start? (mE m s).call (mE m s).state = some a₀) :
    a₀.detN m.interp (mD m) (mR m s) 2 = some (.running ((mE m s).at 2)) := by
  have h2 := m_at m s
  unfold Entry.detN at h2
  rwa [h] at h2
/-- From its start, `g` returns `f(1)` in at most 10 steps, in the state that it started in. -/
theorem g_start {m : theory.Model} {s : m.interp.S} {a₀ : Conf m.interp E Unit}
    (h : Conf.start? (gE m s).call (gE m s).state = some a₀) :
    a₀.detN m.interp (mD m) (.fn (gE m s).call s) 10 = some (.ended (.done ⟨M.int, fOne m⟩ s)) := by
  have h2 := g_detN m s
  unfold Entry.detN at h2
  rwa [h] at h2

/-- **`main` ends only by returning `f(1)`**: past the call, `g`'s reply is `f(1)`. -/
theorem m_ends {m : theory.Model} {s : m.interp.S} {y : Final m.interp}
    (h : Ends m.interp callMod (C m) (mE m s) y) : y = .done ⟨M.int, fOne m⟩ s := by
  rcases h with ⟨a₀, ha₀, hr⟩ | ⟨ha₀, -⟩
  · obtain ⟨o, hC, ⟨v, s', a', rfl, hres, hr'⟩ | hl⟩ :=
      Run.call_inv (m_calls m s) (Run.ends_after_detN 2 (m_start ha₀) hr)
    · rw [m_now] at hC
      cases g_reply hC
      obtain rfl := Option.some.inj ((m_resume m s).symm.trans hres)
      exact Run.end_of_detN _ (m_after_detN m s) hr'
    · rw [m_now] at hC
      rw [g_reply hC] at hl
      cases hl
  · have h2 := m_at m s
    unfold Entry.detN at h2
    rw [ha₀] at h2
    cases h2

/-- **`main` reaches only itself and `g`, from the state it started in.** -/
theorem m_reached {m : theory.Model} {s : m.interp.S} {e : Entry m.interp callMod} {via : List Site}
    (h : Reached m.interp callMod (C m) allFns (mE m s) e via) : e = mE m s ∨ e = gE m s := by
  induction h with
  | root => exact .inl rfl
  | call _ hs hr hc _ ih =>
    rcases ih with rfl | rfl
    · rcases Run.call_inv_running (m_calls m s) (Run.calling_after_detN 2 (m_start hs) hr hc) with
        rfl | ⟨v, s', a', hC, hres, hr'⟩
      · obtain rfl := Option.some.inj (hc.nextCall?.symm.trans (m_calls m s))
        exact .inr (by rw [m_now]; rfl)
      · rw [m_now] at hC
        cases g_reply hC
        obtain rfl := Option.some.inj ((m_resume m s).symm.trans hres)
        exact (Run.not_calling_of_detN _ (m_after_detN m s) hr' hc).elim
    · exact (Run.not_calling_of_detN 10 (g_start hs) hr hc).elim

/-- `g` reaches only itself. -/
theorem g_reached {m : theory.Model} {s : m.interp.S} {e : Entry m.interp callMod} {via : List Site}
    (h : Reached m.interp callMod (C m) allFns (gE m s) e via) : e = gE m s := by
  induction h with
  | root => rfl
  | call _ hs hr hc _ ih =>
    subst ih
    exact (Run.not_calling_of_detN 10 (g_start hs) hr hc).elim

/-- Every activation of the module is `main`'s or `g`'s, from its state. -/
theorem entry_cases (m : theory.Model) (d : Entry m.interp callMod) :
    d = mE m d.state ∨ d = gE m d.state := by
  obtain ⟨⟨idx, lt, params, ret, sig, args⟩, s⟩ := d
  have hidx : idx = 0 ∨ idx = 1 := by
    have h2 : idx < 2 := lt
    omega
  rcases hidx with rfl | rfl
  · have h2 := sig.symm.trans ((sig_eq m _).trans
      (by dyn_kernel_rfl : OpenTheory.base.sig callMain = some ([], M.int)))
    simp only [Option.some.injEq, Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    cases args
    exact .inl rfl
  · have h2 := sig.symm.trans ((sig_eq m _).trans
      (by dyn_kernel_rfl : OpenTheory.base.sig gFn = some ([], M.int)))
    simp only [Option.some.injEq, Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    cases args
    exact .inr rfl

/-- **`f(1)` in a caller and in its callee is one value**: the module is verified over the full
family. -/
theorem call_verified : theory.ModuleVerified callMod law noHeads theory.full := by
  have hfns : ∀ f ∈ callMod.funcs, f = callMain ∨ f = gFn := by
    intro f hf
    simpa [callMod] using hf
  refine ⟨by dyn_kernel_rfl, fun f hf => ?_, Theory.RequiresDecided.of_noRequires _ fun f hf => ?_,
    ⟨const 0, trivial⟩, fun m _ o _ => ?_⟩
  · rcases hfns f hf with rfl | rfl <;> exact ⟨by simp [callMain, gFn, fn], by simp [callMain, gFn, fn]⟩
  · rcases hfns f hf with rfl | rfl <;> rfl
  rintro d - ho ⟨e, via, hr, hf⟩
  have he : e = mE m d.state ∨ e = gE m d.state := by
    rcases entry_cases m d with hd | hd
    · rw [hd] at hr
      exact m_reached hr
    · rw [hd] at hr
      exact .inr (g_reached hr)
  cases o with
  | check p =>
    rcases he with rfl | rfl
    · rcases hf with ⟨c, hc⟩ | ⟨w, hw⟩
      · cases m_ends hc
      · cases m_ends hw
    · rcases hf with ⟨c, hc⟩ | ⟨w, hw⟩
      · cases (Entry.ends_only 10 (g_detN m _) (C m)).2 _ hc
      · cases (Entry.ends_only 10 (g_detN m _) (C m)).2 _ hw
  | head p => exact ho.elim

end

/-! The verdict rests on Lean's standard axioms only. -/

/-- info: 'Strata.Dyn.ContractSemTest.OpenCall.call_verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms call_verified

end Strata.Dyn.ContractSemTest.OpenCall
