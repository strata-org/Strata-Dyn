/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDynTest.ContractSem.OpenTheory
public import StrataDynTest.ContractSem.Helpers
import StrataDyn.DSL
import all StrataDynTest.ContractSem.OpenEnv
import all StrataDynTest.ContractSem.Helpers
import all StrataDyn.Base
import all StrataDyn.Env

set_option autoImplicit false

/-!
# Models of `OpenTest`'s theory, and runs in them

* models: `model g`, which gives `g i vs` at each open point, and the constant models `const n`;
* `main` of a hand-built module, called with no arguments from the empty state (`mainE`), and its
  admission as a root of the whole program (`main_admitted`, `refuted_of_detN`);
* runs past an equality, an `any` request and a deterministic stretch (`Conf.detN_past_eq`,
  `Run.past_eq`, `Run.past_any`, `Run.detN_then`), and the integers, none of which holds a handle
  (`allNoHandle_int`).
-/

namespace Strata.Dyn.ContractSemTest.OpenVerdict

open Exec ContractSem Helpers OpenTheory

@[expose] public section

/-! ## Models -/

/-- Every open declaration's result is an integer. -/
theorem open_ret {key : Nat × Array Ty} {d : OpenDecl OpenTheory.base.I} (h : decl key = some (.open d)) :
    d.ret = M.int := by
  obtain ⟨i, ts⟩ := key
  rcases (decl_open h).2 with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl

/-- **The model that gives `g i vs`** where the operation at position `i` is open at the operands
`vs`, and the fixed result elsewhere. -/
def model (g : Nat → List (Dyn OpenTheory.base.I) → Int) : theory.Model where
  val key d h p := match d.fixed p with
    | some y => y
    | none => (open_ret h).symm ▸ (show OpenTheory.base.I M.int from g key.1 (dynsOf d.args p))
  agrees _ _ _ _ _ hy := by simp only [hy]

/-- The model that gives `n` at every open point. -/
def const (n : Int) : theory.Model := model fun _ _ => n

/-! ## Runs -/

abbrev E : Env Unit := OpenTest.env

/-- A model's interpretation reads its functions' signatures as the theory's. -/
theorem sig_eq (m : theory.Model) (f : Func E Unit) : m.interp.sig f = OpenTheory.base.sig f := rfl

/-- The empty state. -/
def s₀ (m : theory.Model) : m.interp.S := { world := () }

/-- `main` of `Mod`, its first function, called with no arguments from the empty state. -/
def mainE {Mod : Module.Raw E Unit} (h : 0 < Mod.funcs.size)
    (hs : OpenTheory.base.sig (Mod.funcs[0]'h) = some ([], M.int)) (m : theory.Model) : Entry m.interp Mod :=
  ⟨inv 0 h M.int ((sig_eq m _).trans hs), s₀ m⟩

/-- **A deterministic run past an equality**: `k` steps to a rule that asks whether `x = y`, the
answer `b`, then `n` steps. -/
theorem Conf.detN_past_eq {Γ : ContractSem.Interp} {Mod : Module.Raw E Unit} {D : Den Γ E Unit}
    {root : Root Γ Mod} {a b a' : Conf Γ E Unit} {k n : Nat} {t : Ty} {x y : Γ.I t} {bb : Bool}
    {r : Trace.Config (Conf Γ E Unit) (Final Γ)}
    (hk : a.detN Γ D root k = some (.running b)) (he : b.eq? = some ⟨t, x, y⟩)
    (hb : x = y ↔ bb = true) (hr : b.resumeEq? bb = some a') (hn : a'.detN Γ D root n = some r) :
    a.detN Γ D root (k + 1 + n) = some r :=
  Conf.detN_trans (k + 1) (Conf.detN_succ_of k hk (Conf.det_eq he hb hr)) hn

/-- The same, from the start of an activation. -/
theorem Entry.detN_past_eq {Γ : ContractSem.Interp} {Mod : Module.Raw E Unit} {e : Entry Γ Mod} {k n : Nat}
    {t : Ty} {x y : Γ.I t} {b : Bool} {a' : Conf Γ E Unit}
    {r : Trace.Config (Conf Γ E Unit) (Final Γ)}
    (hk : e.detN k = some (.running (e.at k))) (he : (e.at k).eq? = some ⟨t, x, y⟩)
    (hb : x = y ↔ b = true) (hr : (e.at k).resumeEq? b = some a')
    (hn : a'.detN Γ (den Γ Mod) (.fn e.call e.state) n = some r) :
    e.detN (k + 1 + n) = some r := by
  unfold Entry.detN at hk ⊢
  cases ha : Conf.start? e.call e.state with
  | none => rw [ha] at hk; cases hk
  | some a => rw [ha] at hk; exact Conf.detN_past_eq hk he hb hr hn

/-- A run that ends from a configuration `k` deterministic steps into an activation is an end of
it. -/
theorem Entry.ends_of_run {Γ : ContractSem.Interp} {Mod : Module.Raw E Unit} {C : Calls Γ Mod}
    {e : Entry Γ Mod} {x : Final Γ} (k : Nat) {b : Conf Γ E Unit}
    (hk : e.detN k = some (.running b))
    (hr : Run Γ Mod (den Γ Mod) C (.fn e.call e.state) b (.ended x)) : Ends Γ Mod C e x := by
  unfold Entry.detN at hk
  cases ha : Conf.start? e.call e.state with
  | none => rw [ha] at hk; cases hk
  | some a => rw [ha] at hk; exact .inl ⟨a, ha, Run.trans (Run.of_detN k hk) hr⟩

section
variable {Γ : ContractSem.Interp} {Mod : Module.Raw E Unit} {C : Calls Γ Mod} {root : Root Γ Mod}
  {a a' : Conf Γ E Unit} {x : Trace.Config (Conf Γ E Unit) (Final Γ)}

/-- `k` deterministic steps, then a run. -/
theorem Run.detN_then (k : Nat) {b : Conf Γ E Unit}
    (h : a.detN Γ (den Γ Mod) root k = some (.running b))
    (hr : Run Γ Mod (den Γ Mod) C root b x) : Run Γ Mod (den Γ Mod) C root a x :=
  Run.trans (Run.of_detN k h) hr

/-- An `any` request at a tag where no value holds a handle, answered by `v`, then a run. -/
theorem Run.past_any {t : Ty} {v : Γ.I t} (hv : AllNoHandle Γ t)
    (ha : a.anyAt? t v = some a') (hr : Run Γ Mod (den Γ Mod) C root a' x) :
    Run Γ Mod (den Γ Mod) C root a x :=
  .cons (Step.of_anyAt? hv ha) hr

/-- An equality answered by its truth value `b`, then a run. -/
theorem Run.past_eq {t : Ty} {u w : Γ.I t} {b : Bool} (he : a.eq? = some ⟨t, u, w⟩)
    (hb : u = w ↔ b = true) (hr' : a.resumeEq? b = some a')
    (hr : Run Γ Mod (den Γ Mod) C root a' x) : Run Γ Mod (den Γ Mod) C root a x :=
  .cons (.det (Conf.det_eq he hb hr')) hr

end

/-- No integer of a model holds a handle, in any state. -/
theorem allNoHandle_int (m : theory.Model) : AllNoHandle m.interp M.int :=
  AllNoHandle.of_free (Γ := m.interp) (heads := theory.heads) theory.parts_free rfl

/-- A module of one function. -/
def oneFn (n : String) (f : Func E Unit) : Module.Raw E Unit :=
  { name := .str .base n, info := (), funcs := #[f] }

/-- The call law that constrains nothing. -/
def law {Mod : Module.Raw E Unit} : Law OpenTheory.base Mod := fun _ _ _ _ => True

/-- The whole program of `Mod` in the model `m`, every defined function a root. -/
abbrev whole (Mod : Module.Raw E Unit) (m : theory.Model) : Sys :=
  Whole m.interp Mod (m.law law) noHeads allRoots

/-- The empty state is sound. -/
theorem s₀_ok {Mod : Module.Raw E Unit} (m : theory.Model) : StateOK m.interp Mod (s₀ m) :=
  ⟨⟨0, fun _ _ => ⟨rfl, rfl⟩⟩, fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩

/-- **`main`, called with no arguments from the empty state, is an admitted root** of the whole
program where it is defined and its `requires` holds. -/
theorem main_admitted {Mod : Module.Raw E Unit} {h : 0 < Mod.funcs.size}
    {hs : OpenTheory.base.sig (Mod.funcs[0]'h) = some ([], M.int)} (m : theory.Model)
    (hd : (mainE h hs m).call.defined = true)
    (hp : Pre m.interp Mod (mainE h hs m).call (s₀ m)) : (whole Mod m).admitted (mainE h hs m) :=
  ⟨trivial, hd, { pre := .inl hp, sound := And.intro (fun _ hx => nomatch hx) (s₀_ok m) }⟩

/-- **A check that a deterministic run of `main` fails or ends unsupported is refuted** over the
full family. -/
theorem refuted_of_detN {Mod : Module.Raw E Unit} {h : 0 < Mod.funcs.size}
    {hs : OpenTheory.base.sig (Mod.funcs[0]'h) = some ([], M.int)} (m : theory.Model) {n : Nat}
    {p : Site} {x : Final m.interp} (hd : (mainE h hs m).call.defined = true)
    (hp : Pre m.interp Mod (mainE h hs m).call (s₀ m)) (hn : (mainE h hs m).detN n = some (.ended x))
    (hx : (∃ c, x = .failed [] p c) ∨ ∃ w, x = .unsupported [] p w) :
    Refuted theory.full (whole Mod) fun _ => .check p := by
  refine ⟨m, trivial, mainE h hs m, main_admitted m hd hp, trivial, mainE h hs m, [], .root, ?_⟩
  rcases hx with ⟨c, rfl⟩ | ⟨w, rfl⟩
  · exact .inl ⟨c, (Entry.ends_only n hn _).1⟩
  · exact .inr ⟨w, (Entry.ends_only n hn _).1⟩

/-- A module of one function with no contract has its clauses in their modes. -/
theorem clauseModes_one (n : String) (f : Func E Unit) (hr : f.contract.requires = #[])
    (he : f.contract.ensures = #[]) : ClauseModes (oneFn n f) := by
  intro g hg
  obtain rfl : g = f := by simpa [oneFn] using hg
  exact ⟨by simp [hr], by simp [he]⟩

/-- A module of one function with no `requires` has its preconditions decided. -/
theorem requiresDecided_one (n : String) (f : Func E Unit) (hr : f.contract.requires = #[])
    (fam : theory.Family) : theory.RequiresDecided (oneFn n f) fam :=
  Theory.RequiresDecided.of_noRequires fam fun g hg => by
    obtain rfl : g = f := by simpa [oneFn] using hg
    exact hr

/-- The failure of `assert` on `false`. -/
def assertFails : Cause := .fault (.failure "ot.assert: false condition")

/-- An integer is valid in every state: nothing reachable from it is a handle. -/
theorem valid_int {Mod : Module.Raw E Unit} (m : theory.Model) {s : m.interp.S} (n : Int) :
    Valid m.interp Mod s ⟨M.int, n⟩ := by
  intro w hw
  obtain rfl : w = ⟨M.int, n⟩ := by
    induction hw with
    | root h => exact List.mem_singleton.mp h
    | part _ hp ih => subst ih; cases hp
    | cell _ _ ih => cases congrArg Sigma.fst ih
    | caps _ _ _ ih => cases congrArg Sigma.fst ih
  trivial

end

end Strata.Dyn.ContractSemTest.OpenVerdict
