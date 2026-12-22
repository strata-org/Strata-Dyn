/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDynTest.ContractSem.OpenModels
public import StrataDyn.Exec.Run
public import StrataDyn.ContractSem.ModelsSim
import StrataDyn.DSL
import all StrataDynTest.ContractSem.SimulationTest
import all StrataDynTest.ContractSem.OpenEnv
import all StrataDynTest.ContractSem.Helpers
import all StrataDyn.Base
import all StrataDyn.Env
-- `#guard` and `#eval` run the checker, the linker and the machine as compiled code.
meta import StrataDynTest.ContractSem.OpenModels
meta import StrataDyn.Exec.Run
meta import StrataDyn.WF

set_option autoImplicit false

/-!
# Which program passes carry a verdict over models

A verdict over a family of models (`Refuted`, `Theory.ModuleVerified`) holds in every model of
the family.  This file shows which passes over modules of `OpenTest` carry one.

* A pass proved on the machine (`Exec.Refines`, `Exec.OracleRefines`) carries no verdict, in any
  module.  In each of three examples, the target refines the source on the machine, but the
  source's assert is refuted over the full family, and the target is verified over it:
  * the target drops the `eq` and the assert after `div(5, 0)`.  The machine stops with a gap at
    the division, where the result is open, in both runs, and a gap is not a wrong result
    (`machine_pass_no_evidence`);
  * the target resolves the havoc `x = pick()` to `x = 0`, in a module with no gap, and its proof
    excuses no wrong result (`choice_pass_no_evidence`);
  * the target drops a failing assert, which `Result.Wrong` excuses, in a module with no open
    operation, havoc, choice or gap (`wrong_pass_no_evidence`).
* A pass that removes a second call `f(1)` is covered in every model (`once_covers`): a model
  gives one value to each open point, so the source and the target return the same value.  The
  cover proves that the source never fails from the source's own run, so the source's verdict
  (`twice_verified`) shows that the premises of `Theory.ModuleVerified.of_covers` can be met, not
  that a target's safety carries back.
* A verdict also carries through a simulation of activations (`once_verified_sim`), here the
  identity pass's, which shows that the premises of `Theory.ModuleVerified.of_whole_covers` can be
  met together.
-/

namespace Strata.Dyn.ContractSemTest.OpenPass

open Exec ContractSem Helpers OpenTheory OpenVerdict

@[expose] public section

/-! ## A simulation of two runs that end alike -/

section
variable {S T F G O R : Type}

/-- Whether a configuration is still running. -/
def isRunning : Trace.Config S F → Bool
  | .running _ => true
  | .ended _ => false

/-- A simulation in lockstep of two runs that end after the same number of steps: the source's
with `e₀` and the target's with `e₁`, whose outcomes show the same (`hres`).  It relates a
source state and a target state whose runs both still run after `n` steps and have ended after
`n + 1`.  Each source step is matched by one target step, and the source's end by the target's.
`hobs` says that all states are observed alike, as when the world holds nothing. -/
def simOfSameEnd [DecidableEq O] (f : S → Trace.Config S F) (g : T → Trace.Config T G)
    (obs₁ : S → O) (obs₂ : T → O) (res₁ : F → R) (res₂ : G → R) (wrong : R → Prop)
    (e₀ : F) (e₁ : G) (hres : res₂ e₁ = res₁ e₀) (hobs : ∀ s t, obs₁ s = obs₂ t) :
    Trace.Sim f g obs₁ obs₂ res₁ res₂ wrong where
  rel s t := ∃ n, isRunning (Trace.trace f s n) = true ∧ Trace.trace f s (n + 1) = .ended e₀ ∧
    isRunning (Trace.trace g t n) = true ∧ Trace.trace g t (n + 1) = .ended e₁
  measure _ := 0
  obs_eq := fun _ => hobs _ _
  next := by
    rintro s t s₁ ⟨n, hr, he, hr', he'⟩ hs
    left
    cases n with
    | zero =>
      rw [Trace.trace_succ_running hs] at he
      cases he
    | succ n =>
      rw [Trace.trace_succ_running hs] at hr he
      cases ht : g t with
      | ended e =>
        rw [Trace.trace_succ_ended ht] at hr'
        cases hr'
      | running t₁ =>
        rw [Trace.trace_succ_running ht] at hr' he'
        exact ⟨0, t, t₁, .refl t, ht, n, hr, he, hr', he'⟩
  final := by
    rintro s t e ⟨n, hr, he, hr', he'⟩ hs
    right
    cases n with
    | zero =>
      rw [Trace.trace_succ_ended hs] at he
      cases he
      cases ht : g t with
      | running t₁ =>
        rw [Trace.trace_succ_running ht] at he'
        cases he'
      | ended e' =>
        rw [Trace.trace_succ_ended ht] at he'
        cases he'
        exact ⟨0, t, _, .refl t, ht, hres⟩
    | succ n =>
      rw [Trace.trace_succ_ended hs] at hr
      cases hr

/-- A simulation in lockstep of a source run that ends with `e₀`, a wrong result (`hw`), after
`n + 1` steps, and a target run that still runs after `n` steps.  Each source step is matched by
one target step, and the source's end is excused, whatever the target does after it. -/
def simOfWrongEnd [DecidableEq O] (f : S → Trace.Config S F) (g : T → Trace.Config T G)
    (obs₁ : S → O) (obs₂ : T → O) (res₁ : F → R) (res₂ : G → R) (wrong : R → Prop)
    (e₀ : F) (hw : wrong (res₁ e₀)) (hobs : ∀ s t, obs₁ s = obs₂ t) :
    Trace.Sim f g obs₁ obs₂ res₁ res₂ wrong where
  rel s t := ∃ n, isRunning (Trace.trace f s n) = true ∧ Trace.trace f s (n + 1) = .ended e₀ ∧
    isRunning (Trace.trace g t n) = true
  measure _ := 0
  obs_eq := fun _ => hobs _ _
  next := by
    rintro s t s₁ ⟨n, hr, he, hr'⟩ hs
    left
    cases n with
    | zero =>
      rw [Trace.trace_succ_running hs] at he
      cases he
    | succ n =>
      rw [Trace.trace_succ_running hs] at hr he
      cases ht : g t with
      | ended e =>
        rw [Trace.trace_succ_ended ht] at hr'
        cases hr'
      | running t₁ =>
        rw [Trace.trace_succ_running ht] at hr'
        exact ⟨0, t, t₁, .refl t, ht, n, hr, he, hr'⟩
  final := by
    rintro s t e ⟨n, hr, he, hr'⟩ hs
    left
    cases n with
    | zero =>
      rw [Trace.trace_succ_ended hs] at he
      cases he
      exact hw
    | succ n =>
      rw [Trace.trace_succ_ended hs] at hr
      cases hr
end

/-! ## Modules of one function -/

/-- The entry of a module of one function `main() -> Int` that calls it with no arguments from
the state `s`. -/
def entryOf {n : String} {f : Func E Unit} (hs : OpenTheory.base.sig f = some ([], M.int))
    (m : theory.Model) (s : m.interp.S) : Entry m.interp (oneFn n f) :=
  ⟨inv 0 Nat.zero_lt_one M.int ((sig_eq m _).trans hs), s⟩

/-- Every entry of a module of one function `main() -> Int` calls it with no arguments, from
the entry's state. -/
theorem oneFn_entry {n : String} {f : Func E Unit} (hs : OpenTheory.base.sig f = some ([], M.int))
    (m : theory.Model) (d : Entry m.interp (oneFn n f)) : d = entryOf hs m d.state := by
  obtain ⟨⟨idx, lt, params, ret, sig, args⟩, s⟩ := d
  obtain rfl : idx = 0 := by simpa [oneFn] using lt
  have h2 := sig.symm.trans ((sig_eq m _).trans hs)
  simp only [Option.some.injEq, Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  cases args
  rfl

/-- The function that a handle names, in a module of one function, depends only on that
function's signature. -/
theorem callee_oneFn {Γ : ContractSem.Interp} {n n' : String} {f f' : Func E Unit}
    (h : Γ.sig f = Γ.sig f') (s : Γ.S) (ts : List Ty) (r : Ty) (idx cap : Nat) :
    callee Γ (oneFn n f) s ts r idx cap = callee Γ (oneFn n' f') s ts r idx cap := by
  rcases idx with _ | _ | k
  · unfold callee
    rw [show (oneFn n f).funcs[0]? = some f from rfl,
      show (oneFn n' f').funcs[0]? = some f' from rfl]
    rcases capsOf Γ s cap with _ | caps
    · rfl
    · simp only [h]
  · rfl
  · rfl

/-- A value's handles are valid in a module of one function exactly when they are valid in a
module of another function with the same signature. -/
theorem handleOK_oneFn {Γ : ContractSem.Interp} {n n' : String} {f f' : Func E Unit}
    (h : Γ.sig f = Γ.sig f') (s : Γ.S) (w : Dyn Γ.I) :
    HandleOK Γ (oneFn n f) s w ↔ HandleOK Γ (oneFn n' f') s w := by
  have hc : callee Γ (oneFn n f) s = callee Γ (oneFn n' f') s := by
    funext ts r idx cap
    exact callee_oneFn h s ts r idx cap
  unfold HandleOK
  rw [hc]

/-- A state that is sound for a module of one function is sound for a module of another
function with the same signature. -/
theorem stateOK_oneFn {Γ : ContractSem.Interp} {n n' : String} {f f' : Func E Unit}
    (h : Γ.sig f = Γ.sig f') {s : Γ.S} (hs : StateOK Γ (oneFn n f) s) :
    StateOK Γ (oneFn n' f') s :=
  ⟨hs.1, fun l x hl w hw => (handleOK_oneFn h s w).mp (hs.2.1 l x hl w hw),
    fun j xs hj x hx w hw => (handleOK_oneFn h s w).mp (hs.2.2 j xs hj x hx w hw)⟩

/-! ## A machine refinement that carries no verdict -/

/-- The name `s`, in no namespace. -/
def nm (s : String) : Name := .str .base s

/-- The source: `main() -> Int { a = 5; b = 0; c = div(a, b); z = 0; e = eq(c, z); assert(e);
ret c }`.  Its values are named, as the linker's well-formed functions need. -/
def gapMain : Func E Unit := { fn "main" tyInt (some (block "entry" #[] #[
  .const () (val 0 tyInt) (.int 5),
  .const () (val 1 tyInt) (.int 0),
  app (val 2 tyInt) (OpenTest.div.ref (e := E)) ⟨#[], rfl⟩ [0, 1],
  .const () (val 3 tyInt) (.int 0),
  app (val 4 tyBool) (OpenTest.eq.ref (e := E)) ⟨#[], rfl⟩ [2, 3],
  app (val 5 tyUnit) (OpenTest.assert.ref (e := E)) ⟨#[], rfl⟩ [4]] 2)) with
  names := #[nm "a", nm "b", nm "c", nm "z", nm "e", nm "u"] }

/-- The target, with the `eq` and the assert after the division dropped:
`main() -> Int { a = 5; b = 0; c = div(a, b); ret c }`. -/
def dropMain : Func E Unit := { fn "main" tyInt (some (block "entry" #[] #[
  .const () (val 0 tyInt) (.int 5),
  .const () (val 1 tyInt) (.int 0),
  app (val 2 tyInt) (OpenTest.div.ref (e := E)) ⟨#[], rfl⟩ [0, 1]] 2)) with
  names := #[nm "a", nm "b", nm "c"] }

/-- The source module. -/
def gapMod : Module.Raw E Unit := oneFn "gap" gapMain

#guard checks gapMod

/-- The target module. -/
def dropMod : Module.Raw E Unit := oneFn "drop" dropMain

#guard checks dropMod

/-- The linked body of a function of one block: the steps of the linker's `linkFunc`, with the
block's scope empty, as the scope of a function's only block is.  The linker computes the scopes
from the dominator tree and the live values, which the kernel does not evaluate; the `#guard`s
below check that `link` gives the same module. -/
def linkOne (f : Func E Unit) : Except Fault (LBody M.at) :=
  let blocks := f.blocks.toList
  let slots := slotsOf blocks
  let labels := labelsOf blocks
  let body : LinkM M (LBody M.at) := do
    let lbs ← withReader ({ · with slots })
      (linkBlocks labels blocks (blocks.map fun _ => []) (by simp))
    let params ← entryParams f.name lbs
    return { name := f.name, ret := ← tyCode f.retType, blocks := ⟨lbs⟩, slots, params }
  (body.run { funcs := ∅, sigs := #[([], M.int)] } |>.run {}).map (·.1)

/-- The linked module of the one function `f`, or no function if it does not link. -/
def lmOf (f : Func E Unit) : LModule M.at :=
  match linkOne f with
  | .ok b => ⟨#[b], #[]⟩
  | .error _ => ⟨#[], #[]⟩

/-- An outline of a linked instruction: its kind, the value it defines, its operands, and the
integer of a constant. -/
def insnOutline : LInsn M.at → String × Nat × List Nat × Option Int
  | .const d v => ("const", d, [], M.read? (.ok v) Int)
  | .pure d _ _ _ args => ("pure", d, args, none)
  | .sem op d _ _ _ re _ _ _ => ("sem " ++ nameStr op, d, re.args, none)
  | .refNew d _ v => ("refNew", d, [v], none)
  | .refGet d _ c => ("refGet", d, [c], none)
  | .refSet d _ c v => ("refSet", d, [c, v], none)
  | .callCode d _ _ f args => ("callCode", d, f :: args, none)

/-- An outline of a linked terminator: its kind, its operands, and its transfers. -/
def termOutline : LTerm M.at → String × List Nat × List (LTarget × List Nat)
  | .case _ _ _ args succs => ("case", args, succs.map fun s => (s.target, s.args))
  | .sem op _ _ re _ _ succs =>
    ("sem " ++ nameStr op, re.args, succs.map fun s => (s.target, s.args))

/-- The type of `outline`'s result. -/
abbrev Outline : Type :=
  List (String × Ty × Nat × List Ty × List (List (Nat × Ty) × List (Nat × Ty) ×
    List (String × Nat × List Nat × Option Int) × (String × List Nat × List (LTarget × List Nat))))
    × Nat

/-- An outline of a linked module: for each function, its name, return tag, number of values,
parameters and blocks; and the number of regions. -/
def outline (lm : LModule M.at) : Outline :=
  (lm.funcs.toList.map fun b => (nameStr b.name, b.ret, b.slots, b.params,
    b.blocks.toList.map fun l => (l.params, l.scope, l.insns.map insnOutline, termOutline l.term)),
    lm.regions.size)

/-- The outline of the module that the checker and the linker give for `Mod`, if both accept
it. -/
def linkedOutline (Mod : Module.Raw E Unit) : Option Outline :=
  match Mod.check with
  | .error _ => none
  | .ok m => match link M m with
    | .error _ => none
    | .ok lm => some (outline lm)

#guard linkedOutline gapMod == some (outline (lmOf gapMain))
#guard linkedOutline dropMod == some (outline (lmOf dropMain))

/--
info: ([("main",
   Strata.Dyn.Exec.Ty.app 4 [],
   6,
   [],
   [([],
     [],
     [("const", 0, [], some 5),
      ("const", 1, [], some 0),
      ("sem ot.div", 2, [0, 1], none),
      ("const", 3, [], some 0),
      ("pure", 4, [2, 3], none),
      ("sem ot.assert", 5, [4], none)],
     "sem base.jump",
     [],
     [(Strata.Dyn.Exec.LTarget.exit, [2])])])],
 0)
-/
#guard_msgs in
#eval outline (lmOf gapMain)

/-- Run `main` of `Mod` on the machine, and print its result as an `Int`, or its fault. -/
def runMain (Mod : Module.Raw E Unit) : IO Unit :=
  match Mod.check with
  | .error _ => IO.println "not well formed"
  | .ok m =>
    let o := runModule M m (nm "main") #[] 1000
    match o.result with
    | .fault f => IO.println (repr f)
    | _ => IO.println (repr (o.read? Int))

/-- info: Strata.Dyn.Exec.Fault.gap "an open result" -/
#guard_msgs in
#eval runMain gapMod

/-- info: Strata.Dyn.Exec.Fault.gap "an open result" -/
#guard_msgs in
#eval runMain dropMod

/-- The linked source is well formed. -/
theorem gap_wf : WF (lmOf gapMain) := by decide +kernel

/-- The linked target is well formed. -/
theorem drop_wf : WF (lmOf dropMain) := by decide +kernel

/-- The linked source's function. -/
def gapFn : LBody M.at := (lmOf gapMain).funcs[0]'(by decide +kernel)

/-- The source function's block. -/
def gapBlock : LBlock M.at := gapFn.blocks[0]'(by decide +kernel)

/-- The linked target's function. -/
def dropFn : LBody M.at := (lmOf dropMain).funcs[0]'(by decide +kernel)

/-- The target function's block. -/
def dropBlock : LBlock M.at := dropFn.blocks[0]'(by decide +kernel)

/-- The source's function is its function 0. -/
theorem gap_fn : (lmOf gapMain).funcs[0]? = some gapFn := by dyn_kernel_rfl
/-- The source function's entry block is its block 0. -/
theorem gap_block : gapFn.blocks[0]? = some gapBlock := by dyn_kernel_rfl
/-- The source function's entry block takes no parameters. -/
theorem gap_params : ([] : List (Dyn M.at.interp)).map (·.1) = gapBlock.paramTys := by
  dyn_kernel_rfl
/-- The target's function is its function 0. -/
theorem drop_fn : (lmOf dropMain).funcs[0]? = some dropFn := by dyn_kernel_rfl
/-- The target function's entry block is its block 0. -/
theorem drop_block : dropFn.blocks[0]? = some dropBlock := by dyn_kernel_rfl
/-- The target function's entry block takes no parameters. -/
theorem drop_params : ([] : List (Dyn M.at.interp)).map (·.1) = dropBlock.paramTys := by
  dyn_kernel_rfl

/-- The source's start: its function called with no arguments, from the initial snapshot. -/
def gapCfg : Cfg (lmOf gapMain) gapFn.ret :=
  ⟨⟨_, .exec, 0, ()⟩, start_ok gap_wf gap_fn gap_block gap_params .initial⟩

/-- The target's start: its function called with no arguments, from the initial snapshot. -/
def dropCfg : Cfg (lmOf dropMain) dropFn.ret :=
  ⟨⟨_, .exec, 0, ()⟩, start_ok drop_wf drop_fn drop_block drop_params .initial⟩

/-- The machine starts the source's function 0 with no arguments at `gapCfg`. -/
theorem gap_start : startCore gap_wf 0 [] .initial = .ok ⟨gapFn.ret, gapCfg.1.core, gapCfg.2⟩ :=
  startCore_eq_ok gap_wf gap_fn gap_block gap_params .initial

/-- The machine starts the target's function 0 with no arguments at `dropCfg`. -/
theorem drop_start :
    startCore drop_wf 0 [] .initial = .ok ⟨dropFn.ret, dropCfg.1.core, dropCfg.2⟩ :=
  startCore_eq_ok drop_wf drop_fn drop_block drop_params .initial

/-- The end of both runs: a gap, with the initial snapshot and no choice drawn. -/
def gapEnd : Exec.Final M.at := ⟨.fault (.gap "an open result"), .initial, 0⟩

/-- Under every oracle, the source's run still runs after 3 steps. -/
theorem gap_running :
    ∀ o : Nat → Nat, isRunning (Trace.trace (stepAt gap_wf o) gapCfg 3) = true := by
  kernel_rfl_forall

/-- Under every oracle, the source's run stops with a gap at `div(5, 0)` after 4 steps. -/
theorem gap_run : ∀ o : Nat → Nat, Trace.trace (stepAt gap_wf o) gapCfg 4 = .ended gapEnd := by
  kernel_rfl_forall

/-- Under every oracle, the target's run still runs after 3 steps. -/
theorem drop_running :
    ∀ o : Nat → Nat, isRunning (Trace.trace (stepAt drop_wf o) dropCfg 3) = true := by
  kernel_rfl_forall

/-- Under every oracle, the target's run stops with the same gap after 4 steps. -/
theorem drop_run : ∀ o : Nat → Nat, Trace.trace (stepAt drop_wf o) dropCfg 4 = .ended gapEnd := by
  kernel_rfl_forall

/-- The target refines the source on the machine under one oracle, with the standard wrong
results `Result.Wrong`, which do not count a gap: under every oracle, the target's run improves
on the source's.  Both runs stop with the same gap at the division after 4 steps, so the
simulation `simOfSameEnd` matches them step by step, and no wrong result is excused. -/
theorem machine_oracleRefines {O : Type} [DecidableEq O] (obs : M.at.W → O) :
    Exec.OracleRefines gap_wf drop_wf obs Result.Wrong gapCfg dropCfg :=
  Exec.oracleRefines_of_sim obs fun o =>
    ⟨simOfSameEnd (stepAt gap_wf o) (stepAt drop_wf o) (obsW obs) (obsW obs) Final.result
      Final.result Result.Wrong gapEnd gapEnd rfl (fun _ _ => rfl), 3, gap_running o, gap_run o,
      drop_running o, drop_run o⟩

/-- The target refines the source on the machine, with the standard wrong results: every run of
the target improves on some run of the source. -/
theorem machine_refines {O : Type} [DecidableEq O] (obs : M.at.W → O) :
    Exec.Refines gap_wf drop_wf obs Result.Wrong gapCfg dropCfg :=
  (machine_oracleRefines obs).refines

/-- The source's entry: `main` with no arguments, from the empty state. -/
def gapE : (m : theory.Model) → Entry m.interp gapMod := mainE (by decide) (by dyn_kernel_rfl)

/-- In the model `const 1`, `div(5, 0)` gives `1`, so the source's assert fails. -/
theorem gap_one_ends (C : Calls (const 1).interp gapMod) :
    Ends (const 1).interp gapMod C (gapE (const 1)) (.failed [] (site "main" 5) assertFails) :=
  (Entry.ends_only (6 + 1 + 10) (Entry.detN_past_eq (k := 6) (t := M.int) (x := (1 : Int))
    (y := (0 : Int)) (b := false)
    (a' := (((gapE (const 1)).at 6).resumeEq? false).getD (Conf.idle (s₀ _)))
    (by dyn_kernel_rfl) (by dyn_kernel_rfl) ⟨fun h => absurd h (by decide : (1 : Int) ≠ 0), nofun⟩
    (by dyn_kernel_rfl) (by dyn_kernel_rfl)) C).1

/-- The source's assert is refuted over the full family of models: it fails in `const 1`. -/
theorem gap_refuted : Refuted theory.full (whole gapMod) fun _ => .check (site "main" 5) :=
  ⟨const 1, trivial, gapE (const 1),
    main_admitted _ (by dyn_kernel_rfl) (by unfold Pre; dyn_kernel_rfl), trivial,
    gapE (const 1), [], .root, .inl ⟨_, gap_one_ends _⟩⟩

/-- The target's function has the signature `() -> Int`. -/
theorem drop_sig : OpenTheory.base.sig dropMain = some ([], M.int) := by dyn_kernel_rfl

/-- `div` is an open operation of the theory. -/
theorem decl_div : decl (pos OpenTest.div.name, #[]) = some (.open divDecl) := by dyn_kernel_rfl

/-- The value that the model `m` gives to `div(5, 0)`. -/
def divAt (m : theory.Model) : OpenTheory.base.I M.int :=
  m.val (pos OpenTest.div.name, #[]) divDecl decl_div ((5 : Int), (0 : Int))

/-- In every model, from every state, the target returns the model's value of `div(5, 0)`. -/
theorem drop_detN : ∀ (m : theory.Model) (s : m.interp.S),
    (entryOf (n := "drop") drop_sig m s).detN 10 = some (.ended (.done ⟨M.int, divAt m⟩ s)) := by
  kernel_rfl_forall

/-- The target is verified over the full family of models: it asserts nothing about `div`'s
value. -/
theorem drop_verified : theory.ModuleVerified dropMod law noHeads theory.full :=
  ⟨by dyn_kernel_rfl, clauseModes_one _ _ rfl rfl, requiresDecided_one _ _ rfl _,
    ⟨const 0, trivial⟩, fun m _ o _ => Sys.SafeAt.of_detN (fun _ h => h) (fun d _ => by
      rw [oneFn_entry drop_sig m d]; exact ⟨_, _, _, drop_detN m d.state⟩) o⟩

/-- **A machine pass proof is no evidence for a module with open operations.**  The target drops
the `eq` and the assert after `div(5, 0)`.  It refines the source on the machine with the standard
wrong results, because on the machine both runs stop with the same gap at the division.  Yet the
source's assert is refuted over the full family of models, and the target is verified over
it. -/
theorem machine_pass_no_evidence :
    (∀ {O : Type} [DecidableEq O] (obs : M.at.W → O),
      Exec.Refines gap_wf drop_wf obs Result.Wrong gapCfg dropCfg) ∧
    Refuted theory.full (whole gapMod) (fun _ => .check (site "main" 5)) ∧
    theory.ModuleVerified dropMod law noHeads theory.full :=
  ⟨machine_refines, gap_refuted, drop_verified⟩

/-! ## A machine refinement that resolves a choice

`pick` is a havoc whose machine rule is `chooseInt`, so no run stops with a gap, and the pass
excuses no wrong result. -/

/-- The source: `main() -> Int { x = pick(); z = 0; e = eq(x, z); u = assert(e); ret z }`. -/
def chMain : Func E Unit := { fn "main" tyInt (some (block "entry" #[] #[
  app (val 0 tyInt) (OpenTest.pick.ref (e := E)) ⟨#[], rfl⟩ [],
  .const () (val 1 tyInt) (.int 0),
  app (val 2 tyBool) (OpenTest.eq.ref (e := E)) ⟨#[], rfl⟩ [0, 1],
  app (val 3 tyUnit) (OpenTest.assert.ref (e := E)) ⟨#[], rfl⟩ [2]] 1)) with
  names := #[nm "x", nm "z", nm "e", nm "u"] }

/-- The target, with the choice resolved to `0`:
`main() -> Int { w = 0; x = 0; z = 0; e = eq(x, z); u = assert(e); ret z }`.  The unused
`w = 0` only makes the target take as many machine steps as the source. -/
def zeroMain : Func E Unit := { fn "main" tyInt (some (block "entry" #[] #[
  .const () (val 4 tyInt) (.int 0),
  .const () (val 0 tyInt) (.int 0),
  .const () (val 1 tyInt) (.int 0),
  app (val 2 tyBool) (OpenTest.eq.ref (e := E)) ⟨#[], rfl⟩ [0, 1],
  app (val 3 tyUnit) (OpenTest.assert.ref (e := E)) ⟨#[], rfl⟩ [2]] 1)) with
  names := #[nm "x", nm "z", nm "e", nm "u", nm "w"] }

/-- The source module. -/
def chMod : Module.Raw E Unit := oneFn "ch" chMain

/-- The target module. -/
def zeroMod : Module.Raw E Unit := oneFn "zero" zeroMain

#guard checks chMod
#guard checks zeroMod
#guard linkedOutline chMod == some (outline (lmOf chMain))
#guard linkedOutline zeroMod == some (outline (lmOf zeroMain))

/-- The linked source is well formed. -/
theorem ch_wf : WF (lmOf chMain) := by decide +kernel

/-- The linked target is well formed. -/
theorem zero_wf : WF (lmOf zeroMain) := by decide +kernel

/-- The linked source's function. -/
def chFn : LBody M.at := (lmOf chMain).funcs[0]'(by decide +kernel)

/-- The source function's block. -/
def chBlock : LBlock M.at := chFn.blocks[0]'(by decide +kernel)

/-- The linked target's function. -/
def zeroFn : LBody M.at := (lmOf zeroMain).funcs[0]'(by decide +kernel)

/-- The target function's block. -/
def zeroBlock : LBlock M.at := zeroFn.blocks[0]'(by decide +kernel)

/-- The source's function is its function 0. -/
theorem ch_fn : (lmOf chMain).funcs[0]? = some chFn := by dyn_kernel_rfl
/-- The source function's entry block is its block 0. -/
theorem ch_block : chFn.blocks[0]? = some chBlock := by dyn_kernel_rfl
/-- The source function's entry block takes no parameters. -/
theorem ch_params : ([] : List (Dyn M.at.interp)).map (·.1) = chBlock.paramTys := by
  dyn_kernel_rfl
/-- The target's function is its function 0. -/
theorem zero_fn : (lmOf zeroMain).funcs[0]? = some zeroFn := by dyn_kernel_rfl
/-- The target function's entry block is its block 0. -/
theorem zero_block : zeroFn.blocks[0]? = some zeroBlock := by dyn_kernel_rfl
/-- The target function's entry block takes no parameters. -/
theorem zero_params : ([] : List (Dyn M.at.interp)).map (·.1) = zeroBlock.paramTys := by
  dyn_kernel_rfl

/-- The source's start: its function called with no arguments, from the initial snapshot. -/
def chCfg : Cfg (lmOf chMain) chFn.ret :=
  ⟨⟨_, .exec, 0, ()⟩, start_ok ch_wf ch_fn ch_block ch_params .initial⟩

/-- The target's start: its function called with no arguments, from the initial snapshot. -/
def zeroCfg : Cfg (lmOf zeroMain) zeroFn.ret :=
  ⟨⟨_, .exec, 0, ()⟩, start_ok zero_wf zero_fn zero_block zero_params .initial⟩

/-- The source's end under the oracle that answers `0`: it returns `0`, one choice drawn. -/
def chEnd : Exec.Final M.at := ⟨.ok ⟨M.int, (0 : Int)⟩, .initial, 1⟩

/-- The target's end under every oracle: it returns `0`, no choice drawn. -/
def zeroEnd : Exec.Final M.at := ⟨.ok ⟨M.int, (0 : Int)⟩, .initial, 0⟩

/-- Under the oracle that answers `0`, the source's run still runs after 7 steps. -/
theorem ch_running : isRunning (Trace.trace (stepAt ch_wf (fun _ => 0)) chCfg 7) = true := by
  dyn_kernel_rfl

/-- Under the oracle that answers `0`, the source's run returns `0` after 8 steps. -/
theorem ch_run : Trace.trace (stepAt ch_wf (fun _ => 0)) chCfg 8 = .ended chEnd := by
  dyn_kernel_rfl

/-- Under every oracle, the target's run still runs after 7 steps. -/
theorem zero_running :
    ∀ o : Nat → Nat, isRunning (Trace.trace (stepAt zero_wf o) zeroCfg 7) = true := by
  kernel_rfl_forall

/-- Under every oracle, the target's run returns `0` after 8 steps. -/
theorem zero_run : ∀ o : Nat → Nat, Trace.trace (stepAt zero_wf o) zeroCfg 8 = .ended zeroEnd := by
  kernel_rfl_forall

/-- **The target refines the source on the machine, excusing no wrong result**: every run of the
target is matched by the source's run under the oracle that answers `0`. -/
theorem ch_refines {O : Type} [DecidableEq O] (obs : M.at.W → O) :
    Exec.Refines ch_wf zero_wf obs (fun _ => False) chCfg zeroCfg := by
  rw [Exec.refines_iff]
  intro o₁
  refine ⟨fun _ => 0, ?_⟩
  have h1 : Trace.Run.beh (obsW obs) Final.result
      (Trace.Oracle.run (fun o c => stepAt zero_wf o c) o₁ zeroCfg) =
      (Trace.Run.ofFun (stepAt zero_wf o₁) zeroCfg).beh (obsW obs) Final.result :=
    Trace.Run.beh_congr _ _ fun _ => rfl
  have h2 : Trace.Run.beh (obsW obs) Final.result
      (Trace.Oracle.run (fun o c => stepAt ch_wf o c) (fun _ => 0) chCfg) =
      (Trace.Run.ofFun (stepAt ch_wf (fun _ => 0)) chCfg).beh (obsW obs) Final.result :=
    Trace.Run.beh_congr _ _ fun _ => rfl
  have hi := (simOfSameEnd (stepAt ch_wf (fun _ => 0)) (stepAt zero_wf o₁) (obsW obs) (obsW obs)
    Final.result Final.result (fun _ => False) chEnd zeroEnd rfl (fun _ _ => rfl)).improves
    ⟨7, ch_running, ch_run, zero_running o₁, zero_run o₁⟩
    (Trace.Run.ofFun (stepAt zero_wf o₁) zeroCfg)
  rw [← h1, ← h2] at hi
  exact hi

/-- The source's entry: `main` with no arguments, from the empty state. -/
def chE : (m : theory.Model) → Entry m.interp chMod := mainE (by decide) (by dyn_kernel_rfl)

/-- The source's entry in the model `const 0`. -/
noncomputable abbrev ch0 := chE (const 0)

/-- The region denotation that the source's run in `const 0` reads. -/
noncomputable abbrev cD := den (const 0).interp chMod

/-- The root of the source's run in `const 0`. -/
noncomputable abbrev cR : Root (const 0).interp chMod := .fn ch0.call ch0.state

/-- Where the source's run goes on after `pick` gives `1`. -/
noncomputable def chA1 : Conf (const 0).interp E Unit :=
  ((ch0.at 1).anyAt? M.int (1 : Int)).getD (Conf.idle (s₀ _))

/-- Where the source's run goes on after `eq(1, 0)` answers false. -/
noncomputable def chA2 : Conf (const 0).interp E Unit :=
  ((chA1.after cD cR 3).resumeEq? false).getD (Conf.idle (s₀ _))

/-- **`assert(pick() == 0)` fails where `pick` gives `1`.** -/
theorem ch_ends (C : Calls (const 0).interp chMod) :
    Ends (const 0).interp chMod C ch0 (.failed [] (site "main" 3) assertFails) :=
  Entry.ends_of_run 1 (by dyn_kernel_rfl : ch0.detN 1 = some (.running (ch0.at 1))) <|
    Run.past_any (noHandle_int _ _ 1) (by dyn_kernel_rfl : (ch0.at 1).anyAt? M.int (1 : Int) =
      some chA1) <|
    Run.detN_then 3
      (by dyn_kernel_rfl : chA1.detN _ cD cR 3 = some (.running (chA1.after cD cR 3))) <|
    Run.past_eq (t := M.int) (u := (1 : Int)) (w := (0 : Int)) (b := false) (by dyn_kernel_rfl)
      ⟨fun h => absurd h (by decide : (1 : Int) ≠ 0), nofun⟩ (by dyn_kernel_rfl : _ = some chA2) <|
    Run.of_detN 10 (by dyn_kernel_rfl : chA2.detN _ cD cR 10 =
      some (.ended (.failed [] (site "main" 3) assertFails)))

/-- The source's assert is refuted over the full family of models: it fails where `pick` gives
`1`. -/
theorem ch_refuted : Refuted theory.full (whole chMod) fun _ => .check (site "main" 3) :=
  ⟨const 0, trivial, ch0, main_admitted _ (by dyn_kernel_rfl) (by unfold Pre; dyn_kernel_rfl),
    trivial, ch0, [], .root, .inl ⟨_, ch_ends _⟩⟩

/-- The target's function has the signature `() -> Int`. -/
theorem zero_sig : OpenTheory.base.sig zeroMain = some ([], M.int) := by dyn_kernel_rfl

/-- The target's entry from the state `s`. -/
def zeroE (m : theory.Model) (s : m.interp.S) : Entry m.interp zeroMod := entryOf zero_sig m s

/-- After 4 steps, the target's run is at `eq(x, z)`. -/
theorem zero_at : ∀ (m : theory.Model) (s : m.interp.S),
    (zeroE m s).detN 4 = some (.running ((zeroE m s).at 4)) := by
  kernel_rfl_forall

/-- The target's `eq(x, z)` compares `0` with `0`. -/
theorem zero_eq : ∀ (m : theory.Model) (s : m.interp.S),
    ((zeroE m s).at 4).eq? = some ⟨M.int, (0 : Int), (0 : Int)⟩ := by
  kernel_rfl_forall

/-- The target's run after its `eq(x, z)` answers true. -/
noncomputable def zeroAfter (m : theory.Model) (s : m.interp.S) : Conf m.interp E Unit :=
  (((zeroE m s).at 4).resumeEq? true).getD (Conf.idle s)

/-- The target's `eq(x, z)` resumes when it answers true. -/
theorem zero_resume : ∀ (m : theory.Model) (s : m.interp.S),
    ((zeroE m s).at 4).resumeEq? true = some (zeroAfter m s) := by
  kernel_rfl_forall

/-- After its `eq(x, z)`, the target passes its assert and returns `0`. -/
theorem zero_rest : ∀ (m : theory.Model) (s : m.interp.S),
    (zeroAfter m s).detN m.interp (den m.interp zeroMod) (.fn (zeroE m s).call s) 10 =
      some (.ended (.done ⟨M.int, (0 : Int)⟩ s)) := by
  kernel_rfl_forall

/-- In every model, from every state, the target returns `0`. -/
theorem zero_detN (m : theory.Model) (s : m.interp.S) :
    (zeroE m s).detN (4 + 1 + 10) = some (.ended (.done ⟨M.int, (0 : Int)⟩ s)) :=
  Entry.detN_past_eq (zero_at m s) (zero_eq m s) ⟨fun _ => rfl, fun _ => rfl⟩ (zero_resume m s)
    (zero_rest m s)

/-- The target is verified over the full family of models. -/
theorem zero_verified : theory.ModuleVerified zeroMod law noHeads theory.full :=
  ⟨by dyn_kernel_rfl, clauseModes_one _ _ rfl rfl, requiresDecided_one _ _ rfl _,
    ⟨const 0, trivial⟩, fun m _ o _ => Sys.SafeAt.of_detN (fun _ h => h) (fun d _ => by
      rw [oneFn_entry zero_sig m d]; exact ⟨_, _, _, zero_detN m d.state⟩) o⟩

/-- **`main` of `zeroMod` is admitted** in the model `const 0`, called with no arguments from the
empty state, so `zero_verified` doesn't hold vacuously. -/
theorem zero_admitted :
    (whole zeroMod (const 0)).admitted (mainE (by decide) (by dyn_kernel_rfl) _) :=
  main_admitted _ (by dyn_kernel_rfl) (by unfold Pre; dyn_kernel_rfl)

/-- **A machine pass proof that excuses nothing, over a module with no gap, is no evidence
either.**  The target resolves the havoc `pick` to `0`, and refines the source on the machine with
no wrong result excused.  Yet the source's assert is refuted over the full family of models, and
the target is verified over it. -/
theorem choice_pass_no_evidence :
    (∀ {O : Type} [DecidableEq O] (obs : M.at.W → O),
      Exec.Refines ch_wf zero_wf obs (fun _ => False) chCfg zeroCfg) ∧
    Refuted theory.full (whole chMod) (fun _ => .check (site "main" 3)) ∧
    theory.ModuleVerified zeroMod law noHeads theory.full :=
  ⟨ch_refines, ch_refuted, zero_verified⟩

/-! ## A machine refinement that drops a failing assert

The module has no open operation, havoc, choice or gap: `Result.Wrong` excuses the source's
failure. -/

/-- The source: `main() -> Int { b = false; u = assert(b); z = 0; ret z }`. -/
def failMain : Func E Unit := { fn "main" tyInt (some (block "entry" #[] #[
  .const () (val 0 tyBool) (.bool false),
  app (val 1 tyUnit) (OpenTest.assert.ref (e := E)) ⟨#[], rfl⟩ [0],
  .const () (val 2 tyInt) (.int 0)] 2)) with
  names := #[nm "b", nm "u", nm "z"] }

/-- The target, with the assert dropped: `main() -> Int { b = false; z = 0; ret z }`. -/
def dropAMain : Func E Unit := { fn "main" tyInt (some (block "entry" #[] #[
  .const () (val 0 tyBool) (.bool false),
  .const () (val 1 tyInt) (.int 0)] 1)) with
  names := #[nm "b", nm "z"] }

/-- The source module. -/
def failMod : Module.Raw E Unit := oneFn "fail" failMain

/-- The target module. -/
def dropAMod : Module.Raw E Unit := oneFn "dropA" dropAMain

#guard checks failMod
#guard checks dropAMod
#guard linkedOutline failMod == some (outline (lmOf failMain))
#guard linkedOutline dropAMod == some (outline (lmOf dropAMain))

/-- The linked source is well formed. -/
theorem fail_wf : WF (lmOf failMain) := by decide +kernel

/-- The linked target is well formed. -/
theorem dropA_wf : WF (lmOf dropAMain) := by decide +kernel

/-- The linked source's function. -/
def failFn : LBody M.at := (lmOf failMain).funcs[0]'(by decide +kernel)

/-- The source function's block. -/
def failBlock : LBlock M.at := failFn.blocks[0]'(by decide +kernel)

/-- The linked target's function. -/
def dropAFn : LBody M.at := (lmOf dropAMain).funcs[0]'(by decide +kernel)

/-- The target function's block. -/
def dropABlock : LBlock M.at := dropAFn.blocks[0]'(by decide +kernel)

/-- The source's function is its function 0. -/
theorem fail_fn : (lmOf failMain).funcs[0]? = some failFn := by dyn_kernel_rfl
/-- The source function's entry block is its block 0. -/
theorem fail_block : failFn.blocks[0]? = some failBlock := by dyn_kernel_rfl
/-- The source function's entry block takes no parameters. -/
theorem fail_params : ([] : List (Dyn M.at.interp)).map (·.1) = failBlock.paramTys := by
  dyn_kernel_rfl
/-- The target's function is its function 0. -/
theorem dropA_fn : (lmOf dropAMain).funcs[0]? = some dropAFn := by dyn_kernel_rfl
/-- The target function's entry block is its block 0. -/
theorem dropA_block : dropAFn.blocks[0]? = some dropABlock := by dyn_kernel_rfl
/-- The target function's entry block takes no parameters. -/
theorem dropA_params : ([] : List (Dyn M.at.interp)).map (·.1) = dropABlock.paramTys := by
  dyn_kernel_rfl

/-- The source's start: its function called with no arguments, from the initial snapshot. -/
def failCfg : Cfg (lmOf failMain) failFn.ret :=
  ⟨⟨_, .exec, 0, ()⟩, start_ok fail_wf fail_fn fail_block fail_params .initial⟩

/-- The target's start: its function called with no arguments, from the initial snapshot. -/
def dropACfg : Cfg (lmOf dropAMain) dropAFn.ret :=
  ⟨⟨_, .exec, 0, ()⟩, start_ok dropA_wf dropA_fn dropA_block dropA_params .initial⟩

/-- The source's end: the assert's failure, which `Result.Wrong` excuses. -/
def failEnd : Exec.Final M.at := ⟨.fault (.failure "ot.assert: false condition"), .initial, 0⟩

/-- Under every oracle, the source's run still runs after 2 steps. -/
theorem fail_running :
    ∀ o : Nat → Nat, isRunning (Trace.trace (stepAt fail_wf o) failCfg 2) = true := by
  kernel_rfl_forall

/-- Under every oracle, the source's run fails at its assert after 3 steps. -/
theorem fail_run : ∀ o : Nat → Nat, Trace.trace (stepAt fail_wf o) failCfg 3 = .ended failEnd := by
  kernel_rfl_forall

/-- Under every oracle, the target's run still runs after 2 steps. -/
theorem dropA_running :
    ∀ o : Nat → Nat, isRunning (Trace.trace (stepAt dropA_wf o) dropACfg 2) = true := by
  kernel_rfl_forall

/-- **Under every oracle, the target refines the source, excusing `Result.Wrong`**: the source's
failure excuses whatever the target does after it. -/
theorem fail_oracleRefines {O : Type} [DecidableEq O] (obs : M.at.W → O) :
    Exec.OracleRefines fail_wf dropA_wf obs Result.Wrong failCfg dropACfg :=
  Exec.oracleRefines_of_sim obs fun o =>
    ⟨simOfWrongEnd (stepAt fail_wf o) (stepAt dropA_wf o) (obsW obs) (obsW obs) Final.result
      Final.result Result.Wrong failEnd trivial (fun _ _ => rfl),
      2, fail_running o, fail_run o, dropA_running o⟩

/-- The source's entry: `main` with no arguments, from the empty state. -/
def failE : (m : theory.Model) → Entry m.interp failMod := mainE (by decide) (by dyn_kernel_rfl)

/-- **The source fails at its assert** in the model `const 0`. -/
theorem fail_ends (C : Calls (const 0).interp failMod) :
    Ends (const 0).interp failMod C (failE (const 0)) (.failed [] (site "main" 1) assertFails) :=
  (Entry.ends_only 10 (by dyn_kernel_rfl : (failE (const 0)).detN 10 =
    some (.ended (.failed [] (site "main" 1) assertFails))) C).1

/-- The source's assert is refuted over the full family of models. -/
theorem fail_refuted : Refuted theory.full (whole failMod) fun _ => .check (site "main" 1) :=
  ⟨const 0, trivial, failE (const 0),
    main_admitted _ (by dyn_kernel_rfl) (by unfold Pre; dyn_kernel_rfl), trivial,
    failE (const 0), [], .root, .inl ⟨_, fail_ends _⟩⟩

/-- The target's function has the signature `() -> Int`. -/
theorem dropA_sig : OpenTheory.base.sig dropAMain = some ([], M.int) := by dyn_kernel_rfl

/-- In every model, from every state, the target returns `0`. -/
theorem dropA_detN : ∀ (m : theory.Model) (s : m.interp.S),
    (entryOf (n := "dropA") dropA_sig m s).detN 10 =
      some (.ended (.done ⟨M.int, (0 : Int)⟩ s)) := by
  kernel_rfl_forall

/-- The target is verified over the full family of models: it asserts nothing. -/
theorem dropA_verified : theory.ModuleVerified dropAMod law noHeads theory.full :=
  ⟨by dyn_kernel_rfl, clauseModes_one _ _ rfl rfl, requiresDecided_one _ _ rfl _,
    ⟨const 0, trivial⟩, fun m _ o _ => Sys.SafeAt.of_detN (fun _ h => h) (fun d _ => by
      rw [oneFn_entry dropA_sig m d]; exact ⟨_, _, _, dropA_detN m d.state⟩) o⟩

/-- **`main` of `dropAMod` is admitted** in the model `const 0`, called with no arguments from the
empty state, so `dropA_verified` doesn't hold vacuously. -/
theorem dropA_admitted :
    (whole dropAMod (const 0)).admitted (mainE (by decide) (by dyn_kernel_rfl) _) :=
  main_admitted _ (by dyn_kernel_rfl) (by unfold Pre; dyn_kernel_rfl)

/-- **A trace refinement under one oracle (`Exec.OracleRefines`) that excuses `Result.Wrong` is no
evidence either**, in a module with no open operation, havoc, choice or gap.  The target drops a
failing assert, and refines the source under every oracle, since `Result.Wrong` excuses the
source's failure.  Yet the source's assert is refuted over the full family of models, and the
target is verified over it. -/
theorem wrong_pass_no_evidence :
    (∀ {O : Type} [DecidableEq O] (obs : M.at.W → O),
      Exec.OracleRefines fail_wf dropA_wf obs Result.Wrong failCfg dropACfg) ∧
    Refuted theory.full (whole failMod) (fun _ => .check (site "main" 1)) ∧
    theory.ModuleVerified dropAMod law noHeads theory.full :=
  ⟨fail_oracleRefines, fail_refuted, dropA_verified⟩

/-! ## A pass covered in every model -/

/-- The source: `main() -> Int { a = 1; x = f(a); y = f(a); e = eq(x, y); assert(e); ret x }`. -/
def twiceMain : Func E Unit := fn "main" tyInt (some (block "entry" #[] #[
  .const () (val 0 tyInt) (.int 1),
  app (val 1 tyInt) (OpenTest.f.ref (e := E)) ⟨#[], rfl⟩ [0],
  app (val 2 tyInt) (OpenTest.f.ref (e := E)) ⟨#[], rfl⟩ [0],
  app (val 3 tyBool) (OpenTest.eq.ref (e := E)) ⟨#[], rfl⟩ [1, 2],
  app (val 4 tyUnit) (OpenTest.assert.ref (e := E)) ⟨#[], rfl⟩ [3]] 1))

/-- The target, with the second `f(a)` removed:
`main() -> Int { a = 1; x = f(a); e = eq(x, x); assert(e); ret x }`. -/
def onceMain : Func E Unit := fn "main" tyInt (some (block "entry" #[] #[
  .const () (val 0 tyInt) (.int 1),
  app (val 1 tyInt) (OpenTest.f.ref (e := E)) ⟨#[], rfl⟩ [0],
  app (val 3 tyBool) (OpenTest.eq.ref (e := E)) ⟨#[], rfl⟩ [1, 1],
  app (val 4 tyUnit) (OpenTest.assert.ref (e := E)) ⟨#[], rfl⟩ [3]] 1))

/-- The source module. -/
def twiceMod : Module.Raw E Unit := oneFn "twice" twiceMain

#guard checks twiceMod

/-- The target module. -/
def onceMod : Module.Raw E Unit := oneFn "once" onceMain

#guard checks onceMod

/-- The source's function has the signature `() -> Int`. -/
theorem twice_sig : OpenTheory.base.sig twiceMain = some ([], M.int) := by dyn_kernel_rfl

/-- The target's function has the signature `() -> Int`. -/
theorem once_sig : OpenTheory.base.sig onceMain = some ([], M.int) := by dyn_kernel_rfl

/-- The source's entry from the state `s`. -/
def twiceE (m : theory.Model) (s : m.interp.S) : Entry m.interp twiceMod := entryOf twice_sig m s

/-- The target's entry from the state `s`. -/
def onceE (m : theory.Model) (s : m.interp.S) : Entry m.interp onceMod := entryOf once_sig m s

/-- `f` is an open operation of the theory. -/
theorem decl_f : decl (pos OpenTest.f.name, #[]) = some (.open fDecl) := by dyn_kernel_rfl

/-- The value that the model `m` gives to `f(1)`. -/
def fAt1 (m : theory.Model) : OpenTheory.base.I M.int :=
  m.val (pos OpenTest.f.name, #[]) fDecl decl_f (1 : Int)

/-- After 6 steps, the source's run is at `eq(x, y)`. -/
theorem twice_at : ∀ (m : theory.Model) (s : m.interp.S),
    (twiceE m s).detN 6 = some (.running ((twiceE m s).at 6)) := by
  kernel_rfl_forall

/-- The source's `eq(x, y)` compares `f(1)` with itself: both calls give the model's one
value. -/
theorem twice_eq : ∀ (m : theory.Model) (s : m.interp.S),
    ((twiceE m s).at 6).eq? = some ⟨M.int, fAt1 m, fAt1 m⟩ := by
  kernel_rfl_forall

/-- The source's run after its `eq(x, y)` answers true. -/
noncomputable def twiceAfter (m : theory.Model) (s : m.interp.S) : Conf m.interp E Unit :=
  (((twiceE m s).at 6).resumeEq? true).getD (Conf.idle s)

/-- The source's `eq(x, y)` resumes when it answers true. -/
theorem twice_resume : ∀ (m : theory.Model) (s : m.interp.S),
    ((twiceE m s).at 6).resumeEq? true = some (twiceAfter m s) := by
  kernel_rfl_forall

/-- After its `eq(x, y)`, the source passes its assert and returns `f(1)`. -/
theorem twice_rest : ∀ (m : theory.Model) (s : m.interp.S),
    (twiceAfter m s).detN m.interp (den m.interp twiceMod) (.fn (twiceE m s).call s) 10 =
      some (.ended (.done ⟨M.int, fAt1 m⟩ s)) := by
  kernel_rfl_forall

/-- In every model, from every state, the source returns `f(1)`. -/
theorem twice_detN (m : theory.Model) (s : m.interp.S) :
    (twiceE m s).detN (6 + 1 + 10) = some (.ended (.done ⟨M.int, fAt1 m⟩ s)) :=
  Entry.detN_past_eq (twice_at m s) (twice_eq m s) ⟨fun _ => rfl, fun _ => rfl⟩
    (twice_resume m s) (twice_rest m s)

/-- After 4 steps, the target's run is at `eq(x, x)`. -/
theorem once_at : ∀ (m : theory.Model) (s : m.interp.S),
    (onceE m s).detN 4 = some (.running ((onceE m s).at 4)) := by
  kernel_rfl_forall

/-- The target's `eq(x, x)` compares `f(1)` with itself. -/
theorem once_eq : ∀ (m : theory.Model) (s : m.interp.S),
    ((onceE m s).at 4).eq? = some ⟨M.int, fAt1 m, fAt1 m⟩ := by
  kernel_rfl_forall

/-- The target's run after its `eq(x, x)` answers true. -/
noncomputable def onceAfter (m : theory.Model) (s : m.interp.S) : Conf m.interp E Unit :=
  (((onceE m s).at 4).resumeEq? true).getD (Conf.idle s)

/-- The target's `eq(x, x)` resumes when it answers true. -/
theorem once_resume : ∀ (m : theory.Model) (s : m.interp.S),
    ((onceE m s).at 4).resumeEq? true = some (onceAfter m s) := by
  kernel_rfl_forall

/-- After its `eq(x, x)`, the target passes its assert and returns `f(1)`. -/
theorem once_rest : ∀ (m : theory.Model) (s : m.interp.S),
    (onceAfter m s).detN m.interp (den m.interp onceMod) (.fn (onceE m s).call s) 10 =
      some (.ended (.done ⟨M.int, fAt1 m⟩ s)) := by
  kernel_rfl_forall

/-- In every model, from every state, the target returns `f(1)`. -/
theorem once_detN (m : theory.Model) (s : m.interp.S) :
    (onceE m s).detN (4 + 1 + 10) = some (.ended (.done ⟨M.int, fAt1 m⟩ s)) :=
  Entry.detN_past_eq (once_at m s) (once_eq m s) ⟨fun _ => rfl, fun _ => rfl⟩ (once_resume m s)
    (once_rest m s)

/-- The target is verified over the full family of models. -/
theorem once_verified : theory.ModuleVerified onceMod law noHeads theory.full :=
  ⟨by dyn_kernel_rfl, clauseModes_one _ _ rfl rfl, requiresDecided_one _ _ rfl _,
    ⟨const 0, trivial⟩, fun m _ o _ => Sys.SafeAt.of_detN (fun _ h => h) (fun d _ => by
      rw [oneFn_entry once_sig m d]; exact ⟨_, _, _, once_detN m d.state⟩) o⟩

/-- The target's call has no requires clause to fail, in every model and from every state. -/
theorem once_pre : ∀ (m : theory.Model) (s : m.interp.S),
    preVerdict m.interp (den m.interp onceMod) (onceE m s).call s = .ok := by
  kernel_rfl_forall

/-- The target's call is of a defined function. -/
theorem once_defined : ∀ (m : theory.Model) (s : m.interp.S), (onceE m s).call.defined = true := by
  kernel_rfl_forall

/-- The target's entry from the state of an admitted source entry is admitted. -/
theorem once_admitted (m : theory.Model) {d : Entry m.interp twiceMod}
    (hd : (whole twiceMod m).admitted d) : (whole onceMod m).admitted (onceE m d.state) :=
  have hs : StateOK m.interp onceMod d.state :=
    stateOK_oneFn ((sig_eq m _).trans (twice_sig.trans (once_sig.symm.trans (sig_eq m _).symm)))
      hd.2.2.sound.2
  ⟨trivial, once_defined m d.state,
    { pre := .inl (once_pre m d.state), sound := And.intro (fun _ hx => nomatch hx) hs }⟩

/-- In every model, the target covers the source: each source entry pairs with the target's
entry from the same state, the source never fails (by its own run), and both return `f(1)`. -/
theorem once_covers (m : theory.Model) :
    Covers (whole twiceMod m) (whole onceMod m) (fun d e => e.state = d.state) Eq
      (fun _ o' => Obl.Owed noHeads o') where
  entry d hd := ⟨onceE m d.state, rfl, once_admitted m hd⟩
  owed _ _ _ h := h
  fails d o hd ho hf := absurd hf (Sys.SafeAt.of_detN (fun _ h => h) (fun d _ => by
      rw [oneFn_entry twice_sig m d]; exact ⟨_, _, _, twice_detN m d.state⟩) o d hd ho)
  done d x hd hx := by
    refine ⟨onceE m d.state, rfl, once_admitted m hd, .inl ⟨x, ?_, rfl⟩⟩
    rw [oneFn_entry twice_sig m d] at hx
    have hx' := (Entry.ends_only _ (twice_detN m d.state) _).2 _ hx
    obtain ⟨x₁, x₂⟩ := x
    cases hx'
    exact (Entry.ends_only _ (once_detN m d.state) _).1

/-- **The source is verified over the full family of models**, from the target's verdict and a
cover in every model.  The pass is sound in every model because a model gives one value to each
open point, so the two calls `f(1)` agree.  The cover proves the source safe by its own run, so
this shows only that the premises of `Theory.ModuleVerified.of_covers` can be met together. -/
theorem twice_verified : theory.ModuleVerified twiceMod law noHeads theory.full :=
  Theory.ModuleVerified.of_covers once_verified (by dyn_kernel_rfl) (clauseModes_one _ _ rfl rfl)
    (requiresDecided_one _ _ rfl _) ⟨const 0, trivial⟩
    fun m _ => ⟨m, trivial, _, _, _, once_covers m⟩

/-! ## A verdict carried through a simulation -/

/-- **`onceMod`'s verdict carries through the identity pass's simulation**, with each model's whole
program simulated by itself.  It proves nothing of a real pass: it shows that the premises of
`Theory.ModuleVerified.of_whole_covers` can be met together. -/
theorem once_verified_sim : theory.ModuleVerified onceMod law noHeads theory.full :=
  Theory.ModuleVerified.of_whole_covers once_verified (by dyn_kernel_rfl)
    (clauseModes_one _ _ rfl rfl) (requiresDecided_one _ _ rfl _) ⟨const 0, trivial⟩ fun m _ =>
      ⟨m, trivial, (· = ·), (· = ·), (· = ·), fun _ => False,
        ContractSemTest.Simulation.identity_liftPremises,
        ContractSemTest.Simulation.identity_simulates, fun d hd => ⟨d, rfl, hd⟩,
        fun _ _ ho h => h ▸ ho⟩


/-! ## Axioms: the five results rest on Lean's standard axioms only -/

/--
info: 'Strata.Dyn.ContractSemTest.OpenPass.machine_pass_no_evidence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms machine_pass_no_evidence

/--
info: 'Strata.Dyn.ContractSemTest.OpenPass.choice_pass_no_evidence' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms choice_pass_no_evidence

/--
info: 'Strata.Dyn.ContractSemTest.OpenPass.wrong_pass_no_evidence' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms wrong_pass_no_evidence

/--
info: 'Strata.Dyn.ContractSemTest.OpenPass.twice_verified' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms twice_verified

/--
info: 'Strata.Dyn.ContractSemTest.OpenPass.once_verified_sim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms once_verified_sim

end
end Strata.Dyn.ContractSemTest.OpenPass
