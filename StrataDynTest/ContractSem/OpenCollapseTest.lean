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
public import StrataDyn.Core.Vocab

-- `#guard` runs the checker as compiled code.
meta import StrataDynTest.ContractSem.OpenModels

set_option autoImplicit false

/-!
# Machine operands that a theory reads as one

A model gives one value to each payload of an open operation.  If a theory related two distinct
machine operands to one payload, every model would give them one result, although the language
may give them distinct ones.

* `collapsed_not_open`: under a relation that reads every machine string as `""`, no open
  declaration at one string operand agrees, whatever its fixed results: `"a"` and `"b"` are related
  to the one payload `""`, and `OpenKeyAgree` refuses that.  So no theory with this relation
  declares `g` open (`g_not_open`), and none can verify
  `main() { x = g("a"); y = g("b"); assert(x == y) }`.
* `two_refuted`: `OpenTest`'s theory, whose relation is the identity, refutes that module, in the
  model where `g("a")` is `1` and `g("b")` is `2`.
* Lean's equality of a theory's values is Core's `same` only where those values stand one to one
  for Core's.  `coll_strs_eq`: `collBase` reads `"a"` and `"b"` as one string.
  `update_orders_ne` and `update_orders_select`: in a map whose key equality is Lean's, the two
  orders of two updates select alike at every key, so Core's `same` equates them, but they are
  distinct `MapVal`s, since a `MapVal` keeps the order of its updates.
-/

namespace Strata.Dyn.ContractSemTest.OpenCollapse

open Exec ContractSem Helpers OpenVerdict

@[expose] public section

/-- The machine's carriers. -/
abbrev MI : Ty → Type := OpenTheory.M.at.interp

/-- `OpenTest`'s theory's interpretation, with every string literal read as `""`. -/
def collBase : ContractSem.Interp := { OpenTheory.base with ofStr := fun _ => some ("" : String) }

/-- The values of `collBase`'s types: the machine's. -/
abbrev collI : Ty → Type := collBase.I

/-- The value of `collBase` that a machine value stands for: `""` for every string, and the value
itself otherwise. -/
def collUp : (t : Ty) → MI t → collI t
  | .app 6 [], _ => ("" : String)
  | _, x => x

/-- The relation that reads every machine string as `""`, and every other machine value as itself.
It meets `Rel`'s laws, which constrain strings only from a string literal to its value. -/
def collRel : Rel OpenTheory.M collBase where
  val t x y := collUp t x = y
  world := Eq
  st _ := Eq
  val_fun _ _ _ _ h h' := h.symm.trans h'
  unit := OpenTheory.rel.unit
  bool := OpenTheory.rel.bool
  bool_inv := OpenTheory.rel.bool_inv
  int := OpenTheory.rel.int
  int_inv := OpenTheory.rel.int_inv
  float := OpenTheory.rel.float
  str _ _ h := ⟨rfl, Option.some.inj h⟩
  ref := OpenTheory.rel.ref
  fn := OpenTheory.rel.fn

/-- **No open declaration at one string operand agrees under `collRel`**, at any key and type
arguments, whatever its fixed results: the machine strings `"a"` and `"b"` are distinct, but both
are related to the one payload `""`. -/
theorem collapsed_not_open (i : Nat) (ts : Array Ty) (d : OpenDecl collBase.I)
    (hd : d.args = [OpenTheory.M.str]) : ¬ OpenKeyAgree collRel i ts d := by
  obtain ⟨args, ret, fixed⟩ := d
  dsimp only at hd
  subst hd
  rintro ⟨-, -, -, -, -, hinj⟩
  have h := hinj [⟨OpenTheory.M.str, (("a" : String) : MI OpenTheory.M.str)⟩]
    [⟨OpenTheory.M.str, (("b" : String) : MI OpenTheory.M.str)⟩] ("" : String) ⟨⟨rfl, rfl⟩, trivial⟩
    ⟨⟨rfl, rfl⟩, trivial⟩
  have hab : ("a" : String) = "b" := eq_of_heq (Sigma.mk.inj (List.cons.inj h).1).2
  exact absurd hab (by decide)

/-- **So `g` can't be declared open under `collRel`.** -/
theorem g_not_open (d : OpenDecl collBase.I) (hd : d.args = [OpenTheory.M.str]) :
    ¬ OpenKeyAgree collRel (OpenTheory.pos OpenTest.g.name) #[] d :=
  collapsed_not_open _ _ d hd

/-! ## The module that the collapse would verify -/

attribute [local simp] Base.String Base.Internal.String.toRaw_ty

/-- The string type. -/
def tyStr : TypeExpr E := lit Base.String (.app Base.String.name #[]) (by simp)

/-- `main() -> Int { a = "a"; x = g(a); b = "b"; y = g(b); e = eq(x, y); assert(e); ret x }`. -/
def twoMain : Func E Unit := fn "main" tyInt (some (block "entry" #[] #[
  .const () (val 0 tyStr) (.str "a"),
  app (val 1 tyInt) (OpenTest.g.ref (e := E)) ⟨#[], rfl⟩ [0],
  .const () (val 2 tyStr) (.str "b"),
  app (val 3 tyInt) (OpenTest.g.ref (e := E)) ⟨#[], rfl⟩ [2],
  app (val 4 tyBool) (OpenTest.eq.ref (e := E)) ⟨#[], rfl⟩ [1, 3],
  app (val 5 tyUnit) (OpenTest.assert.ref (e := E)) ⟨#[], rfl⟩ [4]] 1))

/-- The module of `twoMain`. -/
def twoMod : Module.Raw E Unit := oneFn "two" twoMain

#guard checks twoMod

/-- `main`'s entry from the empty state. -/
def twoE : (m : OpenTheory.theory.Model) → Entry m.interp twoMod :=
  mainE (by decide) (by dyn_kernel_rfl)

/-- The string that a list of one string operand holds, and `""` otherwise. -/
def strOf : List (Dyn OpenTheory.base.I) → String
  | [⟨.app 6 [], v⟩] => v
  | _ => ""

/-- The model that gives `1` at the operand `"a"` and `2` at every other operand. -/
def abModel : OpenTheory.theory.Model := model fun _ vs => if strOf vs = "a" then 1 else 2

/-- In `abModel`, `main` compares `1` with `2`, and its assert fails. -/
theorem two_ends (C : Calls abModel.interp twoMod) :
    Ends abModel.interp twoMod C (twoE abModel) (.failed [] (site "main" 5) assertFails) :=
  (Entry.ends_only (7 + 1 + 10) (Entry.detN_past_eq (k := 7) (t := OpenTheory.M.int)
    (x := (1 : Int)) (y := (2 : Int)) (b := false)
    (a' := (((twoE abModel).at 7).resumeEq? false).getD (Conf.idle (s₀ _)))
    (by dyn_kernel_rfl) (by dyn_kernel_rfl) ⟨fun h => absurd h (by decide : (1 : Int) ≠ 2), nofun⟩
    (by dyn_kernel_rfl) (by dyn_kernel_rfl)) C).1

/-- **Under the identity relation, `twoMod`'s assert is refuted over the full family**, in
`abModel`. -/
theorem two_refuted : Refuted OpenTheory.theory.full (whole twoMod) fun _ => .check (site "main" 5) :=
  ⟨abModel, trivial, twoE abModel, main_admitted _ (by dyn_kernel_rfl) (by unfold Pre; dyn_kernel_rfl),
    trivial, twoE abModel, [], .root, .inl ⟨_, two_ends _⟩⟩

/-- **So `twoMod` is not verified** over `OpenTest`'s theory. -/
theorem two_not_verified :
    ¬ OpenTheory.theory.ModuleVerified twoMod law noHeads OpenTheory.theory.full :=
  Refuted.not_moduleVerified two_refuted

/-! ## Readings of equality that aren't Core's -/

/-- **`collBase` reads the literals `"a"` and `"b"` as one string**, so a reading of `same` as
Lean's equality of its values makes `same("a", "b")` true. -/
theorem coll_strs_eq : collBase.ofStr "a" = collBase.ofStr "b" := rfl

open Strata.Dyn.Core.VocabRules in
/-- **The two orders of two updates give distinct `MapVal`s**, at every map: their last entries
differ. -/
theorem update_orders_ne (m : Strata.Dyn.Core.MapVal Int Int) :
    mapUpdate (mapUpdate m 1 2) 3 4 ≠ mapUpdate (mapUpdate m 3 4) 1 2 := by
  intro h
  have hback := congrArg (fun v : Strata.Dyn.Core.MapVal Int Int => v.entries.back?) h
  simp [mapUpdate] at hback

open Strata.Dyn.Core.VocabRules in
/-- **The two orders of updating a map at the keys `1` and `3` select the same value at every
key**, in every map whose key equality is Lean's. -/
theorem update_orders_select (m : Strata.Dyn.Core.MapVal Int Int) (hm : m.eq = (· == ·))
    (k : Int) :
    mapSelect (mapUpdate (mapUpdate m 1 2) 3 4) k =
      mapSelect (mapUpdate (mapUpdate m 3 4) 1 2) k := by
  obtain ⟨eq, d, es⟩ := m
  subst hm
  have hp : (fun a : Int × Int => !decide (a.1 = 3) && !decide (a.1 = 1) && decide (a.1 = k)) =
      (fun a => !decide (a.1 = 1) && !decide (a.1 = 3) && decide (a.1 = k)) := by
    funext a; cases decide (a.1 = 3) <;> cases decide (a.1 = 1) <;> rfl
  simp only [mapSelect, mapUpdate]
  rcases (show k = 1 ∨ k = 3 ∨ (k ≠ 1 ∧ k ≠ 3) by omega) with rfl | rfl | ⟨h1, h3⟩
  · simp [Array.find?_push, Array.find?_filter, hp]
  · simp [Array.find?_push, Array.find?_filter, hp]
  · simp [Array.find?_push, Array.find?_filter, hp, Ne.symm h1, Ne.symm h3]

/-! ## Axioms -/

/--
info: 'Strata.Dyn.ContractSemTest.OpenCollapse.collapsed_not_open' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms collapsed_not_open

/--
info: 'Strata.Dyn.ContractSemTest.OpenCollapse.two_not_verified' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms two_not_verified

end

end Strata.Dyn.ContractSemTest.OpenCollapse
