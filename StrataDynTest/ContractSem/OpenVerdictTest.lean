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
# Verdicts over the models of `OpenTest`'s theory

Hand-built modules over `OpenTest`, run in models of its theory (`OpenTheory.theory`).
-/

namespace Strata.Dyn.ContractSemTest.OpenVerdict

open Exec ContractSem Helpers OpenTheory

@[expose] public section

/-! ## An open result at a zero divisor

`main() { a = 5; b = 0; c = div(a, b); z = 0; e = eq(c, z); u = assert(e); ret c }` fails in a
model where `div(5, 0)` is `1`, and completes in its twin, where it is `0`. -/

def divMain : Func E Unit := fn "main" tyInt (some (block "entry" #[] #[
  .const () (val 0 tyInt) (.int 5),
  .const () (val 1 tyInt) (.int 0),
  app (val 2 tyInt) (OpenTest.div.ref (e := E)) ⟨#[], rfl⟩ [0, 1],
  .const () (val 3 tyInt) (.int 0),
  app (val 4 tyBool) (OpenTest.eq.ref (e := E)) ⟨#[], rfl⟩ [2, 3],
  app (val 5 tyUnit) (OpenTest.assert.ref (e := E)) ⟨#[], rfl⟩ [4]] 2))

def divMod : Module.Raw E Unit := oneFn "div" divMain

#guard checks divMod

def divE : (m : theory.Model) → Entry m.interp divMod := mainE (by decide) (by dyn_kernel_rfl)

/-- **`assert(div(5, 0) == 0)` fails where `div(5, 0)` is `1`**, and the run ends nowhere else. -/
theorem div_one_ends (C : Calls (const 1).interp divMod) :
    Ends (const 1).interp divMod C (divE (const 1)) (.failed [] (site "main" 5) assertFails) ∧
      ∀ y, Ends (const 1).interp divMod C (divE (const 1)) y →
        y = .failed [] (site "main" 5) assertFails :=
  Entry.ends_only (6 + 1 + 10) (Entry.detN_past_eq (k := 6) (t := M.int) (x := (1 : Int))
    (y := (0 : Int)) (b := false)
    (a' := (((divE (const 1)).at 6).resumeEq? false).getD (Conf.idle (s₀ _)))
    (by dyn_kernel_rfl) (by dyn_kernel_rfl) ⟨fun h => absurd h (by decide : (1 : Int) ≠ 0), nofun⟩ (by dyn_kernel_rfl) (by dyn_kernel_rfl)) C

/-- **The same run completes where `div(5, 0)` is `0`**, with the result `0`. -/
theorem div_zero_ends (C : Calls (const 0).interp divMod) :
    Ends (const 0).interp divMod C (divE (const 0)) (.done ⟨M.int, (0 : Int)⟩ (s₀ _)) :=
  (Entry.ends_only (6 + 1 + 10) (Entry.detN_past_eq (k := 6) (t := M.int) (x := (0 : Int))
    (y := (0 : Int)) (b := true)
    (a' := (((divE (const 0)).at 6).resumeEq? true).getD (Conf.idle (s₀ _)))
    (by dyn_kernel_rfl) (by dyn_kernel_rfl) ⟨fun _ => rfl, fun _ => rfl⟩ (by dyn_kernel_rfl) (by dyn_kernel_rfl))
    C).1

/-- **`assert(div(5, 0) == 0)` is refuted over the full family**: in the model `const 1`. -/
theorem div_refuted : Refuted theory.full (whole divMod) fun _ => .check (site "main" 5) :=
  ⟨const 1, trivial, divE (const 1),
    main_admitted _ (by dyn_kernel_rfl) (by unfold Pre; dyn_kernel_rfl), trivial,
    divE (const 1), [], .root, .inl ⟨_, (div_one_ends _).1⟩⟩

/-- So the module is not verified over the full family. -/
theorem div_not_verified : ¬ theory.ModuleVerified divMod law noHeads theory.full :=
  Refuted.not_moduleVerified div_refuted

/-! ## One value per open point

`main() { a = 1; x = f(a); y = f(a); e = eq(x, y); u = assert(e); ret x }` is verified over the
full family: in every model, the two applications of `f` at `1` give one value. -/

def sameMain : Func E Unit := fn "main" tyInt (some (block "entry" #[] #[
  .const () (val 0 tyInt) (.int 1),
  app (val 1 tyInt) (OpenTest.f.ref (e := E)) ⟨#[], rfl⟩ [0],
  app (val 2 tyInt) (OpenTest.f.ref (e := E)) ⟨#[], rfl⟩ [0],
  app (val 3 tyBool) (OpenTest.eq.ref (e := E)) ⟨#[], rfl⟩ [1, 2],
  app (val 4 tyUnit) (OpenTest.assert.ref (e := E)) ⟨#[], rfl⟩ [3]] 1))

def sameMod : Module.Raw E Unit := oneFn "same" sameMain

#guard checks sameMod

/-- `main` of `sameMod`, from the state `s`. -/
def sameE (m : theory.Model) (s : m.interp.S) : Entry m.interp sameMod :=
  ⟨inv 0 (by decide) M.int ((sig_eq m _).trans (by dyn_kernel_rfl)), s⟩

/-- `f`'s declaration at its key. -/
theorem decl_f : decl (pos OpenTest.f.name, #[]) = some (.open fDecl) := by dyn_kernel_rfl

/-- The model's value of `f` at `1`. -/
def fAt1 (m : theory.Model) : OpenTheory.base.I M.int :=
  m.val (pos OpenTest.f.name, #[]) fDecl decl_f (1 : Int)

/-- In every model and from every state, `main` runs six steps and is still running. -/
theorem same_at : ∀ (m : theory.Model) (s : m.interp.S),
    (sameE m s).detN 6 = some (.running ((sameE m s).at 6)) := by
  kernel_rfl_forall

/-- Six steps in, `main` asks whether the two values of `f` at `1` are equal. -/
theorem same_eq : ∀ (m : theory.Model) (s : m.interp.S),
    ((sameE m s).at 6).eq? = some ⟨M.int, fAt1 m, fAt1 m⟩ := by
  kernel_rfl_forall

/-- Where `main` goes on after the answer `true`. -/
noncomputable def sameAfter (m : theory.Model) (s : m.interp.S) : Conf m.interp E Unit :=
  (((sameE m s).at 6).resumeEq? true).getD (Conf.idle s)

/-- After the answer `true` to whether the two values of `f` at `1` are equal, `main` resumes, at
`sameAfter m s`. -/
theorem same_resume : ∀ (m : theory.Model) (s : m.interp.S),
    ((sameE m s).at 6).resumeEq? true = some (sameAfter m s) := by
  kernel_rfl_forall

/-- After the answer `true`, `main` returns `f(1)` in at most 10 steps, in the state `s`. -/
theorem same_rest : ∀ (m : theory.Model) (s : m.interp.S),
    (sameAfter m s).detN m.interp (den m.interp sameMod) (.fn (sameE m s).call s) 10 =
      some (.ended (.done ⟨M.int, fAt1 m⟩ s)) := by
  kernel_rfl_forall

/-- **In every model and from every state, `main` returns `f(1)`.** -/
theorem same_detN (m : theory.Model) (s : m.interp.S) :
    (sameE m s).detN (6 + 1 + 10) = some (.ended (.done ⟨M.int, fAt1 m⟩ s)) :=
  Entry.detN_past_eq (same_at m s) (same_eq m s) ⟨fun _ => rfl, fun _ => rfl⟩ (same_resume m s)
    (same_rest m s)

/-- **`assert(f(1) == f(1))` is verified over the full family**, from every sound state. -/
theorem same_verified : theory.ModuleVerified sameMod law noHeads theory.full := by
  refine ⟨by dyn_kernel_rfl, clauseModes_one _ _ rfl rfl, requiresDecided_one _ _ rfl _,
    ⟨const 0, trivial⟩, fun m _ o _ => Sys.SafeAt.of_detN (fun _ h => h) (fun d _ => ?_) o⟩
  obtain ⟨⟨idx, lt, params, ret, sig, args⟩, s⟩ := d
  obtain rfl : idx = 0 := by simpa [sameMod, oneFn] using lt
  have h2 := sig.symm.trans ((sig_eq m _).trans
    (by dyn_kernel_rfl : OpenTheory.base.sig sameMain = some ([], M.int)))
  simp only [Option.some.injEq, Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  cases args
  exact ⟨_, _, _, same_detN m s⟩

/-- **`main` of `sameMod` is admitted** in the model `const 0`, called with no arguments from the
empty state, so `same_verified` doesn't hold vacuously. -/
theorem same_admitted :
    (whole sameMod (const 0)).admitted (mainE (by decide) (by dyn_kernel_rfl) _) :=
  main_admitted _ (by dyn_kernel_rfl) (by unfold Pre; dyn_kernel_rfl)

/-- The integer that the operands are, if they are one integer. -/
def intOf : List (Dyn OpenTheory.base.I) → Int
  | [⟨.app 4 [], v⟩] => v
  | _ => 0

/-- The model where an open operation gives its integer operand. -/
def ident : theory.Model := model fun _ vs => intOf vs

/-- `main() { a = 1; x = f(a); b = 2; y = f(b); e = eq(x, y); u = assert(e); ret x }`. -/
def twoMain : Func E Unit := fn "main" tyInt (some (block "entry" #[] #[
  .const () (val 0 tyInt) (.int 1),
  app (val 1 tyInt) (OpenTest.f.ref (e := E)) ⟨#[], rfl⟩ [0],
  .const () (val 2 tyInt) (.int 2),
  app (val 3 tyInt) (OpenTest.f.ref (e := E)) ⟨#[], rfl⟩ [2],
  app (val 4 tyBool) (OpenTest.eq.ref (e := E)) ⟨#[], rfl⟩ [1, 3],
  app (val 5 tyUnit) (OpenTest.assert.ref (e := E)) ⟨#[], rfl⟩ [4]] 1))

def twoMod : Module.Raw E Unit := oneFn "two" twoMain

#guard checks twoMod

def twoE : (m : theory.Model) → Entry m.interp twoMod := mainE (by decide) (by dyn_kernel_rfl)

/-- **`assert(f(1) == f(2))` fails where `f` is the identity.** -/
theorem two_ends (C : Calls ident.interp twoMod) :
    Ends ident.interp twoMod C (twoE ident) (.failed [] (site "main" 5) assertFails) :=
  (Entry.ends_only (7 + 1 + 10) (Entry.detN_past_eq (k := 7) (t := M.int) (x := (1 : Int))
    (y := (2 : Int)) (b := false)
    (a' := (((twoE ident).at 7).resumeEq? false).getD (Conf.idle (s₀ _)))
    (by dyn_kernel_rfl) (by dyn_kernel_rfl) ⟨fun h => absurd h (by decide : (1 : Int) ≠ 2), nofun⟩
    (by dyn_kernel_rfl) (by dyn_kernel_rfl)) C).1

/-- **So it is refuted over the full family.** -/
theorem two_refuted : Refuted theory.full (whole twoMod) fun _ => .check (site "main" 5) :=
  ⟨ident, trivial, twoE ident,
    main_admitted _ (by dyn_kernel_rfl) (by unfold Pre; dyn_kernel_rfl), trivial,
    twoE ident, [], .root, .inl ⟨_, two_ends _⟩⟩

/-! ## A choice at each execution

`main() { a = pick(); b = pick(); e = eq(a, b); u = assert(e); ret a }` is refuted: `pick` may give
`0`, then `1`. -/

def pickMain : Func E Unit := fn "main" tyInt (some (block "entry" #[] #[
  app (val 0 tyInt) (OpenTest.pick.ref (e := E)) ⟨#[], rfl⟩ [],
  app (val 1 tyInt) (OpenTest.pick.ref (e := E)) ⟨#[], rfl⟩ [],
  app (val 2 tyBool) (OpenTest.eq.ref (e := E)) ⟨#[], rfl⟩ [0, 1],
  app (val 3 tyUnit) (OpenTest.assert.ref (e := E)) ⟨#[], rfl⟩ [2]] 0))

def pickMod : Module.Raw E Unit := oneFn "pick" pickMain

#guard checks pickMod

def pickE : (m : theory.Model) → Entry m.interp pickMod := mainE (by decide) (by dyn_kernel_rfl)

/-- The run of `main` in the model `const 0`. -/
noncomputable abbrev pick0 := pickE (const 0)
noncomputable abbrev pD := den (const 0).interp pickMod
noncomputable abbrev pR : Root (const 0).interp pickMod := .fn pick0.call pick0.state

/-- Where `main` goes on after the first `pick` gives `0`, and the second `1`. -/
noncomputable def pickA1 : Conf (const 0).interp E Unit :=
  ((pick0.at 1).anyAt? M.int (0 : Int)).getD (Conf.idle (s₀ _))
noncomputable def pickA2 : Conf (const 0).interp E Unit :=
  ((pickA1.after pD pR 2).anyAt? M.int (1 : Int)).getD (Conf.idle (s₀ _))

noncomputable def pickA3 : Conf (const 0).interp E Unit :=
  ((pickA2.after pD pR 2).resumeEq? false).getD (Conf.idle (s₀ _))

/-- **`assert(pick() == pick())` fails where the first `pick` gives `0` and the second `1`.** -/
theorem pick_ends (C : Calls (const 0).interp pickMod) :
    Ends (const 0).interp pickMod C pick0 (.failed [] (site "main" 3) assertFails) :=
  Entry.ends_of_run 1 (by dyn_kernel_rfl : pick0.detN 1 = some (.running (pick0.at 1))) <|
    Run.past_any (noHandle_int _ _ 0) (by dyn_kernel_rfl : (pick0.at 1).anyAt? M.int (0 : Int) =
      some pickA1) <|
    Run.detN_then 2 (by dyn_kernel_rfl : pickA1.detN _ pD pR 2 = some (.running (pickA1.after pD pR 2))) <|
    Run.past_any (noHandle_int _ _ 1) (by dyn_kernel_rfl : (pickA1.after pD pR 2).anyAt? M.int
      (1 : Int) = some pickA2) <|
    Run.detN_then 2 (by dyn_kernel_rfl : pickA2.detN _ pD pR 2 = some (.running (pickA2.after pD pR 2))) <|
    Run.past_eq (t := M.int) (u := (0 : Int)) (w := (1 : Int)) (b := false) (by dyn_kernel_rfl)
      ⟨fun h => absurd h (by decide : (0 : Int) ≠ 1), nofun⟩ (by dyn_kernel_rfl : _ = some pickA3) <|
    Run.of_detN 10 (by dyn_kernel_rfl : pickA3.detN _ pD pR 10 =
      some (.ended (.failed [] (site "main" 3) assertFails)))

/-- **So it is refuted over the full family.** -/
theorem pick_refuted : Refuted theory.full (whole pickMod) fun _ => .check (site "main" 3) :=
  ⟨const 0, trivial, pick0,
    main_admitted _ (by dyn_kernel_rfl) (by unfold Pre; dyn_kernel_rfl), trivial,
    pick0, [], .root, .inl ⟨_, pick_ends _⟩⟩

/-! ## Failures and gaps in every model -/

/-- `main() { a = 1; b = 0; c = safeDiv(a, b); ret c }`. -/
def safeMain : Func E Unit := fn "main" tyInt (some (block "entry" #[] #[
  .const () (val 0 tyInt) (.int 1),
  .const () (val 1 tyInt) (.int 0),
  app (val 2 tyInt) (OpenTest.safeDiv.ref (e := E)) ⟨#[], rfl⟩ [0, 1]] 2))

def safeMod : Module.Raw E Unit := oneFn "safe" safeMain

#guard checks safeMod

def safeE : (m : theory.Model) → Entry m.interp safeMod := mainE (by decide) (by dyn_kernel_rfl)

/-- **`safeDiv(1, 0)` fails in every model.** -/
theorem safe_fails : ∀ m : theory.Model, (safeE m).detN 10 =
    some (.ended (.failed [] (site "main" 2) (.fault (.failure "ot.safeDiv: division by zero")))) := by
  kernel_rfl_forall

/-- `main() { a = 0; c = part(a); z = 0; e = eq(c, z); u = assert(e); ret c }`. -/
def partMain : Func E Unit := fn "main" tyInt (some (block "entry" #[] #[
  .const () (val 0 tyInt) (.int 0),
  app (val 1 tyInt) (OpenTest.part.ref (e := E)) ⟨#[], rfl⟩ [0],
  .const () (val 2 tyInt) (.int 0),
  app (val 3 tyBool) (OpenTest.eq.ref (e := E)) ⟨#[], rfl⟩ [1, 2],
  app (val 4 tyUnit) (OpenTest.assert.ref (e := E)) ⟨#[], rfl⟩ [3]] 1))

def partMod : Module.Raw E Unit := oneFn "part" partMain

#guard checks partMod

def partE : (m : theory.Model) → Entry m.interp partMod := mainE (by decide) (by dyn_kernel_rfl)

/-- **`part(0)` stays a gap in every model**: the theory reads `part` by the machine's rule, which
has no result at `0`. -/
theorem part_gap : ∀ m : theory.Model, (partE m).detN 10 =
    some (.ended (.unsupported [] (site "main" 1) .declined)) := by
  kernel_rfl_forall

/-- The universal's body: `body(i): z = 0; e = eq(i, z); ret e`. -/
def isZero : Region E Unit :=
  ⟨#[block "body" #[val 20 tyInt] #[.const () (val 21 tyInt) (.int 0),
    app (val 22 tyBool) (OpenTest.eq.ref (e := E)) ⟨#[], rfl⟩ [20, 21]] 22]⟩

/-- `main() { b = forallGap(isZero); u = assert(b); z = 0; ret z }`. -/
def gapMain : Func E Unit := fn "main" tyInt (some (block "entry" #[] #[
  .apply () (val 0 tyBool) (OpenTest.forallGap.ref (e := E)) ⟨#[], rfl⟩ #[] #[] #[isZero],
  app (val 1 tyUnit) (OpenTest.assert.ref (e := E)) ⟨#[], rfl⟩ [0],
  .const () (val 2 tyInt) (.int 0)] 2))

def gapMod : Module.Raw E Unit := oneFn "gap" gapMain

#guard checks gapMod

def gapE : (m : theory.Model) → Entry m.interp gapMod := mainE (by decide) (by dyn_kernel_rfl)

/-- **A quantifier with no reading ends unsupported in every model**, as every application at a key
that the theory doesn't declare does. -/
theorem gap_unsupported : ∀ m : theory.Model, (gapE m).detN 10 =
    some (.ended (.unsupported [] (site "main" 0) .illTyped)) := by
  kernel_rfl_forall

/-- **So each of these checks is refuted** over the full family. -/
theorem safe_refuted : Refuted theory.full (whole safeMod) fun _ => .check (site "main" 2) :=
  refuted_of_detN (const 0) (by dyn_kernel_rfl) (by unfold Pre; dyn_kernel_rfl) (safe_fails _)
    (.inl ⟨_, rfl⟩)
/-- The check at `part(0)` is refuted over the full family: in the model `const 0`, the run ends
unsupported there, which shows that it isn't verified but is no counterexample. -/
theorem part_refuted : Refuted theory.full (whole partMod) fun _ => .check (site "main" 1) :=
  refuted_of_detN (const 0) (by dyn_kernel_rfl) (by unfold Pre; dyn_kernel_rfl) (part_gap _)
    (.inr ⟨_, rfl⟩)
/-- The check at `forallGap(isZero)` is refuted over the full family: in the model `const 0`, the
run ends unsupported there, which shows that it isn't verified but is no counterexample. -/
theorem gap_refuted : Refuted theory.full (whole gapMod) fun _ => .check (site "main" 0) :=
  refuted_of_detN (const 0) (by dyn_kernel_rfl) (by unfold Pre; dyn_kernel_rfl) (gap_unsupported _)
    (.inr ⟨_, rfl⟩)

/-- **So neither module is verified over the full family**: a rule's gap and an operation with no
reading each fail their own check. -/
theorem part_not_verified : ¬ theory.ModuleVerified partMod law noHeads theory.full :=
  Refuted.not_moduleVerified part_refuted
/-- The module that asserts `forallGap(isZero)` is not verified over the full family. -/
theorem gap_not_verified : ¬ theory.ModuleVerified gapMod law noHeads theory.full :=
  Refuted.not_moduleVerified gap_refuted

/-! ## A logical reading

`main() { b = forallI(isZero); u = assert(b); z = 0; ret z }` is refuted: the theory reads `forallI`
as the strict universal of its body, which is false, since `isZero` is false at `1`. -/

def forallMain : Func E Unit := fn "main" tyInt (some (block "entry" #[] #[
  .apply () (val 0 tyBool) (OpenTest.forallI.ref (e := E)) ⟨#[], rfl⟩ #[] #[] #[isZero],
  app (val 1 tyUnit) (OpenTest.assert.ref (e := E)) ⟨#[], rfl⟩ [0],
  .const () (val 2 tyInt) (.int 0)] 2))

def forallMod : Module.Raw E Unit := oneFn "forall" forallMain

#guard checks forallMod

def forallE : (m : theory.Model) → Entry m.interp forallMod := mainE (by decide) (by dyn_kernel_rfl)

noncomputable abbrev fa := forallE (const 0)
noncomputable abbrev fΓ := (const 0).interp

example : fa.detN 1 = some (.running (fa.at 1)) := by dyn_kernel_rfl
example : (fa.at 1).quant? = some (isZero, true, .int) := by dyn_kernel_rfl

/-- Where the body starts at the index `x`. -/
noncomputable def bodyAt (x : Int) : Conf fΓ E Unit :=
  (Conf.region? isZero (fa.at 1).binderCtx [⟨fΓ.int, fΓ.ofInt x⟩]).getD (Conf.idle (s₀ _))

noncomputable abbrev bD := Region.nestedDen fΓ forallMod isZero
abbrev bR : Root fΓ forallMod := .spec

/-- At every index `x`, the body starts in the context of `main`'s universal, at `bodyAt x`. -/
theorem body_start : ∀ x : Int,
    Conf.region? isZero (fa.at 1).binderCtx [⟨fΓ.int, fΓ.ofInt x⟩] = some (bodyAt x) := by
  kernel_rfl_forall
/-- At every index `x`, the body runs two steps and is still running. -/
theorem body_eq_at : ∀ x : Int,
    (bodyAt x).detN fΓ bD bR 2 = some (.running ((bodyAt x).after bD bR 2)) := by
  kernel_rfl_forall

/-- Two steps in, the body asks whether its index is `0`. -/
theorem body_eq : ∀ x : Int, ((bodyAt x).after bD bR 2).eq? = some ⟨M.int, x, (0 : Int)⟩ := by
  kernel_rfl_forall

/-- Where the body goes on after the answer. -/
noncomputable def bodyAfter (x : Int) : Conf fΓ E Unit :=
  (((bodyAt x).after bD bR 2).resumeEq? (decide (x = 0))).getD (Conf.idle (s₀ _))

/-- After the answer to whether `x = 0`, the body resumes, at `bodyAfter x`. -/
theorem body_resume : ∀ x : Int,
    ((bodyAt x).after bD bR 2).resumeEq? (decide (x = 0)) = some (bodyAfter x) := by
  kernel_rfl_forall

/-- After the answer to whether `x = 0`, the body returns that answer in at most 10 steps. -/
theorem body_rest : ∀ x : Int, (bodyAfter x).detN fΓ bD bR 10 =
    some (.ended (.done ⟨M.bool, decide (x = 0)⟩ (s₀ _))) := by
  kernel_rfl_forall

/-- **The body is `x = 0` at every index `x`.** -/
theorem body_val (x : Int) :
    den fΓ forallMod isZero (fa.at 1).binderCtx [IndexSort.int.val fΓ x] =
      .value ⟨fΓ.bool, fΓ.ofBool (decide (x = 0))⟩ :=
  Region.den_of_detN (body_start x)
    (Conf.detN_past_eq (body_eq_at x) (body_eq x) (decide_eq_true_iff (p := @Eq Int x 0)).symm
      (body_resume x)
      (body_rest x))

/-- **The universal of the body is false.** -/
theorem forall_false :
    quantVal fΓ true (fun x : IndexSort.int.Vals fΓ =>
      den fΓ forallMod isZero (fa.at 1).binderCtx [IndexSort.int.val fΓ x]) = .value false := by
  rw [quantVal_strict_bools (b := fun x : Int => decide (x = 0)) body_val]
  congr 1
  rw [Bool.eq_false_iff]
  intro h
  exact absurd (of_decide_eq_true (inst := Classical.propDecidable _) h 1) (by decide)

/-- Where `main` goes on after the universal. -/
noncomputable def faAfter : Conf fΓ E Unit := ((fa.at 1).resumeQuant? false).getD (Conf.idle (s₀ _))

/-- **`assert(forall x. x = 0)` fails in every model**: here in `const 0`. -/
theorem forall_ends (C : Calls fΓ forallMod) :
    Ends fΓ forallMod C fa (.failed [] (site "main" 1) assertFails) :=
  Entry.ends_of_run 1 (by dyn_kernel_rfl : fa.detN 1 = some (.running (fa.at 1))) <|
    .cons (.det (Conf.det_quant_value (by dyn_kernel_rfl) forall_false
      (by dyn_kernel_rfl : (fa.at 1).resumeQuant? false = some faAfter))) <|
    Run.of_detN 10 (by dyn_kernel_rfl : faAfter.detN _ (den fΓ forallMod) (.fn fa.call fa.state) 10 =
      some (.ended (.failed [] (site "main" 1) assertFails)))

/-- **So it is refuted over the full family.** -/
theorem forall_refuted : Refuted theory.full (whole forallMod) fun _ => .check (site "main" 1) :=
  ⟨const 0, trivial, fa, main_admitted _ (by dyn_kernel_rfl) (by unfold Pre; dyn_kernel_rfl),
    trivial, fa, [], .root, .inl ⟨_, forall_ends _⟩⟩

/-! ## A havoc reaches every value

`main() -> Pred { p = pickPred(); ret p }` may return every predicate on the naturals, although the
machine chooses none. -/

def tyPred : TypeExpr E :=
  lit OpenTest.Pred (.app OpenTest.Pred.name #[]) (by simp [OpenTest.Pred, OpenTest.Internal.Pred.toRaw_ty])

def predMain : Func E Unit := fn "main" tyPred (some (block "entry" #[] #[
  app (val 0 tyPred) (OpenTest.pickPred.ref (e := E)) ⟨#[], rfl⟩ []] 0))

def predMod : Module.Raw E Unit := oneFn "pred" predMain

#guard checks predMod

noncomputable def predE : Entry fΓ predMod :=
  ⟨inv 0 (by decide) predTag ((sig_eq _ _).trans (by dyn_kernel_rfl)), s₀ _⟩

/-- Where `main` goes on after `pickPred` gives `g`. -/
noncomputable def predAfter (g : NatPred) : Conf fΓ E Unit :=
  ((predE.at 1).anyAt? predTag g).getD (Conf.idle (s₀ _))

/-- One step in, `pickPred` may give any predicate `g`, and `main` resumes, at `predAfter g`. -/
theorem pred_any : ∀ g : NatPred, (predE.at 1).anyAt? predTag g = some (predAfter g) := by
  kernel_rfl_forall

/-- After `pickPred` gives `g`, `main` returns `g` in at most 10 steps. -/
theorem pred_rest : ∀ g : NatPred, (predAfter g).detN fΓ (den fΓ predMod)
    (.fn predE.call predE.state) 10 = some (.ended (.done ⟨predTag, g⟩ (s₀ _))) := by
  kernel_rfl_forall

/-- **For every predicate `g`, `main` may return `g`.** -/
theorem pred_reaches (g : NatPred) (C : Calls fΓ predMod) :
    Ends fΓ predMod C predE (.done ⟨predTag, g⟩ (s₀ _)) :=
  Entry.ends_of_run 1 (by dyn_kernel_rfl : predE.detN 1 = some (.running (predE.at 1))) <|
    Run.past_any (NoHandle.of_free (Γ := fΓ) (heads := theory.heads) theory.parts_free _
      ⟨predTag, g⟩ rfl) (pred_any g) <|
    Run.of_detN 10 (pred_rest g)

/-! ## An extern called twice

`main() { f = @q; a = callCode(f); b = callCode(f); e = eq(a, b); u = assert(e); ret a }`, where
`q() -> Int` is an extern with no contract, is refuted under the call law of cells: `q` may reply
`0`, then `1`. -/

def twiceMod : Module.Raw E Unit := { name := .str .base "twice", info := (), funcs := #[
  fn "main" tyInt (some (block "entry" #[] (callOf "q" ++ #[
    app (val 2 tyInt) (Base.callCode.ref (e := E)) ⟨#[.list tlNil, .ty tyInt], rfl⟩ [0],
    app (val 3 tyBool) (OpenTest.eq.ref (e := E)) ⟨#[], rfl⟩ [1, 2],
    app (val 4 tyUnit) (OpenTest.assert.ref (e := E)) ⟨#[], rfl⟩ [3]]) 1)),
  fn "q" tyInt none] }

#guard checks twiceMod

noncomputable def twiceE : Entry fΓ twiceMod := mainE (by decide) (by dyn_kernel_rfl) (const 0)
noncomputable def cQ : Invocation fΓ twiceMod := inv 1 (by decide) M.int ((sig_eq _ _).trans (by dyn_kernel_rfl))

noncomputable abbrev tD := den fΓ twiceMod
noncomputable abbrev tR : Root fΓ twiceMod := .fn twiceE.call twiceE.state

/-- **`q` may reply any integer `n`** from the empty state, under the call law of cells. -/
theorem q_allowed (n : Int) :
    Allowed fΓ twiceMod ((const 0).law (cellLaw _ _)) cQ (s₀ _) n (s₀ _) := by
  have hframe : frameOf fΓ (den fΓ twiceMod) cQ (s₀ _) = .none := by dyn_kernel_rfl
  refine And.intro (fun _ hk => nomatch hk) (And.intro (by unfold FrameOk; rw [hframe]; trivial)
    (And.intro (And.intro (fun _ h => absurd rfl h) (fun _ h => absurd rfl h))
      (And.intro (And.intro (fun _ x h => ⟨x, h, rfl⟩) (fun _ _ h => h))
        (fun _ => And.intro (fun x hx => ?_) (s₀_ok _)))))
  rcases List.mem_cons.mp hx with rfl | hx
  · exact valid_int _ n
  · exact nomatch hx

/-- The calls of the whole program, under the call law of cells. -/
noncomputable abbrev tC : Calls fΓ twiceMod := callsBy fΓ twiceMod ((const 0).law (cellLaw _ _)) allFns

/-- In the whole program's call reading, the call of `q` from the empty state may reply any integer
`n`, in the same state. -/
theorem q_reply (n : Int) : tC cQ (s₀ _) (.ends (.done n (s₀ _))) :=
  ⟨0, by dyn_kernel_rfl, q_allowed n⟩

noncomputable def twiceA1 : Conf fΓ E Unit :=
  ((twiceE.at 2).resumeCall? ⟨M.int, (0 : Int)⟩ (s₀ _)).getD (Conf.idle (s₀ _))
noncomputable def twiceA2 : Conf fΓ E Unit :=
  ((twiceA1.after tD tR 2).resumeCall? ⟨M.int, (1 : Int)⟩ (s₀ _)).getD (Conf.idle (s₀ _))
noncomputable def twiceA3 : Conf fΓ E Unit :=
  ((twiceA2.after tD tR 2).resumeEq? false).getD (Conf.idle (s₀ _))

/-- A call of `q` from the empty state, replied by `n`, then a run. -/
theorem Run.past_q {a a' : Conf fΓ E Unit} {x} (n : Int) (hc : a.nextCall? tD tR = some cQ)
    (hnow : a.now = s₀ _) (hr' : a.resumeCall? ⟨M.int, n⟩ (s₀ _) = some a')
    (hr : Run fΓ twiceMod tD tC tR a' x) : Run fΓ twiceMod tD tC tR a x :=
  .cons (Step.of_call_done hc (hnow ▸ q_reply n) hr') hr

/-- **`assert(q() == q())` fails where `q` replies `0`, then `1`.** -/
theorem twice_ends : Ends fΓ twiceMod tC twiceE (.failed [] (site "main" 4) assertFails) :=
  Entry.ends_of_run 2 (by dyn_kernel_rfl : twiceE.detN 2 = some (.running (twiceE.at 2))) <|
    Run.past_q 0 (by dyn_kernel_rfl) (by dyn_kernel_rfl) (by dyn_kernel_rfl : _ = some twiceA1) <|
    Run.detN_then 2 (by dyn_kernel_rfl : twiceA1.detN _ tD tR 2 = some (.running (twiceA1.after tD tR 2))) <|
    Run.past_q 1 (by dyn_kernel_rfl) (by dyn_kernel_rfl) (by dyn_kernel_rfl : _ = some twiceA2) <|
    Run.detN_then 2 (by dyn_kernel_rfl : twiceA2.detN _ tD tR 2 = some (.running (twiceA2.after tD tR 2))) <|
    Run.past_eq (t := M.int) (u := (0 : Int)) (w := (1 : Int)) (b := false) (by dyn_kernel_rfl)
      ⟨fun h => absurd h (by decide : (0 : Int) ≠ 1), nofun⟩ (by dyn_kernel_rfl : _ = some twiceA3) <|
    Run.of_detN 10 (by dyn_kernel_rfl : twiceA3.detN _ tD tR 10 =
      some (.ended (.failed [] (site "main" 4) assertFails)))

/-- **So it is refuted over the full family**, under the call law of cells. -/
theorem twice_refuted : Refuted theory.full
    (fun m => Whole m.interp twiceMod (m.law (cellLaw _ _)) noHeads allRoots)
    fun _ => .check (site "main" 4) :=
  ⟨const 0, trivial, twiceE,
    ⟨trivial, (by dyn_kernel_rfl), Admitted.mk (.inl (by unfold Pre; dyn_kernel_rfl))
      (And.intro (fun _ hx => nomatch hx) (s₀_ok _))⟩,
    trivial, twiceE, [], .root, .inl ⟨_, twice_ends⟩⟩

end

/-! The verdicts rest on Lean's standard axioms only. -/

/-- info: 'Strata.Dyn.ContractSemTest.OpenVerdict.div_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms div_refuted

/-- info: 'Strata.Dyn.ContractSemTest.OpenVerdict.same_verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms same_verified

/-- info: 'Strata.Dyn.ContractSemTest.OpenVerdict.pick_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pick_refuted

/-- info: 'Strata.Dyn.ContractSemTest.OpenVerdict.forall_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms forall_refuted

end Strata.Dyn.ContractSemTest.OpenVerdict
