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
# What `OpenTest`'s theory refuses, and what no theory can declare

* A module that applies a havoc or an open operation at a tag that may hold a handle is refused,
  wherever the application is: in a body, a `requires`, an extern's `ensures`, a binder's body, an
  `old` region, or at a type argument.  So is a module that applies a claim, such as
  `declareValue`, anywhere, a ghost's initializer included.  Such a module is not verified over
  any family.
* The theory declares no `base.old`, so an `ensures` that applies it ends unsupported in every
  model, and its module is not verified over the full family (`oldEq_unsupported`).
* A theory can't fix an open result that the machine leaves open, can't give a rule a value
  where the machine's rule stops with a gap, and can't read a logical operation as a block where
  the machine gaps.
* A theory's declarations fit the operations' marks: no theory declares an unmarked operation
  open, an open one a rule, a logical reading or a havoc, or a havoc one open.
-/

namespace Strata.Dyn.ContractSemTest.OpenReject

open Exec ContractSem Helpers OpenTheory OpenVerdict

@[expose] public section

/-! ## Refused applications -/

attribute [local simp] Base.Ref Base.Internal.Ref.toRaw_ty Base.Sequence
  Base.Internal.Sequence.toRaw_ty Base.Int Base.Internal.Int.toRaw_ty Base.Bool
  Base.Internal.Bool.toRaw_ty

/-- `Ref Int` and `Sequence (Ref Int)`. -/
def tyRefInt : TypeExpr E :=
  lit (Base.Ref Base.Int) (.app Base.Ref.name #[.app Base.Int.name #[]]) (by simp)
def tyRefs : TypeExpr E :=
  lit (Base.Sequence (Base.Ref Base.Int))
    (.app Base.Sequence.name #[.app Base.Ref.name #[.app Base.Int.name #[]]]) (by simp)
/-- `Except Int Int`, what an `old` region of `Int` returns. -/
def tyExInt : TypeExpr E :=
  lit (Base.Except Base.Int Base.Int)
    (.app Base.Except.name #[.app Base.Int.name #[], .app Base.Int.name #[]])
    (by simp [Base.Internal.Except.toRaw_ty])

/-- A list of refs to integers may hold a handle. -/
theorem refsTag_not_free : theory.free refsTag = false := by dyn_kernel_rfl

/-- **A list of refs holds a handle**: its element, in every state. -/
theorem refs_handle (s : OpenTheory.base.S) (r : OpenTheory.base.I (Ty.ref M.int)) :
    ¬ NoHandle OpenTheory.base s ⟨refsTag, (show OpenTheory.base.I refsTag from #[r])⟩ :=
  fun h => h ⟨Ty.ref M.int, r⟩ (.part (.root (List.mem_singleton_self _)) (Parts.elem (List.mem_singleton_self _)))
    (.inl ⟨M.int, rfl⟩)

/-- A function `main() -> Int` with the body `is; z = 0; ret z`, where `z` is `99`. -/
def withBody (is : Array (Instruction E Unit)) (c : Contract E Unit := {}) : Func E Unit :=
  fn "main" tyInt (some (block "entry" #[] (is.push (.const () (val 99 tyInt) (.int 0))) 99)) c

/-- A region `r() { is; t = true; ret t }`, where `t` is `98`. -/
def regionOf (is : Array (Instruction E Unit)) : Region E Unit :=
  ⟨#[block "r" #[] (is.push (.const () (val 98 tyBool) (.bool true))) 98]⟩

/-- `xs = pickRefs()`, at the id `n`. -/
def pickRefsAt (n : Nat) : Instruction E Unit :=
  app (val n tyRefs) (OpenTest.pickRefs.ref (e := E)) ⟨#[], rfl⟩ []

/-- `main() { xs = pickRefs(); z = 0; ret z }`. -/
def bodyMod : Module.Raw E Unit := oneFn "body" (withBody #[pickRefsAt 0])

#guard checks bodyMod

/-- `main()` that `requires r() { xs = pickRefs(); n = openRefs(xs); t = true; ret t }`. -/
def reqMod : Module.Raw E Unit := oneFn "req" (withBody #[]
  { requires := #[{ region := regionOf #[pickRefsAt 10,
      app (val 11 tyInt) (OpenTest.openRefs.ref (e := E)) ⟨#[], rfl⟩ [10]] }] })

#guard checks reqMod

/-- An `ensures` region `r(res) { is; t = true; ret t }`, where `res` is `97` and `t` is `98`. -/
def ensuresOf (is : Array (Instruction E Unit)) (more : Array (Block E Unit) := #[]) :
    Region E Unit :=
  ⟨#[block "r" #[val 97 tyInt] (is.push (.const () (val 98 tyBool) (.bool true))) 98] ++ more⟩

/-- An extern `q(xs : Sequence (Ref Int)) -> Int` that `ensures r(res) { n = openRefs(xs); t = true;
ret t }`, and a `main` that doesn't call it. -/
def ensMod : Module.Raw E Unit := { name := .str .base "ens", info := (), funcs := #[
  withBody #[],
  { fn "q" tyInt none { ensures := #[{ region := ensuresOf #[
      app (val 10 tyInt) (OpenTest.openRefs.ref (e := E)) ⟨#[], rfl⟩ [0]], free := true }] } with
    params := #[val 0 tyRefs] }] }

#guard checks ensMod

/-- The universal's body `b(i) { xs = pickRefs(); t = true; ret t }`. -/
def refsBody : Region E Unit :=
  ⟨#[block "b" #[val 20 tyInt] #[pickRefsAt 21, .const () (val 22 tyBool) (.bool true)] 22]⟩

/-- `main()` that `requires r() { b = forallI(refsBody); ret b }`: the havoc is in a binder's body
inside a clause. -/
def binderMod : Module.Raw E Unit := oneFn "binder" (withBody #[]
  { requires := #[{ region := ⟨#[block "r" #[] #[
      .apply () (val 10 tyBool) (OpenTest.forallI.ref (e := E)) ⟨#[], rfl⟩ #[] #[] #[refsBody]] 10]⟩ }] })

#guard checks binderMod

/-- `old`'s body `o() { xs = pickRefs(); z = 0; w = ok(z); ret w }`. -/
def oldBody : Region E Unit :=
  ⟨#[block "o" #[] #[pickRefsAt 31, .const () (val 32 tyInt) (.int 0),
    app (val 33 tyExInt) (Base.Except.ok.ref (e := E)) ⟨#[.ty tyInt, .ty tyInt], rfl⟩ [32]] 33]⟩

/-- The clause `r(res) { n = old(oldBody) ^err; t = true; ret t }`, whose failure block
`err(e) { u = true; ret u }` gives `true`, as a free clause's does. -/
def oldEnsures : Region E Unit :=
  ensuresOf #[.apply () (val 30 tyInt) (Base.old.ref (e := E)) ⟨#[.ty tyInt, .ty tyInt], rfl⟩ #[]
      #[⟨lbl "err", #[]⟩] #[oldBody]]
    #[block "err" #[val 34 tyInt] #[.const () (val 35 tyBool) (.bool true)] 35]

/-- An extern `q() -> Int` that `ensures oldEnsures`, and a `main` that doesn't call it: the havoc
is in an `old` region. -/
def oldMod : Module.Raw E Unit := { name := .str .base "old", info := (), funcs := #[
  withBody #[], fn "q" tyInt none { ensures := #[{ region := oldEnsures, free := true }] }] }

#guard checks oldMod

/-- `main() { x = initial[t](); z = 0; ret z }`. -/
def initialMod (t : TypeExpr E) : Module.Raw E Unit := oneFn "initial" (withBody #[
  app (val 0 t) (OpenTest.initial.ref (e := E)) ⟨#[.ty t], rfl⟩ []])

#guard checks (initialMod tyRefInt)
#guard checks (initialMod tyInt)

/-- The tags of `initial[t]`'s type argument, as the semantics reads them. -/
def initialTags (t : TypeExpr E) : Option (List Ty) :=
  match (app (val 0 t) (OpenTest.initial.ref (e := E)) ⟨#[.ty t], rfl⟩ [] : Instruction E Unit) with
  | .apply _ _ _ ta _ _ _ => tagsOf OpenTheory.base ta
  | .const .. => none

/-- `initial`'s type argument has a tag, so `initial[Ref Int]` is refused for its result, a ref,
and not for a missing tag. -/
theorem initialTags_ref : initialTags tyRefInt = some [Ty.ref M.int] := by dyn_kernel_rfl

/-- **Each of these modules is refused**: its havoc or open operation is at a list of refs, in the
body, a `requires`, an extern's `ensures`, a binder's body in a `requires`, an `old` region, or at
the type argument `Ref Int`. -/
theorem body_refused : theory.refuses bodyMod = true := by dyn_kernel_rfl
/-- `pickRefs` in a `requires` clause is refused. -/
theorem req_refused : theory.refuses reqMod = true := by dyn_kernel_rfl
/-- `openRefs` in an extern's `ensures` clause is refused. -/
theorem ens_refused : theory.refuses ensMod = true := by dyn_kernel_rfl
/-- `pickRefs` in a universal's body inside a `requires` clause is refused. -/
theorem binder_refused : theory.refuses binderMod = true := by dyn_kernel_rfl
/-- `pickRefs` in an `old` region of an extern's `ensures` clause is refused. -/
theorem old_refused : theory.refuses oldMod = true := by dyn_kernel_rfl
/-- `initial[Ref Int]` is refused: its result is a ref. -/
theorem initialRef_refused : theory.refuses (initialMod tyRefInt) = true := by dyn_kernel_rfl

/-- `main() { x = pick(); y = f(x); z = 0; ret z }`. -/
def freeMod : Module.Raw E Unit := oneFn "free" (withBody #[
  app (val 0 tyInt) (OpenTest.pick.ref (e := E)) ⟨#[], rfl⟩ [],
  app (val 1 tyInt) (OpenTest.f.ref (e := E)) ⟨#[], rfl⟩ [0]])

#guard checks freeMod

/-- **The same applications at tags that hold no handle are not refused**: `initial` at `Int`,
the havoc `pick`, and the open `f`. -/
theorem initialInt_ok : theory.refuses (initialMod tyInt) = false := by dyn_kernel_rfl
/-- `pick` and `f` at integers are not refused. -/
theorem free_ok : theory.refuses freeMod = false := by dyn_kernel_rfl

/-- A refused module is verified over no family. -/
theorem not_verified_of_refuses {Mod : Module.Raw E Unit} (h : theory.refuses Mod = true)
    (law : Law OpenTheory.base Mod) (H : Heads) (fam : theory.Family) :
    ¬ theory.ModuleVerified Mod law H fam :=
  fun hv => absurd (h.symm.trans hv.1) (by decide)

example (law : Law OpenTheory.base bodyMod) (H : Heads) (fam : theory.Family) :
    ¬ theory.ModuleVerified bodyMod law H fam :=
  not_verified_of_refuses body_refused law H fam
example (law : Law OpenTheory.base reqMod) (H : Heads) (fam : theory.Family) :
    ¬ theory.ModuleVerified reqMod law H fam :=
  not_verified_of_refuses req_refused law H fam
example (law : Law OpenTheory.base oldMod) (H : Heads) (fam : theory.Family) :
    ¬ theory.ModuleVerified oldMod law H fam :=
  not_verified_of_refuses old_refused law H fam

/-! ## Claims

A claim, an application of a verification instruction such as `declareValue`, is refused, as the
lowering refuses it: its rule does nothing, so no verdict checks it. -/

attribute [local simp] Base.String Base.Internal.String.toRaw_ty in
/-- The string type. -/
def tyStr : TypeExpr E := lit Base.String (.app Base.String.name #[]) (by simp)

/-- `main() { n = -1; c = "nonnegative"; u = declareValue(n, c); z = 0; ret z }`, whose claim is
false. -/
def claimMod : Module.Raw E Unit := oneFn "claim" (withBody #[
  .const () (val 40 tyInt) (.int (-1)),
  .const () (val 41 tyStr) (.str "nonnegative"),
  app (val 42 tyUnit) (Base.declareValue.ref (e := E)) ⟨#[.ty tyInt], rfl⟩ [40, 41]])

#guard checks claimMod

/-- **A claim is refused**, so `claimMod` is verified over no family. -/
theorem claim_refused : theory.refuses claimMod = true := by dyn_kernel_rfl

example (law : Law OpenTheory.base claimMod) (H : Heads) (fam : theory.Family) :
    ¬ theory.ModuleVerified claimMod law H fam :=
  not_verified_of_refuses claim_refused law H fam

/-- A ghost `g0 : Int` whose initializer `i() { n = -1; c = "nonnegative"; u = declareValue(n, c);
ret n }` holds the same false claim. -/
def claimGhost : Ghost E Unit :=
  { name := .str .base "g0", type := tyInt,
    init := some ⟨#[block "i" #[] #[
      .const () (val 0 tyInt) (.int (-1)),
      .const () (val 1 tyStr) (.str "nonnegative"),
      app (val 2 tyUnit) (Base.declareValue.ref (e := E)) ⟨#[.ty tyInt], rfl⟩ [0, 1]] 0]⟩,
    names := (List.range 3).toArray.map (.num (.str .base "v")), info := () }

/-- `main() { z = 0; ret z }`, with the ghost `claimGhost`. -/
def ghostClaimMod : Module.Raw E Unit :=
  { name := .str .base "ghostClaim", info := (), ghosts := #[claimGhost], funcs := #[withBody #[]] }

#guard checks ghostClaimMod

/-- **A claim in a ghost's initializer is refused too**, though the contract semantics runs no
ghost's region. -/
theorem ghostClaim_refused : theory.refuses ghostClaimMod = true := by dyn_kernel_rfl

/-- Without the ghost, the same `main` is not refused. -/
theorem noGhost_ok : theory.refuses (oneFn "noGhost" (withBody #[])) = false := by dyn_kernel_rfl

/-- The block `i() { n = -1; c = "nonnegative"; declareValue(n, c) }`, which ends in the claim, as
its terminator.  Only an ill-formed module holds it: a claim has a result, and a terminator has
none. -/
def termClaimBlock : Block E Unit :=
  { label := lbl "i", params := #[],
    instrs := #[.const () (val 0 tyInt) (.int (-1)), .const () (val 1 tyStr) (.str "nonnegative")],
    term := .apply () (Base.declareValue.ref (e := E)) ⟨#[.ty tyInt], rfl⟩ #[⟨0⟩, ⟨1⟩] #[] #[],
    info := () }

/-- A ghost `g0 : Int` whose initializer is `termClaimBlock`. -/
def termClaimGhost : Ghost E Unit :=
  { name := .str .base "g0", type := tyInt, init := some ⟨#[termClaimBlock]⟩,
    names := (List.range 2).toArray.map (.num (.str .base "v")), info := () }

/-- `main() { z = 0; ret z }`, with the ghost `termClaimGhost`. -/
def termClaimMod : Module.Raw E Unit :=
  { name := .str .base "termClaim", info := (), ghosts := #[termClaimGhost],
    funcs := #[withBody #[]] }

#guard !checks termClaimMod

/-- **A claim as a ghost block's terminator is refused too**: `ModuleVerified` doesn't ask that the
module be well formed. -/
theorem termClaim_refused : theory.refuses termClaimMod = true := by dyn_kernel_rfl

/-- **No model has a rule at a key whose tags may hold a handle**: an application of `openRefs` or
`pickRefs` ends unsupported in every model. -/
theorem openRefs_no_rule : ∀ m : theory.Model, m.op (pos OpenTest.openRefs.name, #[]) = none := by
  kernel_rfl_forall
/-- No model has a rule for `pickRefs`: a list of refs may hold a handle. -/
theorem pickRefs_no_rule : ∀ m : theory.Model, m.op (pos OpenTest.pickRefs.name, #[]) = none := by
  kernel_rfl_forall

/-- **Every model of the theory agrees with the machine.** -/
example : theory.Agrees theory.full := Theory.agrees theory

/-! ## An `ensures` that applies `base.old`

The theory doesn't declare `base.old`, whose machine rule is a gap, so no model has a rule for it,
and an `ensures` that applies it ends unsupported in every model. -/

/-- `old`'s body `o() { z = 0; w = ok(z); ret w }`, which gives `0`. -/
def zeroOld : Region E Unit :=
  ⟨#[block "o" #[] #[.const () (val 51 tyInt) (.int 0),
    app (val 52 tyExInt) (Base.Except.ok.ref (e := E)) ⟨#[.ty tyInt, .ty tyInt], rfl⟩ [51]] 52]⟩

/-- The clause `res == old(0)`: `r(res) { o = old(zeroOld) ^err; e = eq(res, o); ret e }`, whose
failure block `err(x) { f = false; ret f }` gives `false`. -/
def oldEq : Region E Unit :=
  ⟨#[block "r" #[val 97 tyInt] #[
      .apply () (val 50 tyInt) (Base.old.ref (e := E)) ⟨#[.ty tyInt, .ty tyInt], rfl⟩ #[]
        #[⟨lbl "err", #[]⟩] #[zeroOld],
      app (val 53 tyBool) (OpenTest.eq.ref (e := E)) ⟨#[], rfl⟩ [97, 50]] 53,
    block "err" #[val 54 tyInt] #[.const () (val 55 tyBool) (.bool false)] 55]⟩

/-- `main() -> Int ensures res == old(0) { z = 0; ret z }`. -/
def oldEqMod : Module.Raw E Unit :=
  oneFn "oldEq" (withBody #[] { ensures := #[{ region := oldEq }] })

#guard checks oldEqMod

/-- `main` of `oldEqMod`, called with no arguments from the empty state. -/
def oldEqE : (m : theory.Model) → Entry m.interp oldEqMod := mainE (by decide) (by dyn_kernel_rfl)

/-- At `main`'s exit with the result `0`, the clause's run ends unsupported at `old`, in every
model. -/
private theorem oldEq_run : ∀ m : theory.Model,
    Region.detN m.interp oldEqMod oldEq ⟨(oldEqE m).call.vals, s₀ m, s₀ m, 0⟩
      [⟨M.int, (0 : Int)⟩] 10 =
      some (.ended (.unsupported [] ⟨.base, [], ⟨lbl "r", 0⟩⟩ .illTyped)) := by
  kernel_rfl_forall

/-- In every model, `main` runs to its exit with the result `0`, where the exit's end is read. -/
private theorem oldEq_exit : ∀ m : theory.Model,
    (oldEqE m).detN 10 = some (.ended (exitEnd m.interp (den m.interp oldEqMod) (oldEqE m).call
      (s₀ m) (s₀ m) (site "main" 1) ⟨M.int, (0 : Int)⟩)) := by
  kernel_rfl_forall

/-- `main`'s exit reads its one `ensures` clause, in every model. -/
private theorem oldEq_post : ∀ m : theory.Model,
    postVerdict m.interp (den m.interp oldEqMod) (oldEqE m).call (s₀ m) (s₀ m)
        ⟨M.int, (0 : Int)⟩ =
      Verdict.ofChecked m.interp [(0, den m.interp oldEqMod oldEq
        ⟨(oldEqE m).call.vals, s₀ m, s₀ m, 0⟩ [⟨M.int, (0 : Int)⟩])] := by
  kernel_rfl_forall

/-- **An `ensures` that applies `base.old` ends unsupported in every model**: the clause is
unsupported, since no model has a rule for `old`, and so `main`'s exit ends unsupported, as
ill-typed. -/
theorem oldEq_unsupported : ∀ m : theory.Model,
    (oldEqE m).detN 10 = some (.ended (.unsupported [] (site "main" 1) .illTyped)) := by
  intro m
  have hd : den m.interp oldEqMod oldEq ⟨(oldEqE m).call.vals, s₀ m, s₀ m, 0⟩
      [⟨M.int, (0 : Int)⟩] = .unsupported .illTyped :=
    Region.den_unsupported_of_run (oldEq_run m)
  have hp : postVerdict m.interp (den m.interp oldEqMod) (oldEqE m).call (s₀ m) (s₀ m)
      ⟨M.int, (0 : Int)⟩ = .unsupported .illTyped := by
    rw [oldEq_post, hd]
    rfl
  have hx : exitEnd m.interp (den m.interp oldEqMod) (oldEqE m).call (s₀ m) (s₀ m)
      (site "main" 1) ⟨M.int, (0 : Int)⟩ = .unsupported [] (site "main" 1) .illTyped := by
    simp only [exitEnd, hp, ite_self]
  rw [oldEq_exit, hx]

/-- **So the module is not verified over the full family**: its exit's check is refuted. -/
theorem oldEq_not_verified : ¬ theory.ModuleVerified oldEqMod law noHeads theory.full :=
  Refuted.not_moduleVerified (refuted_of_detN (const 0) (by dyn_kernel_rfl)
    (by unfold Pre; dyn_kernel_rfl) (oldEq_unsupported _) (.inr ⟨_, rfl⟩))

/--
info: 'Strata.Dyn.ContractSemTest.OpenReject.oldEq_unsupported' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms oldEq_unsupported

/--
info: 'Strata.Dyn.ContractSemTest.OpenReject.oldEq_not_verified' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms oldEq_not_verified

/-! ## What a theory can't declare

Each declaration below is checked against the machine's rule at an operand where the machine stops
with a gap. -/

/-- Whether a tree ends unsupported at once. -/
def stopsUnsupported {ε : Eff} {X Y : Type} : Sem ε X Y → Bool
  | .stop (.fault f) => decide (FaultEnd.of f = .unsupported)
  | _ => false

/-- Whether a machine wrapper, at the operands `vs`, begins with a tree that ends unsupported. -/
def gapsAt {i : Nat} {ts : Array Ty}
    (w : Option ((s : Shape) × Impl Exec.Run M.at.interp M.at.W s (M.at.St (i, ts))))
    (vs : List (Dyn M.at.interp)) : Bool :=
  match w with
  | some ⟨_, impl⟩ =>
    match implBegin impl vs with
    | some (t, _) => stopsUnsupported t
    | none => false
  | none => false

/-- **A wrapper that `gapsAt` finds begins with a gap.** -/
theorem gapsAt_spec {i : Nat} {ts : Array Ty} {s : Shape}
    {impl : Impl Exec.Run M.at.interp M.at.W s (M.at.St (i, ts))} {vs : List (Dyn M.at.interp)}
    (hg : gapsAt (wrapperAt M i ts) vs = true) (hw : wrapperAt M i ts = some ⟨s, impl⟩) :
    ∃ f a, implBegin impl vs = some (.stop (.fault f), a) ∧ FaultEnd.of f = .unsupported := by
  rw [hw] at hg
  simp only [gapsAt] at hg
  split at hg
  · next t a heq =>
    match t, hg with
    | .stop (.fault f), hg => exact ⟨f, a, heq, of_decide_eq_true hg⟩
  · cases hg

/-- `g`, fixed at `0` everywhere. -/
def gZero : OpenDecl OpenTheory.base.I := ⟨[M.str], M.int, fun _ => some (0 : Int)⟩

/-- The string `"a"`. -/
def strA : OpenTheory.base.I M.str := ("a" : String)

/-- `g`'s machine wrapper ends unsupported at the operand `"a"`: its result is open there. -/
theorem g_gaps : gapsAt (wrapperAt M (pos OpenTest.g.name) #[]) (dynsOf gZero.args strA) = true := by
  dyn_kernel_rfl

/-- The honest declaration of `g`, open everywhere, agrees with the machine. -/
theorem g_open : OpenKeyAgree rel (pos OpenTest.g.name) #[] gDecl := open_of_wrapper _ g_wrapper nofun

/-- **A theory can't fix `g`'s result**, which the machine leaves open: at `"a"`, the machine
gaps, but the declaration has the value `0`. -/
theorem g_not_fixed : ¬ OpenKeyAgree rel (pos OpenTest.g.name) #[] gZero := by
  rintro ⟨impl, hw, _, hb, _⟩
  obtain ⟨f, a, hi, -⟩ := gapsAt_spec g_gaps hw
  obtain ⟨t, a', hi', x, ht, -⟩ := hb _ strA (ValRel.id_dyns _)
  cases hi.symm.trans hi'
  cases ht

/-- `part`'s shape. -/
abbrev partShape : Shape := { args := [M.int], ret := some M.int }

/-- A rule for `part` that gives `0` everywhere. -/
def partZero : Op OpenTheory.base.I OpenTheory.base.W (OpenTheory.base.St (pos OpenTest.part.name, #[])) :=
  ⟨partShape, .own (Fn.ofPayload [M.int] fun _ => .ret (0 : Int))⟩

/-- `part`'s machine wrapper ends unsupported at `0`. -/
theorem part_gaps : gapsAt (wrapperAt M (pos OpenTest.part.name) #[]) [⟨M.int, (0 : Int)⟩] = true := by
  dyn_kernel_rfl

/-- The rule that gives `0` everywhere returns `0` at `0`. -/
theorem partZero_begin : partZero.begin [⟨M.int, (0 : Int)⟩] =
    some (Sem.ret (0 : Int), ContractSem.noAgain partShape) := by
  dyn_kernel_rfl

/-- **A rule can't give a value where the machine's rule gaps**: at `0`, `part` stops with a gap,
but `partZero` gives `0`. -/
theorem partZero_not_rule : ¬ RuleKeyAgree .strict rel (pos OpenTest.part.name) #[] partZero := by
  rintro ⟨impl, hw, hb, -⟩
  obtain ⟨f, a, hi, -⟩ := gapsAt_spec part_gaps hw
  have h := hb [⟨M.int, (0 : Int)⟩] [⟨M.int, (0 : Int)⟩] (ValRel.id_dyns _)
  rw [hi, partZero_begin] at h
  obtain ⟨h, -⟩ := h
  cases h with
  | gap _ hc => obtain ⟨_, hc, _⟩ := hc; cases hc

/-- A reading of `forallI` that blocks. -/
def forallBlocks : Op OpenTheory.base.I OpenTheory.base.W
    (OpenTheory.base.St (pos OpenTest.forallI.name, #[])) :=
  ⟨forallShape, .own (.stop (.fault (.blocked "ot.forallI: false")))⟩

/-- `forallI`'s machine wrapper ends unsupported. -/
theorem forallI_gaps : gapsAt (wrapperAt M (pos OpenTest.forallI.name) #[]) [] = true := by
  dyn_kernel_rfl

/-- The reading of `forallI` that blocks is blocked at once, at no operand. -/
theorem forallBlocks_begin :
    forallBlocks.begin [] =
      some (Sem.stop (.fault (.blocked "ot.forallI: false")), ContractSem.noAgain forallShape) := by
  dyn_kernel_rfl

/-- **A logical reading can't block where the machine gaps**: it would prune runs that Strata Core's
reading keeps. -/
theorem forallBlocks_not_logical :
    ¬ RuleKeyAgree .lax rel (pos OpenTest.forallI.name) #[] forallBlocks := by
  rintro ⟨impl, hw, hb, -⟩
  obtain ⟨f, a, hi, hf⟩ := gapsAt_spec forallI_gaps hw
  have h := hb [] [] trivial
  rw [hi, forallBlocks_begin] at h
  obtain ⟨h, -⟩ := h
  cases h with
  | gap _ hc => cases hc with | fault hb' => exact hb' rfl
  | fail hf' _ => exact hf' hf

/-! ## Declarations fit the marks -/

/-- **Every theory's declaration at an operation fits the operation's mark**, read from its
signature. -/
theorem decl_fits {T : Theory OpenTest.env M} {isig : InsnSig OpenTest.env}
    (r : InsnRef OpenTest.env isig) (hl : decide (pos r.name < M.ops.size) = true)
    (hn : (M.ops[pos r.name]?).map (·.1) = some r.name) :
    ContractSem.Decl.fits (T.decl (pos r.name, #[])) isig.mark = true := by
  have hm := T.marks (pos r.name) (of_decide_eq_true hl) #[]
  rwa [name_eq hn, InsnRef.mark_eq] at hm

/-- **No theory declares the unmarked `eq` open.** -/
theorem eq_not_open (T : Theory OpenTest.env M) (d : OpenDecl T.base.I) :
    T.decl (pos OpenTest.eq.name, #[]) ≠ some (.open d) := by
  intro h
  have hm : ContractSem.Decl.fits (T.decl (pos OpenTest.eq.name, #[])) _ = true :=
    decl_fits (T := T) (OpenTest.eq.ref (e := OpenTest.env)) (by dyn_kernel_rfl) (by dyn_kernel_rfl)
  rw [h] at hm
  cases hm

/-- **No theory declares the open `f` a rule or a logical reading.** -/
theorem f_not_rule (T : Theory OpenTest.env M) (o : Op T.base.I T.base.W (T.base.St (pos OpenTest.f.name, #[]))) :
    T.decl (pos OpenTest.f.name, #[]) ≠ some (.rule o) ∧
      T.decl (pos OpenTest.f.name, #[]) ≠ some (.logical o) := by
  have hm : ContractSem.Decl.fits (T.decl (pos OpenTest.f.name, #[])) _ = true :=
    decl_fits (T := T) (OpenTest.f.ref (e := OpenTest.env)) (by dyn_kernel_rfl) (by dyn_kernel_rfl)
  exact ⟨fun h => (by rw [h] at hm; cases hm), fun h => (by rw [h] at hm; cases hm)⟩

/-- **No theory declares the open `f` a havoc.** -/
theorem f_not_havoc (T : Theory OpenTest.env M) (t : Ty) :
    T.decl (pos OpenTest.f.name, #[]) ≠ some (.havoc t) := by
  intro h
  have hm : ContractSem.Decl.fits (T.decl (pos OpenTest.f.name, #[])) _ = true :=
    decl_fits (T := T) (OpenTest.f.ref (e := OpenTest.env)) (by dyn_kernel_rfl) (by dyn_kernel_rfl)
  rw [h] at hm
  cases hm

/-- **No theory declares the havoc `pick` open.** -/
theorem pick_not_open (T : Theory OpenTest.env M) (d : OpenDecl T.base.I) :
    T.decl (pos OpenTest.pick.name, #[]) ≠ some (.open d) := by
  intro h
  have hm : ContractSem.Decl.fits (T.decl (pos OpenTest.pick.name, #[])) _ = true :=
    decl_fits (T := T) (OpenTest.pick.ref (e := OpenTest.env)) (by dyn_kernel_rfl) (by dyn_kernel_rfl)
  rw [h] at hm
  cases hm

end

end Strata.Dyn.ContractSemTest.OpenReject
