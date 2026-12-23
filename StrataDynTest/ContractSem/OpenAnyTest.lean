/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Base
public import StrataDyn.Exec
public import StrataDyn.Exec.Base
public import StrataDynTest.ContractSem.Helpers
public import StrataDyn.ContractSem.ModelsProps
public import StrataDynTest.ContractSem.OpenRejectTest
import StrataDyn.Env.WF
import StrataDyn.DSL
import all StrataDynTest.ContractSem.Helpers
import all StrataDyn.Base
import all StrataDyn.Env

-- `#guard` runs the checker as compiled code.
meta import StrataDynTest.ContractSem.Helpers

set_option autoImplicit false

/-!
# A request for any value at a tag whose values may hold a handle

A logical reading may ask for any value of a tag (`any`).  The step answers it only at a tag none
of whose values holds a handle (`AllNoHandle`); at a tag such as a list of refs, it ends the run
unsupported.  So a reading that asks for any list of refs is never read as one that gives only
the lists that hold no handle, the empty list.

The environment `AnyTest` has `refs`, a list of refs to integers, and `ints`, a list of integers,
both with no mark and a machine rule that stops with a gap.  Its theory reads each by the logical
reading that asks `any` at its tag, which the machine's gap allows (`LaxSafe`).

* `refs_declined`: in every model and state, the clause `notB(refsEmpty(refs()))` is unsupported
  (`declined`): its `any` request is at a list of refs.
* `refs_refuted`, `refs_not_verified`: so the module whose `main` requires that clause and whose
  body fails at an `assert` is refuted, and not verified, over the full family: its `requires` is
  not decided, so the whole program admits `main` at every sound entry.
* `ints_chosen`: the same clause over `ints` is unsupported because its runs choose its value
  (`chosen`): the `any` request at a list of integers answers both the empty list and `#[0]`.  So
  the handle, not the `any` request itself, makes the step decline the clause over `refs`.
* `refs_any_not_agree`: under `OpenTest`'s theory, no machine choice of a number agrees with an
  `any` request at a list of refs, in either mode.
-/

namespace Strata.Dyn.ContractSemTest

/-- Two lists with no machine rule, and what the clauses apply to them. -/
public environment AnyTest extends Base where
  namespace anyt
  open base
  /-- A list of refs to integers, with no mark and no machine rule. -/
  reads insn refs : Sequence (Ref Int)
  /-- A list of integers, with no mark and no machine rule. -/
  reads insn ints : Sequence Int
  /-- Whether a list of refs is empty. -/
  pure insn refsEmpty (a : Sequence (Ref Int)) : Bool
  /-- Whether a list of integers is empty. -/
  pure insn intsEmpty (a : Sequence Int) : Bool
  /-- `!b`. -/
  pure insn notB (b : Bool) : Bool
  /-- A failure unless `c`. -/
  pure insn assert (c : Bool) : Unit
  end anyt

#dyn_types AnyTest

namespace AnyRules

open Strata.Dyn.Exec

@[expose] public section

variable {ε : Eff} {E : Type}

@[dyn_sem AnyTest.refs] def refs {σ : Type} [Store σ] : Sem ε E (Array (Ref σ Int)) :=
  semanticGap "anyt.refs: no rule"

@[dyn_sem AnyTest.ints] def ints : Sem ε E (Array Int) :=
  semanticGap "anyt.ints: no rule"

@[dyn_sem AnyTest.refsEmpty] def refsEmpty {σ : Type} [Store σ] (a : Array (Ref σ Int)) : Bool :=
  a.isEmpty

@[dyn_sem AnyTest.intsEmpty] def intsEmpty (a : Array Int) : Bool := a.isEmpty

@[dyn_sem AnyTest.notB] def notB (b : Bool) : Bool := !b

@[dyn_sem AnyTest.assert] def assert (c : Bool) : Sem ε E Unit :=
  if c then pure () else semanticFailure "anyt.assert: false condition"

end

end AnyRules

@[expose] public section
#dyn_sem_table AnySem for AnyTest
end

namespace OpenAny

open Exec ContractSem Helpers

@[expose] public section

/-- `AnyTest`'s machine table. -/
abbrev M : Exec.Model := AnySem.model

/-- The carriers. -/
abbrev I : Ty → Type := Ty.decode Run (AnySem.H Run)

/-- The position of `AnyTest`'s operation `n` in the table, or one past the table. -/
def pos (n : Name) : Nat :=
  match M.index.find? n with
  | some (.impl i) => i
  | _ => M.ops.size

/-! ## The theory

The interpretation and the relation follow `OpenTheory`'s, for this table. They aren't shared,
because they depend on the table: `asBool_ofBool` holds by `rfl` only at the table's Booleans, and
tags 7 and 8 are the table's sequences and `Except`s. -/

/-- **The parts of a value**, one level down: a sequence's elements, an `Except`'s payload. -/
inductive Parts : (t : Ty) → I t → Dyn I → Prop where
  | elem {u : Ty} {xs : Array (I u)} {x : I u} : x ∈ xs.toList → Parts (.app 7 [u]) xs ⟨u, x⟩
  | error {e a : Ty} {x : I e} : Parts (.app 8 [e, a]) (Except.error x : Except (I e) (I a)) ⟨e, x⟩
  | ok {e a : Ty} {y : I a} : Parts (.app 8 [e, a]) (Except.ok y : Except (I e) (I a)) ⟨a, y⟩

/-- **The theory's interpretation**: the machine's carriers, world, names, heads and literals;
every cell where there is none is fresh; no locations; every world. -/
def base : ContractSem.Interp where
  H := AnySem.H Run
  W := M.W Run
  head n := M.typeIndex.find? n
  index n := M.index.find? n
  St key := M.stateOf Run key.1 key.2
  op _ := none
  unit := M.unit
  unitVal := M.unitVal Run
  bool := M.bool
  ofBool := M.ofBool Run
  asBool b := b
  asBool_ofBool _ := rfl
  int := M.int
  ofInt := M.ofInt Run
  float := M.float
  ofFloat := M.ofFloat Run
  str := M.str
  ofStr s := some (M.ofStr Run s)
  fresh s l := s.cells l = none
  fresh_free _ _ h := h
  fresh_finite _ h := h.free
  freshCaps s j := j ≠ 0 ∧ s.caps j = none
  freshCaps_free _ _ h := h
  freshCaps_finite _ h := h.freeCaps
  Loc := Empty
  live _ := nofun
  same := nofun
  refs _ _ := nofun
  locTag := none
  parts := Parts
  havoc _ _ := True

/-- The machine's view of a closure of this table is the closure. -/
theorem fnOf_raw (ts : List Ty) (u : Ty) (x : I (Ty.fn ts u)) : (M.at.fnOf x).raw = FnRef.raw x :=
  OpenTheory.fnRef_cast_raw _ (Ty.decodeList_eq_map Run (AnySem.H Run) ts) x

/-- **The relation**: the identity, since the theory has the machine's carriers. -/
def rel : Rel M base where
  toValRel := ValRel.id base
  val_fun _ _ _ _ h h' := h.symm.trans h'
  unit := ⟨rfl, rfl⟩
  bool _ := ⟨rfl, rfl⟩
  bool_inv x _ h := by
    obtain ⟨_, h⟩ := h
    exact ⟨x, rfl, h.symm⟩
  int _ := ⟨rfl, rfl⟩
  int_inv x _ h := by
    obtain ⟨_, h⟩ := h
    exact ⟨x, rfl, h.symm⟩
  float _ := ⟨rfl, rfl⟩
  str _ _ h := ⟨rfl, Option.some.inj h⟩
  ref _ _ _ := ⟨fun h => h ▸ rfl, OpenTheory.ref_ext⟩
  fn ts u x y := by
    show x = y ↔ _
    simp only [RunModel.fnOf, FnRef.idx, FnRef.captured]
    rw [show (cast (M.at.fnEq ts u) x).raw = FnRef.raw x from fnOf_raw ts u x]
    exact ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun ⟨h, h'⟩ => OpenTheory.fnRef_ext h h'⟩

/-- The tags of a list of refs to integers and of a list of integers. -/
def refsTag : Ty := .app 7 [Ty.ref M.int]
def intsTag : Ty := .app 7 [M.int]

/-- A declaration at no type argument. -/
def plain {X : Type} (ts : Array Ty) (d : X) : Option X := if ts = #[] then some d else none

/-- The machine's own rule at a key, as a rule. -/
def machineRule (key : Nat × Array Ty) : Option (ContractSem.Decl base.I base.W (base.St key)) :=
  (wrapperAt M key.1 key.2).map fun w => .rule ⟨w.1, .machine w.2⟩

/-- The operations read by their machine rules. -/
def isMachine (i : Nat) : Bool :=
  i = pos Base.jump.name || i = pos AnyTest.refsEmpty.name || i = pos AnyTest.intsEmpty.name ||
    i = pos AnyTest.notB.name || i = pos AnyTest.assert.name

/-- **What the theory declares at each key**: `refs` and `ints` by the logical reading that asks
for any value of the operation's tag, the operations of `isMachine` by their machine rules, and
nothing else. -/
def decl (key : Nat × Array Ty) : Option (ContractSem.Decl base.I base.W (base.St key)) :=
  if key.1 = pos AnyTest.refs.name then plain key.2 (.logical (havocOp refsTag))
  else if key.1 = pos AnyTest.ints.name then plain key.2 (.logical (havocOp intsTag))
  else if isMachine key.1 then machineRule key
  else none

/-- The heads whose values hold no handle: the primitives other than refs and closures. -/
def heads (h : Nat) : Bool := 2 ≤ h && h ≤ 9

/-- The name of the operation at a position, from the table's lookup. -/
theorem name_eq {i : Nat} {h : i < M.ops.size} {n : Name} (hn : (M.ops[i]?).map (·.1) = some n) :
    M.ops[i].1 = n := by
  rw [Array.getElem?_eq_getElem h] at hn
  exact Option.some.inj hn

/-- A declaration fits the mark of the operation at a position where it fits the signature's of
the operation that the table names there. -/
theorem fits_at {St : Type} {i : Nat} {h : i < M.ops.size} {isig : InsnSig AnyTest.env}
    (r : InsnRef AnyTest.env isig) (hn : (M.ops[i]?).map (·.1) = some r.name)
    {d : Option (ContractSem.Decl base.I base.W St)}
    (hd : ContractSem.Decl.fits d isig.mark = true) :
    ContractSem.Decl.fits d (AnyTest.env.markOf M.ops[i].1) = true := by
  rw [name_eq hn, InsnRef.mark_eq]
  exact hd

/-- A declaration at no type argument fits where the declaration does. -/
theorem fits_plain {St : Type} {ts : Array Ty} {d : ContractSem.Decl base.I base.W St}
    {m : ResultMark} (h : ContractSem.Decl.fits (some d) m = true) :
    ContractSem.Decl.fits (plain ts d) m = true := by
  unfold plain
  split
  · exact h
  · rfl

/-- The machine's own rule fits an operation with no mark. -/
theorem fits_machineRule (key : Nat × Array Ty) :
    ContractSem.Decl.fits (machineRule key) .none = true := by
  unfold machineRule
  cases wrapperAt M key.1 key.2 <;> rfl

/-- Each operation's declaration fits its environment's mark: none of them is marked. -/
theorem marks : ∀ i (h : i < M.ops.size) ts,
    ContractSem.Decl.fits (decl (i, ts)) (AnyTest.env.markOf M.ops[i].1) = true := by
  intro i h ts
  simp only [decl]
  split
  · subst_vars
    exact fits_at (AnyTest.refs.ref (e := AnyTest.env)) (by dyn_kernel_rfl) (fits_plain rfl)
  split
  · subst_vars
    exact fits_at (AnyTest.ints.ref (e := AnyTest.env)) (by dyn_kernel_rfl) (fits_plain rfl)
  split
  · next hr =>
    simp only [isMachine, Bool.or_eq_true, decide_eq_true_eq] at hr
    rcases hr with (((hr | hr) | hr) | hr) | hr <;> subst_vars
    · exact fits_at (Base.jump.ref (e := AnyTest.env)) (by dyn_kernel_rfl) (fits_machineRule _)
    · exact fits_at (AnyTest.refsEmpty.ref (e := AnyTest.env)) (by dyn_kernel_rfl)
        (fits_machineRule _)
    · exact fits_at (AnyTest.intsEmpty.ref (e := AnyTest.env)) (by dyn_kernel_rfl)
        (fits_machineRule _)
    · exact fits_at (AnyTest.notB.ref (e := AnyTest.env)) (by dyn_kernel_rfl) (fits_machineRule _)
    · exact fits_at (AnyTest.assert.ref (e := AnyTest.env)) (by dyn_kernel_rfl)
        (fits_machineRule _)
  · rfl

/-- A declaration at no type argument is the declaration, at no type argument. -/
theorem plain_eq {X : Type} {ts : Array Ty} {x y : X} (h : plain ts x = some y) :
    ts = #[] ∧ x = y := by
  unfold plain at h
  split at h
  · exact ⟨by assumption, Option.some.inj h⟩
  · cases h

/-- A key of `machineRule` has the shape of its declaration in the machine's table. -/
theorem shape_machineRule {key : Nat × Array Ty} {d : ContractSem.Decl base.I base.W (base.St key)}
    (h : machineRule key = some d) : shapeAt M key.1 key.2 = some d.shape := by
  unfold machineRule at h
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [← wrapperAt_shape, hw]
  rfl

/-- `machineRule` declares only rules. -/
theorem machineRule_rule {key : Nat × Array Ty} {d : ContractSem.Decl base.I base.W (base.St key)}
    (h : machineRule key = some d) : ∃ o, d = .rule o := by
  unfold machineRule at h
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨_, rfl⟩

/-- **The theory's declarations**: the logical readings of `refs` and `ints` at no type argument,
and the rules of `machineRule`. -/
theorem decl_cases {i : Nat} {ts : Array Ty} {d : ContractSem.Decl base.I base.W (base.St (i, ts))}
    (h : decl (i, ts) = some d) :
    (ts = #[] ∧ (i = pos AnyTest.refs.name ∧ d = .logical (havocOp refsTag) ∨
      i = pos AnyTest.ints.name ∧ d = .logical (havocOp intsTag))) ∨
      machineRule (i, ts) = some d := by
  simp only [decl] at h
  split at h
  · next hi => obtain ⟨hts, rfl⟩ := plain_eq h; exact .inl ⟨hts, .inl ⟨hi, rfl⟩⟩
  split at h
  · next hi => obtain ⟨hts, rfl⟩ := plain_eq h; exact .inl ⟨hts, .inr ⟨hi, rfl⟩⟩
  split at h
  · exact .inr h
  · cases h

/-- Each declaration has its operation's shape in the machine's table. -/
theorem shape_eq : ∀ i ts d, decl (i, ts) = some d → shapeAt M i ts = some d.shape := by
  intro i ts d h
  rcases decl_cases h with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | h
  · exact (by dyn_kernel_rfl : shapeAt M (pos AnyTest.refs.name) #[] = some (havocShape refsTag))
  · exact (by dyn_kernel_rfl : shapeAt M (pos AnyTest.ints.name) #[] = some (havocShape intsTag))
  · exact shape_machineRule h

/-- The parts of a value at a free tag are at free tags. -/
theorem parts_free : ∀ t x w, Ty.freeBy heads t = true → base.parts t x w →
    Ty.freeBy heads w.1 = true := by
  intro t x w ht hp
  cases (hp : Parts t x w) <;>
    simp only [Ty.freeBy, Ty.freeByList, Bool.and_true, Bool.and_eq_true] at ht ⊢ <;> simp [ht]

/-- **The machine rules agree with themselves strictly**, under the identity relation. -/
theorem rule_agree : ∀ i ts o, decl (i, ts) = some (.rule o) → RuleKeyAgree .strict rel i ts o := by
  intro i ts o h
  rcases decl_cases h with ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩ | h
  · cases h
  · cases h
  unfold machineRule at h
  obtain ⟨⟨s, impl⟩, hw, he⟩ := Option.map_eq_some_iff.mp h
  cases he
  exact ⟨impl, hw, BeginAgree.id_operands (Γ := base) .strict (i, ts) impl⟩

/-- `refs`'s wrapper: a gap. -/
theorem refs_wrapper : wrapperAt M (pos AnyTest.refs.name) #[] =
    some ⟨havocShape refsTag, .sem (semanticGap "anyt.refs: no rule")⟩ := by
  dyn_kernel_rfl
/-- `ints`'s wrapper: a gap. -/
theorem ints_wrapper : wrapperAt M (pos AnyTest.ints.name) #[] =
    some ⟨havocShape intsTag, .sem (semanticGap "anyt.ints: no rule")⟩ := by
  dyn_kernel_rfl

/-- **A request for any value agrees laxly with a wrapper that gaps**: the machine stops with a
gap, so lax agreement asks only that the reading's tree can't stop the run (`LaxSafe`), and a tree
that asks `any` and returns the answer can't. -/
theorem any_of_gap {i : Nat} {t : Ty} (msg : String)
    (hw : wrapperAt M i #[] = some ⟨havocShape t, .sem (semanticGap msg)⟩) :
    RuleKeyAgree .lax rel i #[] (havocOp t) :=
  ⟨_, hw, BeginAgree.id_operands_of (Γ := base) .lax _ (havocOp t) _ fun vs => by
    cases vs with
    | nil => exact ⟨.gap rfl (.logical fun _ => .ret _), fun _ _ _ => .fail nofun rfl⟩
    | cons => trivial⟩

/-- **The logical readings agree with the machine laxly.** -/
theorem logical_agree : ∀ i ts o, decl (i, ts) = some (.logical o) →
    RuleKeyAgree .lax rel i ts o := by
  intro i ts o h
  rcases decl_cases h with ⟨rfl, ⟨rfl, ho⟩ | ⟨rfl, ho⟩⟩ | h
  · cases ho; exact any_of_gap _ refs_wrapper
  · cases ho; exact any_of_gap _ ints_wrapper
  · obtain ⟨_, he⟩ := machineRule_rule h
    cases he

/-- The theory declares nothing open. -/
theorem decl_not_open {key : Nat × Array Ty} {d : OpenDecl base.I} : decl key ≠ some (.open d) := by
  intro h
  obtain ⟨i, ts⟩ := key
  rcases decl_cases h with ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩ | h
  · cases h
  · cases h
  · obtain ⟨_, he⟩ := machineRule_rule h
    cases he
/-- The theory declares no havoc. -/
theorem decl_not_havoc {key : Nat × Array Ty} {t : Ty} : decl key ≠ some (.havoc t) := by
  intro h
  obtain ⟨i, ts⟩ := key
  rcases decl_cases h with ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩ | h
  · cases h
  · cases h
  · obtain ⟨_, he⟩ := machineRule_rule h
    cases he

/-- **`AnyTest`'s theory.** -/
def theory : Theory AnyTest.env M where
  base := base
  base_op _ := rfl
  decl := decl
  rel := rel
  index_eq _ := rfl
  head_eq _ := rfl
  lits_eq := ⟨rfl, rfl, rfl, rfl, rfl⟩
  marks := marks
  shape_eq := shape_eq
  heads := heads
  parts_free := parts_free
  rule_agree := rule_agree
  logical_agree := logical_agree
  open_agree _ _ _ h := absurd h decl_not_open
  havoc_agree _ _ _ h := absurd h decl_not_havoc

/-- **The theory's model**: it has no open point. -/
def model : theory.Model where
  val _ _ h := absurd h decl_not_open
  agrees _ _ h := absurd h decl_not_open

/-! ## The values the `any` requests ask for -/

/-- **A list of refs may hold a handle**: in every model, the list of one ref holds that ref, in
every state. -/
theorem refs_not_allNoHandle (m : theory.Model) : ¬ AllNoHandle m.interp refsTag := fun h =>
  h { world := () } (show m.interp.I refsTag from #[(⟨⟨0, trivial⟩⟩ : Ref Run (I M.int))])
    ⟨Ty.ref M.int, ⟨⟨0, trivial⟩⟩⟩
    (.part (.root (List.mem_singleton_self _)) (Parts.elem (List.mem_singleton_self _)))
    (.inl ⟨M.int, rfl⟩)

/-- **No list of integers holds a handle**, in any model: its tag is free. -/
theorem ints_allNoHandle (m : theory.Model) : AllNoHandle m.interp intsTag :=
  AllNoHandle.of_free (Γ := m.interp) (heads := theory.heads) theory.parts_free rfl

/-! ## The modules -/

/-- The environment of the test modules. -/
abbrev E : Env Unit := AnyTest.env

attribute [local simp] Base.Ref Base.Internal.Ref.toRaw_ty Base.Sequence
  Base.Internal.Sequence.toRaw_ty Base.Int Base.Internal.Int.toRaw_ty

/-- `Sequence (Ref Int)` and `Sequence Int`. -/
def tyRefs : TypeExpr E :=
  lit (Base.Sequence (Base.Ref Base.Int))
    (.app Base.Sequence.name #[.app Base.Ref.name #[.app Base.Int.name #[]]]) (by simp)
def tyInts : TypeExpr E :=
  lit (Base.Sequence Base.Int) (.app Base.Sequence.name #[.app Base.Int.name #[]]) (by simp)

/-- The clause `clause() { a = refs(); b = refsEmpty(a); n = notB(b); ret n }`. -/
def refsReq : Region E Unit :=
  ⟨#[block "clause" #[] #[
    app (val 10 tyRefs) (AnyTest.refs.ref (e := E)) ⟨#[], rfl⟩ [],
    app (val 11 tyBool) (AnyTest.refsEmpty.ref (e := E)) ⟨#[], rfl⟩ [10],
    app (val 12 tyBool) (AnyTest.notB.ref (e := E)) ⟨#[], rfl⟩ [11]] 12]⟩

/-- The clause `clause() { a = ints(); b = intsEmpty(a); n = notB(b); ret n }`. -/
def intsReq : Region E Unit :=
  ⟨#[block "clause" #[] #[
    app (val 10 tyInts) (AnyTest.ints.ref (e := E)) ⟨#[], rfl⟩ [],
    app (val 11 tyBool) (AnyTest.intsEmpty.ref (e := E)) ⟨#[], rfl⟩ [10],
    app (val 12 tyBool) (AnyTest.notB.ref (e := E)) ⟨#[], rfl⟩ [11]] 12]⟩

/-- `main() -> Int requires req { b = false; u = assert(b); z = 0; ret z }`. -/
def mainOf (req : Region E Unit) : Func E Unit :=
  fn "main" tyInt (some (block "entry" #[] #[
    .const () (val 1 tyBool) (.bool false),
    app (val 2 tyUnit) (AnyTest.assert.ref (e := E)) ⟨#[], rfl⟩ [1],
    .const () (val 3 tyInt) (.int 0)] 3))
    { requires := #[{ region := req }] }

/-- The modules with `main` alone, whose `requires` reads `refs` and `ints`. -/
def refsMod : Module.Raw E Unit :=
  { name := .str .base "refs", info := (), funcs := #[mainOf refsReq] }
def intsMod : Module.Raw E Unit :=
  { name := .str .base "ints", info := (), funcs := #[mainOf intsReq] }

#guard checks refsMod
#guard checks intsMod

/-- **The theory refuses no application of `refsMod`**: `refs` has no mark. -/
theorem refsMod_not_refused : theory.refuses refsMod = false := by dyn_kernel_rfl

/-- A model's interpretation reads its functions' signatures as the theory's. -/
theorem sig_eq (m : theory.Model) (f : Func E Unit) : m.interp.sig f = base.sig f := rfl

/-- `main` of `Mod`, called with no arguments from the state `s`. -/
def mainE {Mod : Module.Raw E Unit} (h : 0 < Mod.funcs.size)
    (hs : base.sig (Mod.funcs[0]'h) = some ([], M.int)) (m : theory.Model) (s : m.interp.S) :
    Entry m.interp Mod :=
  ⟨inv 0 h M.int ((sig_eq m _).trans hs), s⟩

/-- `main` of `refsMod` and of `intsMod`. -/
def refsE (m : theory.Model) (s : m.interp.S) : Entry m.interp refsMod :=
  mainE (by decide) (by dyn_kernel_rfl) m s
def intsE (m : theory.Model) (s : m.interp.S) : Entry m.interp intsMod :=
  mainE (by decide) (by dyn_kernel_rfl) m s

/-- The empty state. -/
def s₀ (m : theory.Model) : m.interp.S := { world := () }

/-! ## The clause over `refs` is unsupported -/

/-- What the clause over `refs` sees at `refsE m s`. -/
def rCtx (m : theory.Model) (s : m.interp.S) : ContractSem.Ctx (Dyn m.interp.I) m.interp.S :=
  ⟨(refsE m s).call.vals, s, s, 0⟩

/-- The denotation that the clause's run reads by. -/
noncomputable abbrev rD (m : theory.Model) : Den m.interp E Unit :=
  Region.nestedDen m.interp refsMod refsReq

/-- Where the clause's run starts, and where it is one step in. -/
noncomputable def rStart (m : theory.Model) (s : m.interp.S) : Conf m.interp E Unit :=
  (Conf.region? refsReq (rCtx m s) []).getD (Conf.idle s)
noncomputable def rAny (m : theory.Model) (s : m.interp.S) : Conf m.interp E Unit :=
  (rStart m s).after (rD m) (Root.spec : Root m.interp refsMod) 1

/-- The empty list of refs. -/
def nilRefs (m : theory.Model) : m.interp.I refsTag := (#[] : Array (I (Ty.ref M.int)))

/-- The clause's run starts at `rStart`. -/
theorem r_start : ∀ (m : theory.Model) (s : m.interp.S),
    Conf.region? refsReq (rCtx m s) [] = some (rStart m s) := by kernel_rfl_forall
/-- After one step, the clause's run is at `rAny`. -/
theorem r_one : ∀ (m : theory.Model) (s : m.interp.S),
    (rStart m s).detN m.interp (rD m) (Root.spec : Root m.interp refsMod) 1 =
      some (.running (rAny m s)) := by kernel_rfl_forall
/-- One step in, the clause asks `refs`'s reading for any list of refs. -/
theorem r_any_some : ∀ (m : theory.Model) (s : m.interp.S),
    ((rAny m s).anyAt? refsTag (nilRefs m)).isSome = true := by kernel_rfl_forall

/-- **The clause over `refs` is unsupported** in every model and state: its `any` request is at a
list of refs, which may hold a handle. -/
theorem refs_declined (m : theory.Model) (s : m.interp.S) :
    den m.interp refsMod refsReq (rCtx m s) [] = .unsupported .declined :=
  Region.den_unsupported_of_detN (r_start m s) (Conf.detN_succ_of 1 (r_one m s)
    (Conf.det_any_declined (r_any_some m s) (refs_not_allNoHandle m)))

/-- **`main`'s `requires` is decided at no entry**, in no model. -/
theorem refs_not_reqDecided (m : theory.Model) (s : m.interp.S) :
    ¬ ReqDecided m.interp refsMod (refsE m s) :=
  not_reqDecided_of_one (k := { region := refsReq }) rfl (.inr ⟨_, refs_declined m s⟩)

/-- `main`'s body fails at its `assert`, in every model and from every state. -/
theorem refs_fails : ∀ (m : theory.Model) (s : m.interp.S), (refsE m s).detN 10 =
    some (.ended (.failed [] (site "main" 1)
      (.fault (.failure "anyt.assert: false condition")))) := by
  kernel_rfl_forall

/-- The empty state is sound. -/
theorem s₀_ok (m : theory.Model) : StateOK m.interp refsMod (s₀ m) :=
  ⟨⟨0, fun _ _ => ⟨rfl, rfl⟩⟩, fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩

/-- **The whole program refutes `main`'s `assert`** over the full family, under every call law and
head invariants: `main`'s `requires` is not decided, so `main` is admitted from the empty state,
and its body fails there. -/
theorem refs_refuted (law : Law base refsMod) (H : Heads) :
    Refuted theory.full (fun m => Whole m.interp refsMod (m.law law) H allRoots)
      fun _ => .check (site "main" 1) :=
  ⟨model, trivial, refsE model (s₀ _),
    ⟨trivial, by dyn_kernel_rfl, .inr (refs_not_reqDecided model _),
      fun _ hx => (nomatch hx), s₀_ok model⟩,
    trivial, refsE model (s₀ _), [], .root, .inl ⟨_, (Entry.ends_only 10 (refs_fails model _) _).1⟩⟩

/-- **So `refsMod` is not verified** over the full family, under every call law and head
invariants. -/
theorem refs_not_verified (law : Law base refsMod) (H : Heads) :
    ¬ theory.ModuleVerified refsMod law H theory.full :=
  Refuted.not_moduleVerified (refs_refuted law H)

/-! ## The same clause over `ints` is unsupported because its runs choose its value -/

/-- What the clause over `ints` sees at `intsE m s`. -/
def iCtx (m : theory.Model) (s : m.interp.S) : ContractSem.Ctx (Dyn m.interp.I) m.interp.S :=
  ⟨(intsE m s).call.vals, s, s, 0⟩

/-- The denotation that the clause's run reads by. -/
noncomputable abbrev iD (m : theory.Model) : Den m.interp E Unit :=
  Region.nestedDen m.interp intsMod intsReq

/-- Where the clause's run starts, where it is one step in, and where it goes on after the `any`
request gives `v`. -/
noncomputable def iStart (m : theory.Model) (s : m.interp.S) : Conf m.interp E Unit :=
  (Conf.region? intsReq (iCtx m s) []).getD (Conf.idle s)
noncomputable def iAny (m : theory.Model) (s : m.interp.S) : Conf m.interp E Unit :=
  (iStart m s).after (iD m) (Root.spec : Root m.interp intsMod) 1
noncomputable def iAfter (m : theory.Model) (s : m.interp.S) (v : Array Int) :
    Conf m.interp E Unit :=
  ((iAny m s).anyAt? intsTag v).getD (Conf.idle s)

/-- The clause's run starts at `iStart`. -/
theorem i_start : ∀ (m : theory.Model) (s : m.interp.S),
    Conf.region? intsReq (iCtx m s) [] = some (iStart m s) := by kernel_rfl_forall
/-- After one step, the clause's run is at `iAny`. -/
theorem i_one : ∀ (m : theory.Model) (s : m.interp.S),
    (iStart m s).detN m.interp (iD m) (Root.spec : Root m.interp intsMod) 1 =
      some (.running (iAny m s)) := by kernel_rfl_forall
/-- One step in, the clause asks `ints`'s reading for any list of integers `v`. -/
theorem i_after : ∀ (m : theory.Model) (s : m.interp.S) (v : Array Int),
    (iAny m s).anyAt? intsTag v = some (iAfter m s v) := by kernel_rfl_forall
/-- After the request gives `v`, the clause returns whether `v` is not empty. -/
theorem i_rest : ∀ (m : theory.Model) (s : m.interp.S) (v : Array Int),
    (iAfter m s v).detN m.interp (iD m) (Root.spec : Root m.interp intsMod) 10 =
      some (.ended (.done ⟨M.bool, !v.isEmpty⟩ s)) := by kernel_rfl_forall

/-- Where the request gives `v`, a run of the clause returns whether `v` is not empty. -/
theorem i_run (m : theory.Model) (s : m.interp.S) (v : Array Int) :
    Run m.interp intsMod (iD m) (noCalls _ _) .spec (iStart m s)
      (.ended (.done ⟨M.bool, !v.isEmpty⟩ s)) :=
  Run.trans (Run.of_detN 1 (i_one m s))
    (.cons (Step.of_anyAt? (ints_allNoHandle m) (i_after m s v)) (Run.of_detN _ (i_rest m s v)))

/-- Every run of the clause to an end returns a value. -/
theorem i_ends (m : theory.Model) (s : m.interp.S) (y : Final m.interp)
    (hr : Run m.interp intsMod (iD m) (noCalls _ _) .spec (iStart m s) (.ended y)) :
    ∃ v s', y = .done v s' := by
  obtain ⟨v, a', ha, hr'⟩ := Run.any_inv (v₀ := (#[] : Array Int)) (ints_allNoHandle m)
    (by rw [i_after m s #[]]; rfl) (Run.ends_after_detN 1 (i_one m s) hr)
  rw [i_after m s v] at ha
  cases ha
  exact ⟨_, _, Run.end_of_detN _ (i_rest m s v) hr'⟩

/-- **The clause over `ints` is unsupported because its runs choose its value**, in every model
and state: one run returns `false` (the request gives `#[]`), and another `true` (`#[0]`). -/
theorem ints_chosen (m : theory.Model) (s : m.interp.S) :
    den m.interp intsMod intsReq (iCtx m s) [] = .unsupported .chosen :=
  Region.den_chosen_of_ends (i_start m s) (i_ends m s) (i_run m s #[]) (i_run m s #[0]) (by
    intro h
    have := eq_of_heq (Sigma.mk.inj h).2
    simp at this)

/-! ## No machine choice agrees with a request for any list of refs -/

/-- **No machine choice of a number agrees with an `any` request at a list of refs**, under
`OpenTest`'s theory, in either mode, whatever the trees that follow: a list of one ref holds a
handle (`OpenReject.refs_handle`), so not every value of the tag holds none. -/
theorem refs_any_not_agree {I' : Ty → Type} {W : Type} {St : Nat × Array Ty → Type} (md : Mode)
    (R : ValRel I' W St OpenTheory.base) {rs : List (List Ty × Ty)} {ps : List (List Ty)}
    {S S' X Y : Type} (rst : S → S' → Prop) (rr : X → Y → Prop)
    (k : Nat → Tree I' Exec.Run W rs ps S X)
    (k' : OpenTheory.base.I OpenTheory.refsTag →
      CTree OpenTheory.base.I OpenTheory.base.W rs ps S' Y) :
    ¬ TreeAgree md R rst rr (.choose k) (.vis (.inr (.any OpenTheory.refsTag)) k') := by
  intro h
  cases h with
  | any _ hall _ _ =>
    exact OpenReject.refs_handle { world := () } ⟨⟨0, trivial⟩⟩
      (hall { world := () } #[⟨⟨0, trivial⟩⟩])

/-! ## Axioms -/

/--
info: 'Strata.Dyn.ContractSemTest.OpenAny.refs_declined' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms refs_declined

/--
info: 'Strata.Dyn.ContractSemTest.OpenAny.refs_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms refs_refuted

/--
info: 'Strata.Dyn.ContractSemTest.OpenAny.refs_not_verified' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms refs_not_verified

/--
info: 'Strata.Dyn.ContractSemTest.OpenAny.ints_chosen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ints_chosen

/--
info: 'Strata.Dyn.ContractSemTest.OpenAny.refs_any_not_agree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms refs_any_not_agree

end

end OpenAny

end Strata.Dyn.ContractSemTest
