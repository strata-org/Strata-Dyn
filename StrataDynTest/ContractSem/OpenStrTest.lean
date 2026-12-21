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
public import StrataDynTest.ContractSem.OpenTheory
import StrataDyn.Env.WF
import StrataDyn.DSL
import all StrataDynTest.ContractSem.Helpers
import all StrataDyn.Base
import all StrataDyn.Env

-- `#guard` runs the checker as compiled code.
meta import StrataDynTest.ContractSem.Helpers

set_option autoImplicit false

/-!
# A string that no machine string stands for

A theory may read a type by a carrier with more values than the machine's.  This file shows that
such a surplus value can't make a rule give a result, so it can't hide a run.

The environment `StrTest` has string equality `strEq`, a universal `forallStr` over the strings,
whose machine rule gaps, and `assert`.  Its theory reads a string as an `Option String`: `some s`
is the machine's `s`, and `none` is a surplus value.  The honest reading of `strEq` gaps wherever
an operand is `none`.

* `badStrEq_not_rule`: a reading of `strEq` that is `false` at `none` is no rule, although it
  agrees with the machine's wherever machine strings stand for its operands.  No machine operands
  are related to `none, none`, and the last clause of `RuleKeyAgree` asks a rule to gap there.
* `not_moduleVerified`: a module whose `main` requires `forallStr(k => strEq(k, k))`, and whose
  body fails, is not verified.  The universal's body is unsupported at `none`, so the clause is
  unsupported and `RequiresDecided` fails (`not_requiresDecided`).  The other conditions of the
  verdict hold (`vacuous_rest`), although `main`'s body fails (`main_fails`).
* `Rel.payload_refl`: under the identity relation, every list of operands is related to itself, so
  the last clause of `RuleKeyAgree` holds of every rule (`openTheory_unrelated`).
-/

namespace Strata.Dyn.ContractSemTest

/-- String equality, a universal over the strings, and `assert`. -/
public environment StrTest extends Base where
  namespace st
  open base
  /-- `a = b`. -/
  pure insn strEq (a b : String) : Bool
  /-- A failure unless `c`. -/
  pure insn assert (c : Bool) : Unit
  /-- Whether `body` holds at every string. -/
  pure insn forallStr (&body (k : String) : Bool) : Bool
  end st

#dyn_types StrTest

namespace StrRules

open Strata.Dyn.Exec

@[expose] public section

variable {ε : Eff} {E : Type}

@[dyn_sem StrTest.strEq] def strEq (a b : String) : Bool := a == b

@[dyn_sem StrTest.assert] def assert (c : Bool) : Sem ε E Unit :=
  if c then pure () else semanticFailure "st.assert: false condition"

@[dyn_sem StrTest.forallStr]
def forallStr (_body : Exec.Region ε [String] Bool) : Sem ε E Bool :=
  semanticGap "st.forallStr: a logical formula does not execute"

end

end StrRules

@[expose] public section
#dyn_sem_table StrSem for StrTest
end

namespace OpenStr

open Exec ContractSem Helpers

@[expose] public section

/-- `StrTest`'s machine table. -/
abbrev M : Exec.Model := StrSem.model

/-- The machine's carriers. -/
abbrev MI : Ty → Type := M.at.interp

/-- The position of `StrTest`'s operation `n` in the table, or one past the table. -/
def pos (n : Name) : Nat :=
  match M.index.find? n with
  | some (.impl i) => i
  | _ => M.ops.size

/-! ## The theory's interpretation -/

/-- **The theory's Lean type constructors**: the machine's, except that a string is an
`Option String`, where `none` is a string that no machine string stands for. -/
@[reducible] def H : Nat → List Type → Type
  | 6, [] => Option String
  | h, as => StrSem.H Run h as

/-- The theory's carriers. -/
abbrev I : Ty → Type := Ty.decode Run H

/-- **The theory's interpretation**: the machine's world, names, heads and literals, with a string
literal `s` read as `some s`; every cell where there is none is fresh; no locations; no value has
parts; every world. -/
def base : ContractSem.Interp where
  H := H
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
  ofStr s := some (some s)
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
  parts _ _ _ := False
  havoc _ _ := True

-- The machine's string type is the one at head 6, which `H` reads as `Option String`.
example : M.str = .app 6 [] := rfl

/-! ## The relation with the machine's values -/

/-- **The theory's value that a machine value stands for**, if any: a ref at its location, a
closure at its function and captures cell, a string `s` as `some s`, and a unit, Boolean, integer
or float as itself; a value of any other tag stands for none. -/
def up : (t : Ty) → MI t → Option (I t)
  | .app 0 [u], x => some ⟨(cast (M.at.refEq u) x).raw⟩
  | .app 1 [.list _, _], x => some ⟨(M.at.fnOf x).raw⟩
  | .app 2 [], x => some x
  | .app 3 [], x => some x
  | .app 4 [], x => some x
  | .app 5 [], x => some x
  | .app 6 [], x => some (some x)
  | _, _ => none

/-- A raw ref is its location. -/
theorem refRaw_ext {x y : Ref.Raw Run} (h : x.loc = y.loc) : x = y := by
  obtain ⟨l, _⟩ := x
  obtain ⟨l', _⟩ := y
  cases h
  rfl

/-- A raw closure is its function and its captures cell. -/
theorem fnRaw_ext {x y : FnRef.Raw Run} (h : x.idx = y.idx) (h' : x.captured = y.captured) :
    x = y := by
  obtain ⟨i, c, _⟩ := x
  obtain ⟨i', c', _⟩ := y
  cases h
  cases h'
  rfl

/-- **The relation**: a machine value stands for the theory's value `up` gives. -/
def rel : Rel M base where
  val t x y := up t x = some y
  world := Eq
  st _ := Eq
  val_fun _ _ _ _ h h' := Option.some.inj (h.symm.trans h')
  unit := ⟨rfl, rfl⟩
  bool _ := ⟨rfl, rfl⟩
  bool_inv x _ h := by
    obtain ⟨_, h⟩ := h
    exact ⟨x, rfl, (Option.some.inj h).symm⟩
  int _ := ⟨rfl, rfl⟩
  int_inv x _ h := by
    obtain ⟨_, h⟩ := h
    exact ⟨x, rfl, (Option.some.inj h).symm⟩
  float _ := ⟨rfl, rfl⟩
  str _ _ h := ⟨rfl, h⟩
  ref t x y := by
    show some _ = some y ↔ _
    refine ⟨fun h => ?_, fun h => ?_⟩
    · cases h
      rfl
    · obtain ⟨r⟩ := y
      rw [refRaw_ext (x := (cast (M.at.refEq t) x).raw) (y := r) h]
      rfl
  fn ts u x y := by
    show some _ = some y ↔ _
    refine ⟨fun h => ?_, fun ⟨h, h'⟩ => ?_⟩
    · cases h
      exact ⟨rfl, rfl⟩
    · obtain ⟨r⟩ := y
      rw [fnRaw_ext (x := (M.at.fnOf x).raw) (y := r) h h']
      rfl

/-! ## The readings -/

/-- `strEq`'s shape. -/
abbrev strEqShape : Shape := { args := [M.str, M.str], ret := some M.bool }

/-- **The honest reading of `strEq`**: `a == b` at two strings that machine strings stand for; a
gap wherever an operand is `none`. -/
def strEqRead {St : Type} : Payload ([M.str, M.str].map base.I) →
    Shape.CTree base.I base.W strEqShape St
  | (some a, some b) => .ret (a == b)
  | _ => semanticGap "st.strEq: a string that no machine string stands for"

/-- A reading of `strEq` that is `false` wherever an operand is `none`. -/
def badStrEqRead {St : Type} : Payload ([M.str, M.str].map base.I) →
    Shape.CTree base.I base.W strEqShape St
  | (some a, some b) => .ret (a == b)
  | _ => .ret false

/-- `strEq`'s honest reading, as a rule. -/
def strEqOp {St : Type} : Op base.I base.W St :=
  ⟨strEqShape, .own (Fn.ofPayload [M.str, M.str] strEqRead)⟩

/-- The reading of `strEq` that is `false` at `none`, as a rule. -/
def badStrEq {St : Type} : Op base.I base.W St :=
  ⟨strEqShape, .own (Fn.ofPayload [M.str, M.str] badStrEqRead)⟩

/-- `assert`'s shape. -/
abbrev assertShape : Shape := { args := [M.bool], ret := some M.unit }

/-- `assert`'s reading: the machine's rule. -/
def assertOp {St : Type} : Op base.I base.W St :=
  ⟨assertShape, .own (Fn.ofPayload [M.bool] fun c => StrRules.assert c)⟩

/-- `jump`'s shape: one successor with no arguments. -/
abbrev jumpShape : Shape := ⟨[], none, none, [[]], []⟩

/-- `jump`'s reading: the machine's rule, a jump to the one successor.  A region's `ret` is such a
jump, so the theory declares it. -/
def jumpOp {St : Type} : Op base.I base.W St :=
  ⟨jumpShape, .own (BaseRules.jump ⟨fun _ => .exit (.here .nil)⟩)⟩

/-- A universal's shape: a Boolean of a region over the strings. -/
abbrev forallShape : Shape := { args := [], ret := some M.bool, regions := [([M.str], M.bool)] }

/-- **The reading of `forallStr`**: the strict universal of its region, over the whole string
carrier, `none` included. -/
def forallOp {St : Type} : Op base.I base.W St :=
  ⟨forallShape, .own (.vis (.inr (.quant ⟨0, by decide⟩ true)) .ret)⟩

/-! ## The machine's wrappers -/

/-- The machine's equality of two strings, at `strEq`'s shape. -/
def strEqFn (p : Payload ([M.str, M.str].map MI)) :
    Shape.Var MI strEqShape (Shape.Pure MI strEqShape) :=
  @BEq.beq String _ p.1 p.2

/-- The machine's wrapper of `strEq`: a pure rule, the machine's string equality. -/
theorem strEq_wrapper : wrapperAt M (pos StrTest.strEq.name) #[] =
    some ⟨strEqShape, .pure (Fn.ofPayload [M.str, M.str] strEqFn)⟩ := by
  dyn_kernel_rfl

/-- The machine's wrapper of `assert`: its rule. -/
theorem assert_wrapper : wrapperAt M (pos StrTest.assert.name) #[] =
    some ⟨assertShape, .sem (Fn.ofPayload [M.bool] fun c => StrRules.assert c)⟩ := by
  dyn_kernel_rfl

/-- The machine's wrapper of `jump`: its rule. -/
theorem jump_wrapper : wrapperAt M (pos Base.jump.name) #[] =
    some ⟨jumpShape, .sem (BaseRules.jump ⟨fun _ => .exit (.here .nil)⟩)⟩ := by
  dyn_kernel_rfl

/-- The machine's wrapper of `forallStr`: its rule, which gaps. -/
theorem forallStr_wrapper : wrapperAt M (pos StrTest.forallStr.name) #[] =
    some ⟨forallShape, .sem (semanticGap "st.forallStr: a logical formula does not execute")⟩ := by
  dyn_kernel_rfl

/-! ## Agreement -/

/-- The key of `strEq`. -/
abbrev strEqKey : Nat × Array Ty := (pos StrTest.strEq.name, #[])

/-- `strEq`'s reading by `k`, as a rule. -/
def strEqBy {St : Type} (k : Payload ([M.str, M.str].map base.I) →
    Shape.CTree base.I base.W strEqShape St) : Op base.I base.W St :=
  ⟨strEqShape, .own (Fn.ofPayload [M.str, M.str] k)⟩

/-- **A reading of `strEq` that is `a == b` at `some a, some b` agrees with the machine's from
related operands**: the theory's operands related to machine strings `a` and `b` are `some a` and
`some b`. -/
theorem strEq_related {k : Payload ([M.str, M.str].map base.I) →
      Shape.CTree base.I base.W strEqShape (base.St strEqKey)}
    (hk : ∀ a b : String, k (some a, some b) = .ret (a == b)) (vs : List (Dyn MI))
    (vs' : List (Dyn base.I)) (hvs : rel.dyns vs vs') :
    BeginAgree .strict rel.toValRel strEqKey
      (implBegin (s := strEqShape) (.pure (Fn.ofPayload [M.str, M.str] strEqFn)) vs)
      ((strEqBy k).begin vs') := by
  refine Eq.mpr (congr (congrArg (BeginAgree .strict rel.toValRel strEqKey)
    (implBegin_pure_ofPayload (I := MI) (W := M.at.W) (S := M.at.St strEqKey)
      (args := [M.str, M.str]) (ret := some M.bool) strEqFn vs))
    (Op.begin_ofPayload (Γ := base) (args := [M.str, M.str]) (ret := some M.bool) k vs')) ?_
  rcases payload?_rel rel.toValRel (ts := [M.str, M.str]) hvs with ⟨hp, hp'⟩ | ⟨p, p', hp, hp', hr⟩
  · rw [hp, hp']
    trivial
  · rw [hp, hp']
    obtain ⟨a, b⟩ := p
    obtain ⟨y, z⟩ := p'
    obtain ⟨⟨_, hy⟩, ⟨_, hz⟩, -⟩ := hr
    obtain rfl : y = some a := (Option.some.inj hy).symm
    obtain rfl : z = some b := (Option.some.inj hz).symm
    refine ⟨?_, fun x _ _ => nomatch x⟩
    rw [hk]
    exact .ret rfl

/-- **The honest reading of `strEq` agrees with the machine's strictly**: from related operands,
both give `a == b`.  Operands that no machine operands are related to form no payload, or have
an operand `none`, where the reading gaps. -/
theorem strEq_agree : RuleKeyAgree .strict rel strEqKey.1 strEqKey.2 strEqOp := by
  refine ⟨_, strEq_wrapper, strEq_related (k := strEqRead) fun _ _ => rfl, fun vs' hv t a hb => ?_⟩
  obtain ⟨⟨y, z⟩, hp', hb⟩ := Option.map_eq_some_iff.mp
    ((Op.begin_ofPayload (Γ := base) (St := base.St strEqKey) (args := [M.str, M.str])
      (ret := some M.bool) strEqRead vs').symm.trans hb)
  cases hb
  match y, z, hp' with
  | some a, some b, hp' =>
    refine absurd ?_ (hv (dynsOf [M.str, M.str] ((a, b) : String × String)))
    rw [← dynsOf_of_payload? _ vs' _ hp']
    exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, trivial⟩
  | none, _, _ => exact ⟨_, rfl, rfl⟩
  | some _, none, _ => exact ⟨_, rfl, rfl⟩

/-- The key of `assert`. -/
abbrev assertKey : Nat × Array Ty := (pos StrTest.assert.name, #[])

/-- **`assert`'s reading agrees with the machine's strictly**: it is the machine's rule, and every
Boolean of the theory is a machine Boolean. -/
theorem assert_agree : RuleKeyAgree .strict rel assertKey.1 assertKey.2 assertOp := by
  refine ⟨_, assert_wrapper, fun vs vs' hvs => ?_, fun vs' hv t a hb => ?_⟩
  · refine Eq.mpr (congr (congrArg (BeginAgree .strict rel.toValRel assertKey)
      (implBegin_sem_ofPayload (I := MI) (W := M.at.W) (S := M.at.St assertKey)
        (args := [M.bool]) (ret := some M.unit) (fun c => StrRules.assert c) vs))
      (Op.begin_ofPayload (Γ := base) (args := [M.bool]) (ret := some M.unit) _ vs')) ?_
    rcases payload?_rel rel.toValRel (ts := [M.bool]) hvs with ⟨hp, hp'⟩ | ⟨c, c', hp, hp', hr⟩
    · rw [hp, hp']
      trivial
    · rw [hp, hp']
      obtain ⟨⟨_, hc⟩, -⟩ := hr
      obtain rfl : c' = c := (Option.some.inj hc).symm
      refine ⟨?_, fun x _ _ => nomatch x⟩
      cases c'
      · exact .fail (by decide) rfl
      · exact .ret rfl
  · obtain ⟨c, hp', -⟩ := Option.map_eq_some_iff.mp
      ((Op.begin_ofPayload (Γ := base) (St := base.St assertKey) (args := [M.bool])
        (ret := some M.unit) (fun c => StrRules.assert c) vs').symm.trans hb)
    refine absurd ?_ (hv (dynsOf [M.bool] (c : Bool)))
    rw [← dynsOf_of_payload? _ vs' _ hp']
    exact ⟨⟨rfl, rfl⟩, trivial⟩

/-- The key of `jump`. -/
abbrev jumpKey : Nat × Array Ty := (pos Base.jump.name, #[])

/-- **`jump`'s reading agrees with the machine's strictly**: both jump to the successor, with no
payload. -/
theorem jump_agree : RuleKeyAgree .strict rel jumpKey.1 jumpKey.2 jumpOp := by
  refine ⟨_, jump_wrapper, fun vs vs' hvs => ?_, fun vs' hv t a hb => ?_⟩
  · match vs, vs', hvs with
    | [], [], _ => exact ⟨.exit trivial, fun x _ _ => nomatch x⟩
    | _ :: _, _ :: _, _ => trivial
  · match vs', hv, hb with
    | [], hv, _ => exact absurd trivial (hv [])
    | _ :: _, _, hb => cases hb

/-- The key of `forallStr`. -/
abbrev forallKey : Nat × Array Ty := (pos StrTest.forallStr.name, #[])

/-- **`forallStr`'s reading agrees with the machine's laxly**: the machine gaps, and the
universal can't stop the run. -/
theorem forall_agree : RuleKeyAgree .lax rel forallKey.1 forallKey.2 forallOp := by
  refine ⟨_, forallStr_wrapper, fun vs vs' hvs => ?_, fun vs' hv t a hb => ?_⟩
  · match vs, vs', hvs with
    | [], [], _ => exact ⟨.gap rfl (.logical fun _ => .ret _), fun x _ _ => nomatch x⟩
    | _ :: _, _ :: _, _ => trivial
  · match vs', hv, hb with
    | [], hv, _ => exact absurd trivial (hv [])
    | _ :: _, _, hb => cases hb

/-! ## The theory -/

/-- A declaration at no type argument. -/
def plain {X : Type} (ts : Array Ty) (d : X) : Option X := if ts = #[] then some d else none

/-- **What the theory declares at each key**: `jump`, `strEq` and `assert` as rules, `forallStr`
as a logical reading, and nothing else. -/
def decl (key : Nat × Array Ty) : Option (ContractSem.Decl base.I base.W (base.St key)) :=
  if key.1 = pos Base.jump.name then plain key.2 (.rule jumpOp)
  else if key.1 = pos StrTest.strEq.name then plain key.2 (.rule strEqOp)
  else if key.1 = pos StrTest.assert.name then plain key.2 (.rule assertOp)
  else if key.1 = pos StrTest.forallStr.name then plain key.2 (.logical forallOp)
  else none

/-- A declaration at no type argument is the declaration, at no type argument. -/
theorem plain_eq {X : Type} {ts : Array Ty} {x y : X} (h : plain ts x = some y) :
    ts = #[] ∧ x = y := by
  unfold plain at h
  split at h
  · exact ⟨by assumption, Option.some.inj h⟩
  · cases h

/-- **The theory's declarations**: the rules of `jump`, `strEq` and `assert` and the logical
reading of `forallStr`, at no type argument. -/
theorem decl_cases {i : Nat} {ts : Array Ty} {d : ContractSem.Decl base.I base.W (base.St (i, ts))}
    (h : decl (i, ts) = some d) : ts = #[] ∧
      (i = pos Base.jump.name ∧ d = .rule jumpOp ∨ i = pos StrTest.strEq.name ∧ d = .rule strEqOp ∨
        i = pos StrTest.assert.name ∧ d = .rule assertOp ∨
        i = pos StrTest.forallStr.name ∧ d = .logical forallOp) := by
  simp only [decl] at h
  split at h
  · next hi => obtain ⟨hts, rfl⟩ := plain_eq h; exact ⟨hts, .inl ⟨hi, rfl⟩⟩
  split at h
  · next hi => obtain ⟨hts, rfl⟩ := plain_eq h; exact ⟨hts, .inr (.inl ⟨hi, rfl⟩)⟩
  split at h
  · next hi => obtain ⟨hts, rfl⟩ := plain_eq h; exact ⟨hts, .inr (.inr (.inl ⟨hi, rfl⟩))⟩
  split at h
  · next hi => obtain ⟨hts, rfl⟩ := plain_eq h; exact ⟨hts, .inr (.inr (.inr ⟨hi, rfl⟩))⟩
  · cases h

/-- The name of the operation at a position, from the table's lookup. -/
theorem name_eq {i : Nat} {h : i < M.ops.size} {n : Name} (hn : (M.ops[i]?).map (·.1) = some n) :
    M.ops[i].1 = n := by
  rw [Array.getElem?_eq_getElem h] at hn
  exact Option.some.inj hn

/-- Each operation's declaration fits its environment's mark: `forallStr` is logical, and the
others are rules. -/
theorem marks : ∀ i (h : i < M.ops.size) ts,
    ContractSem.Decl.fits (decl (i, ts)) (StrTest.env.markOf M.ops[i].1) = true := by
  intro i h ts
  cases hd : decl (i, ts) with
  | none => rfl
  | some d =>
    obtain ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := decl_cases hd
    · rw [name_eq (n := (Base.jump.ref (e := StrTest.env)).name) (by dyn_kernel_rfl),
        InsnRef.mark_eq]
      rfl
    · rw [name_eq (n := (StrTest.strEq.ref (e := StrTest.env)).name) (by dyn_kernel_rfl),
        InsnRef.mark_eq]
      rfl
    · rw [name_eq (n := (StrTest.assert.ref (e := StrTest.env)).name) (by dyn_kernel_rfl),
        InsnRef.mark_eq]
      rfl
    · rw [name_eq (n := (StrTest.forallStr.ref (e := StrTest.env)).name) (by dyn_kernel_rfl),
        InsnRef.mark_eq]
      rfl

/-- Each declaration has its operation's shape in the machine's table. -/
theorem shape_eq : ∀ i ts d, decl (i, ts) = some d → shapeAt M i ts = some d.shape := by
  intro i ts d h
  obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := decl_cases h
  · exact (by dyn_kernel_rfl : shapeAt M (pos Base.jump.name) #[] = some jumpShape)
  · exact (by dyn_kernel_rfl : shapeAt M (pos StrTest.strEq.name) #[] = some strEqShape)
  · exact (by dyn_kernel_rfl : shapeAt M (pos StrTest.assert.name) #[] = some assertShape)
  · exact (by dyn_kernel_rfl : shapeAt M (pos StrTest.forallStr.name) #[] = some forallShape)

/-- **`StrTest`'s theory**, whose string carrier has the surplus value `none`.  No head is
declared free of handles: the environment has no open or havoc operation. -/
def theory : Theory StrTest.env M where
  base := base
  base_op _ := rfl
  decl := decl
  rel := rel
  index_eq _ := rfl
  head_eq _ := rfl
  lits_eq := ⟨rfl, rfl, rfl, rfl, rfl⟩
  marks := marks
  shape_eq := shape_eq
  heads _ := false
  parts_free _ _ _ _ h := h.elim
  rule_agree i ts o h := by
    obtain ⟨rfl, ⟨rfl, ho⟩ | ⟨rfl, ho⟩ | ⟨rfl, ho⟩ | ⟨-, ho⟩⟩ := decl_cases h
    · cases ho; exact jump_agree
    · cases ho; exact strEq_agree
    · cases ho; exact assert_agree
    · cases ho
  logical_agree i ts o h := by
    obtain ⟨rfl, ⟨-, ho⟩ | ⟨-, ho⟩ | ⟨-, ho⟩ | ⟨rfl, ho⟩⟩ := decl_cases h
    · cases ho
    · cases ho
    · cases ho
    · cases ho; exact forall_agree
  open_agree i ts d h := by
    obtain ⟨-, ⟨-, ho⟩ | ⟨-, ho⟩ | ⟨-, ho⟩ | ⟨-, ho⟩⟩ := decl_cases h <;> cases ho
  havoc_agree i ts t h := by
    obtain ⟨-, ⟨-, ho⟩ | ⟨-, ho⟩ | ⟨-, ho⟩ | ⟨-, ho⟩⟩ := decl_cases h <;> cases ho

/-! ## A rule gives no result at a surplus value -/

/-- The operands `none, none`: two strings that no machine string stands for. -/
def noneOps : List (Dyn base.I) :=
  [⟨M.str, (none : Option String)⟩, ⟨M.str, (none : Option String)⟩]

/-- **No machine operands are related to `none, none`.** -/
theorem noneOps_unrelated : ∀ vs, ¬ rel.dyns vs noneOps
  | [], h => h
  | [_], ⟨_, h⟩ => h
  | _ :: _ :: _ :: _, ⟨_, _, h⟩ => h
  | [⟨_, _⟩, _], ⟨⟨w, h⟩, _⟩ => by
    cases w
    cases h

/-- The reading that is `false` at `none` returns `false` at `none, none`. -/
theorem badStrEq_begin : (badStrEq (St := base.St strEqKey)).begin noneOps =
    some (Sem.ret false, ContractSem.noAgain strEqShape) := rfl

/-- **The reading that is `false` at `none` agrees with the machine's from related operands**:
it is `a == b` wherever machine strings stand for its operands. -/
theorem badStrEq_related (vs : List (Dyn MI)) (vs' : List (Dyn base.I)) (hvs : rel.dyns vs vs') :
    BeginAgree .strict rel.toValRel strEqKey
      (implBegin (s := strEqShape) (.pure (Fn.ofPayload [M.str, M.str] strEqFn)) vs)
      ((badStrEq (St := base.St strEqKey)).begin vs') :=
  strEq_related (k := badStrEqRead) (fun _ _ => rfl) vs vs' hvs

/-- **A reading of `strEq` that is `false` at `none` is no rule of the theory**, although it agrees
with the machine's from related operands: no machine operands are related to `none, none`, so a
rule must stop unsupported there, but it returns `false`. -/
theorem badStrEq_not_rule : ¬ RuleKeyAgree .strict rel strEqKey.1 strEqKey.2 badStrEq := by
  rintro ⟨-, -, -, hun⟩
  obtain ⟨_, hf, -⟩ := hun noneOps noneOps_unrelated _ _ badStrEq_begin
  cases hf

/-- The honest reading gaps at `none, none`. -/
theorem strEq_begin_none : (strEqOp (St := base.St strEqKey)).begin noneOps =
    some (semanticGap "st.strEq: a string that no machine string stands for",
      ContractSem.noAgain strEqShape) := rfl

/-! ## A universal over the strings in a `requires` clause -/

/-- The environment of the test module. -/
abbrev E : Env Unit := StrTest.env

attribute [local simp] Base.String Base.Internal.String.toRaw_ty

/-- The type `String`. -/
def tyStr : TypeExpr E := lit Base.String (.app Base.String.name #[]) (by simp)

/-- The universal's body: `body(k) { c = strEq(k, k); ret c }`. -/
def selfEq : Region E Unit :=
  ⟨#[block "body" #[val 20 tyStr] #[
    app (val 21 tyBool) (StrTest.strEq.ref (e := E)) ⟨#[], rfl⟩ [20, 20]] 21]⟩

/-- The clause `clause() { b = forallStr(selfEq); ret b }`. -/
def clause : Region E Unit :=
  ⟨#[block "clause" #[] #[
    .apply () (val 10 tyBool) (StrTest.forallStr.ref (e := E)) ⟨#[], rfl⟩ #[] #[] #[selfEq]] 10]⟩

/-- `main() -> Int requires clause { z = 0; b = false; u = assert(b); ret z }`. -/
def mainFn : Func E Unit :=
  fn "main" tyInt (some (block "entry" #[] #[
    .const () (val 0 tyInt) (.int 0),
    .const () (val 1 tyBool) (.bool false),
    app (val 2 tyUnit) (StrTest.assert.ref (e := E)) ⟨#[], rfl⟩ [1]] 0))
    { requires := #[{ region := clause }] }

/-- The module with `main` alone. -/
def strMod : Module.Raw E Unit := { name := .str .base "str", info := (), funcs := #[mainFn] }

#guard checks strMod

/-- A declaration of the theory is never open. -/
theorem decl_not_open {key : Nat × Array Ty} {d : OpenDecl base.I} : decl key ≠ some (.open d) := by
  intro h
  obtain ⟨i, ts⟩ := key
  obtain ⟨-, ⟨-, ho⟩ | ⟨-, ho⟩ | ⟨-, ho⟩ | ⟨-, ho⟩⟩ := decl_cases h <;> cases ho

/-- **The theory's model**: it has no open point. -/
def model : theory.Model where
  val _ _ h := absurd h decl_not_open
  agrees _ _ h := absurd h decl_not_open

/-- The empty state. -/
def s₀ (m : theory.Model) : m.interp.S := { world := () }

/-- A model's interpretation reads its functions' signatures as the theory's. -/
theorem sig_eq (m : theory.Model) (f : Func E Unit) : m.interp.sig f = base.sig f := rfl

/-- `main`, called with no arguments from the state `s`. -/
def mainE (m : theory.Model) (s : m.interp.S) : Entry m.interp strMod :=
  ⟨inv 0 (by decide) M.int ((sig_eq m _).trans (by dyn_kernel_rfl)), s⟩

/-- **`main`'s body fails at its `assert`** in every model and from every state. -/
theorem main_fails : ∀ (m : theory.Model) (s : m.interp.S), (mainE m s).detN 10 =
    some (.ended (.failed [] (site "main" 2)
      (.fault (.failure "st.assert: false condition")))) := by
  kernel_rfl_forall

/-- What the clause sees: no values, and the state `s`. -/
def ctxOf {m : theory.Model} (s : m.interp.S) : ContractSem.Ctx (Dyn m.interp.I) m.interp.S :=
  ⟨fun _ => none, s, s, 0⟩

/-- Where the clause's run starts. -/
noncomputable def cStart (m : theory.Model) (s : m.interp.S) : Conf m.interp E Unit :=
  ((Conf.region? clause (ctxOf s) [] : Option (Conf m.interp E Unit))).getD (Conf.idle s)

/-- The clause's run starts at `cStart`. -/
theorem cStart_eq : ∀ (m : theory.Model) (s : m.interp.S),
    (Conf.region? clause (ctxOf s) [] : Option (Conf m.interp E Unit)) = some (cStart m s) := by
  kernel_rfl_forall

/-- The denotation that the clause's run reads its universal's body by. -/
noncomputable abbrev cD (m : theory.Model) : Den m.interp E Unit :=
  Region.nestedDen m.interp strMod clause

/-- The clause's run, one step in. -/
noncomputable def cAt (m : theory.Model) (s : m.interp.S) : Conf m.interp E Unit :=
  (cStart m s).after (cD m) (Root.spec : Root m.interp strMod) 1

/-- After one step, the clause's run is at `cAt`. -/
theorem cAt_eq : ∀ (m : theory.Model) (s : m.interp.S),
    (cStart m s).detN m.interp (cD m) (Root.spec : Root m.interp strMod) 1 =
      some (.running (cAt m s)) := by
  kernel_rfl_forall

/-- One step in, the clause asks for the strict universal of `selfEq` over the strings. -/
theorem cAt_quant : ∀ (m : theory.Model) (s : m.interp.S),
    (cAt m s).quant? = some (selfEq, true, .str) := by
  kernel_rfl_forall

/-- At a string `some a`, the body returns `a == a`. -/
theorem body_run_some : ∀ (m : theory.Model) (s : m.interp.S) (a : String),
    Region.detN m.interp strMod selfEq (cAt m s).binderCtx [⟨M.str, some a⟩] 10 =
      some (.ended (.done ⟨M.bool, a == a⟩ s)) := by
  kernel_rfl_forall

/-- At `none`, the body's run ends unsupported at `strEq`. -/
theorem body_run_none : ∀ (m : theory.Model) (s : m.interp.S),
    Region.detN m.interp strMod selfEq (cAt m s).binderCtx [⟨M.str, none⟩] 10 =
      some (.ended (.unsupported [] ⟨.base, [], ⟨lbl "body", 0⟩⟩ .declined)) := by
  kernel_rfl_forall

/-- The universal's body is nested in the clause. -/
theorem depth_lt : Region.depth selfEq < Region.depth clause := by decide

/-- At `some a`, the body has the value `a == a`. -/
theorem body_some (m : theory.Model) (s : m.interp.S) (a : String) :
    cD m selfEq (cAt m s).binderCtx [IndexSort.str.val m.interp (some a)] =
      .value ⟨M.bool, a == a⟩ := by
  simp only [cD, Region.nestedDen, depth_lt, ↓reduceDIte]
  exact Region.den_of_run (body_run_some m s a)

/-- At `none`, the body is unsupported. -/
theorem body_none (m : theory.Model) (s : m.interp.S) :
    cD m selfEq (cAt m s).binderCtx [IndexSort.str.val m.interp none] = .unsupported .declined := by
  simp only [cD, Region.nestedDen, depth_lt, ↓reduceDIte]
  exact Region.den_unsupported_of_run (body_run_none m s)

open Classical in
/-- **The universal is unsupported**: its body is unsupported at `none`, and a Boolean at every
other string. -/
theorem quant_unsupported (m : theory.Model) (s : m.interp.S) :
    quantVal m.interp true (fun x : IndexSort.str.Vals m.interp =>
      cD m selfEq (cAt m s).binderCtx [IndexSort.str.val m.interp x]) = .unsupported .declined := by
  have h1 : ¬ ∃ x : IndexSort.str.Vals m.interp, SpecVal.bool m.interp
      (cD m selfEq (cAt m s).binderCtx [IndexSort.str.val m.interp x]) =
        .unsupported .illTyped := by
    rintro ⟨x, hx⟩
    cases x with
    | none => rw [body_none] at hx; cases hx
    | some a =>
      rw [body_some, show SpecVal.bool m.interp (.value ⟨M.bool, a == a⟩) = .value (a == a) from
        SpecVal.bool_ofBool m.interp (a == a)] at hx
      cases hx
  have h2 : ∃ x : IndexSort.str.Vals m.interp, SpecVal.bool m.interp
      (cD m selfEq (cAt m s).binderCtx [IndexSort.str.val m.interp x]) = .unsupported .declined :=
    ⟨none, by rw [body_none]; rfl⟩
  unfold quantVal
  simp only [h1, h2, ↓reduceIte]

/-- **The clause is unsupported** in every model, from every state. -/
theorem clause_unsupported (m : theory.Model) (s : m.interp.S) :
    Region.den m.interp strMod clause (ctxOf s) [] = .unsupported .declined :=
  Region.den_unsupported_of_detN (cStart_eq m s) (Conf.detN_succ_of 1 (cAt_eq m s)
    (Conf.det_quant_unsupported (root := (Root.spec : Root m.interp strMod)) (D := cD m)
      (cAt_quant m s) (quant_unsupported m s)))

/-- What `main`'s contract sees: no values. -/
theorem vals_eq {m : theory.Model} (c : Invocation m.interp strMod) : c.vals = fun _ => none := by
  obtain ⟨idx, lt, params, ret, sig, args⟩ := c
  obtain rfl : idx = 0 := by simpa [strMod] using lt
  unfold Invocation.vals
  unfold bindParams
  split <;> rfl

/-- **The `requires` verdict of every call of `main` is unsupported.** -/
theorem preVerdict_eq {m : theory.Model} (c : Invocation m.interp strMod) (s : m.interp.S) :
    preVerdict m.interp (den m.interp strMod) c s = .unsupported .declined := by
  obtain ⟨idx, lt, params, ret, sig, args⟩ := c
  obtain rfl : idx = 0 := by simpa [strMod] using lt
  have hv := vals_eq ⟨0, lt, params, ret, sig, args⟩
  change Verdict.ofChecked m.interp [(0, Region.den m.interp strMod clause ⟨_, s, s, 0⟩ [])] = _
  rw [hv, show (⟨fun _ => none, s, s, 0⟩ : ContractSem.Ctx (Dyn m.interp.I) m.interp.S) = ctxOf s
    from rfl, clause_unsupported]
  rfl

/-- **`main`'s `requires` is decided at no entry**, in no model. -/
theorem not_reqDecided (m : theory.Model) (e : Entry m.interp strMod) :
    ¬ ReqDecided m.interp strMod e := by
  unfold ReqDecided
  rw [preVerdict_eq]
  exact id

/-- The empty state is sound. -/
theorem s₀_ok (m : theory.Model) : StateOK m.interp strMod (s₀ m) :=
  ⟨⟨0, fun _ _ => ⟨rfl, rfl⟩⟩, fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩

/-- **So the preconditions of the module are not decided** over the full family: `main` from the
empty state is a defined call with sound arguments. -/
theorem not_requiresDecided : ¬ theory.RequiresDecided strMod theory.full := fun h =>
  not_reqDecided model (mainE model (s₀ _))
    (h model trivial _ (by dyn_kernel_rfl) ⟨fun _ hx => (nomatch hx), s₀_ok model⟩)

/-- **So the module is not verified** over the full family, under every call law and head
invariants. -/
theorem not_moduleVerified (law : Law base strMod) (H : Heads) :
    ¬ theory.ModuleVerified strMod law H theory.full :=
  fun h => not_requiresDecided h.2.2.1

/-- `main`'s clauses have their modes: its `requires` clause is checked. -/
theorem clauseModes : ClauseModes strMod := by
  intro f hf
  obtain rfl : f = mainFn := by simpa [strMod] using hf
  exact ⟨by simp [mainFn, fn], by simp [mainFn, fn]⟩

/-- **Every other condition of the module verdict holds**: the theory refuses no operation of the
module, the clauses have their modes, the family has a member, and no obligation fails, because
no entry is admitted: `main`'s `requires` verdict is never `ok`.  Yet `main`'s body fails
(`main_fails`), so without the condition that preconditions are decided, the verdict would hide
that run. -/
theorem vacuous_rest (law : Law base strMod) (H : Heads) :
    theory.refuses strMod = false ∧ ClauseModes strMod ∧ (∃ m, theory.full m) ∧
      ∀ m, theory.full m → ∀ o, (Whole m.interp strMod (m.law law) H allRoots).owed o →
        (Whole m.interp strMod (m.law law) H allRoots).SafeAt o :=
  ⟨by dyn_kernel_rfl, clauseModes, ⟨model, trivial⟩, fun _ _ _ _ e he =>
    nomatch (preVerdict_eq e.call e.state).symm.trans he.2.2.pre⟩

/-! ## The clause about unrelated operands, under the identity relation -/

/-- **Under the identity relation, the clause of `RuleKeyAgree` about unrelated operands holds of
every rule**, in either mode: every list of operands is related to itself (`ValRel.id_dyns`), so
none is unrelated. -/
theorem Rel.payload_refl (md : Mode) {Γ : ContractSem.Interp} {St : Type} (o : Op Γ.I Γ.W St) :
    ∀ vs', (∀ vs, ¬ (ValRel.id Γ).dyns vs vs') → ∀ t a, o.begin vs' = some (t, a) → GapOK md t :=
  fun vs' hv => absurd (ValRel.id_dyns vs') (hv vs')

/-- **So it holds of every rule of `OpenTest`'s theory**, whose relation is the identity on the
machine's carriers. -/
theorem openTheory_unrelated (md : Mode) (key : Nat × Array Ty)
    (o : Op OpenTheory.base.I OpenTheory.base.W (OpenTheory.base.St key)) :
    ∀ vs', (∀ vs, ¬ OpenTheory.rel.dyns vs vs') → ∀ t a, o.begin vs' = some (t, a) → GapOK md t :=
  Rel.payload_refl md o

end

end OpenStr

end Strata.Dyn.ContractSemTest
