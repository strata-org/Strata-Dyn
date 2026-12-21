/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDynTest.ContractSem.OpenEnv
public import StrataDyn.ContractSem.ModelsProps
import StrataDyn.DSL
import all StrataDynTest.ContractSem.OpenEnv
import all StrataDyn.Base
import all StrataDyn.Env

set_option autoImplicit false

/-!
# A theory of `OpenTest`

`OpenTest`'s theory (`theory`), at the carriers of its machine table (`OpenSem.model`), so that
the relation with the machine's values is the identity:

* the parts of a value are its elements (a sequence's) or its payload (an `Except`'s), so a list
  holding a ref holds a handle;
* the heads whose values hold no handle are the primitives other than refs and closures;
* `div`, `f`, `g` and `openRefs` are open, with `div`'s fixed results where its divisor isn't
  `0`; `pick`, `pickPred`, `pickRefs` and `initial` are havocs; `forallI` and `forallT` have the
  logical readings of the strict and the tolerant universal over the integers; `eq` is a rule that
  answers by the `eq` request; `jump`, `branch`, `safeDiv`, `part` and `assert` are read by their
  machine rules; the theory declares no other operation, `forallGap` included, so an application
  of one ends unsupported;
* there are no locations, so every `writes` frame holds (`frame_holds`): a theory's location
  structure is trusted.
-/

namespace Strata.Dyn.ContractSemTest.OpenTheory

open Exec ContractSem

@[expose] public section

/-- `OpenTest`'s machine table. -/
abbrev M : Exec.Model := OpenSem.model

/-- The carriers. -/
abbrev I : Ty → Type := Ty.decode Run (OpenSem.H Run)

/-- The position of `OpenTest`'s operation `n` in the table, or one past the table. -/
def pos (n : Name) : Nat :=
  match M.index.find? n with
  | some (.impl i) => i
  | _ => M.ops.size

/-! ## The interpretation -/

/-- **The parts of a value**, one level down: a sequence's elements, an `Except`'s payload. -/
inductive Parts : (t : Ty) → I t → Dyn I → Prop where
  | elem {u : Ty} {xs : Array (I u)} {x : I u} : x ∈ xs.toList → Parts (.app 7 [u]) xs ⟨u, x⟩
  | error {e a : Ty} {x : I e} : Parts (.app 8 [e, a]) (Except.error x : Except (I e) (I a)) ⟨e, x⟩
  | ok {e a : Ty} {y : I a} : Parts (.app 8 [e, a]) (Except.ok y : Except (I e) (I a)) ⟨a, y⟩

/-- **The theory's interpretation**: the machine's carriers, world, names, heads and literals;
every cell where there is none is fresh; no locations; every world. -/
def base : ContractSem.Interp where
  H := OpenSem.H Run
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

/-- **Every frame holds under this theory**, whatever the states and the frame: no location is
live. -/
theorem frame_holds (s s' : base.S) (ls : base.Loc → Prop) : FrameHolds (Γ := base) s s' ls :=
  fun l => nomatch l

/-! ## The relation with the machine's values -/

/-- A ref is its location. -/
theorem ref_ext {α : Type} {x y : Ref Run α} (h : x.loc = y.loc) : x = y := by
  obtain ⟨⟨l, _⟩⟩ := x
  obtain ⟨⟨l', _⟩⟩ := y
  cases h
  rfl

/-- A closure is its function and its captures cell. -/
theorem fnRef_ext {as : List Type} {r : Type} {x y : FnRef Run as r} (h : x.idx = y.idx)
    (h' : x.captured = y.captured) : x = y := by
  obtain ⟨⟨i, c, _⟩⟩ := x
  obtain ⟨⟨i', c', _⟩⟩ := y
  cases h
  cases h'
  rfl

/-- A closure's raw value, after a cast of its parameter types, is the closure's. -/
theorem fnRef_cast_raw {as as' : List Type} {r : Type} (h : FnRef Run as r = FnRef Run as' r)
    (e : as = as') (g : FnRef Run as r) : (cast h g).raw = g.raw := by
  subst e
  rfl

/-- The machine's view of a closure of this table is the closure. -/
theorem fnOf_raw (ts : List Ty) (u : Ty) (x : I (Ty.fn ts u)) : (M.at.fnOf x).raw = FnRef.raw x :=
  fnRef_cast_raw _ (Ty.decodeList_eq_map Run (OpenSem.H Run) ts) x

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
  ref _ _ _ := ⟨fun h => h ▸ rfl, ref_ext⟩
  fn ts u x y := by
    show x = y ↔ _
    simp only [RunModel.fnOf, FnRef.idx, FnRef.captured]
    rw [show (cast (M.at.fnEq ts u) x).raw = FnRef.raw x from fnOf_raw ts u x]
    exact ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun ⟨h, h'⟩ => fnRef_ext h h'⟩

/-! ## The declarations -/

/-- `ot.Pred`'s tag, and that of a list of refs to integers. -/
def predTag : Ty := .app 10 []
def refsTag : Ty := .app 7 [Ty.ref M.int]

/-- `div`, fixed at a divisor other than `0`. -/
def divDecl : OpenDecl base.I := ⟨[M.int, M.int], M.int, fun p => OpenRules.divFixed p.1 p.2⟩

/-- `f`, `g` and `openRefs`, open everywhere. -/
def fDecl : OpenDecl base.I := ⟨[M.int], M.int, fun _ => none⟩
def gDecl : OpenDecl base.I := ⟨[M.str], M.int, fun _ => none⟩
def openRefsDecl : OpenDecl base.I := ⟨[refsTag], M.int, fun _ => none⟩

/-- A universal's shape: a Boolean of a region over the integers. -/
def forallShape : Shape := { args := [], ret := some M.bool, regions := [([M.int], M.bool)] }

/-- **The reading of a universal of its region**: strict (`forallI`) or tolerant (`forallT`). -/
def forallOp {St : Type} (strict : Bool) : Op base.I base.W St :=
  ⟨forallShape, .own (.vis (.inr (.quant ⟨0, by decide⟩ strict)) .ret)⟩

/-- `eq`'s shape. -/
abbrev eqShape : Shape := { args := [M.int, M.int], ret := some M.bool }

/-- **The reading of `eq`**: the equality of its operands, by the `eq` request. -/
def eqOp {St : Type} : Op base.I base.W St :=
  ⟨eqShape, .own (Fn.ofPayload [M.int, M.int] fun p => .vis (.inr (.eq M.int p.1 p.2)) fun b => .ret b)⟩

/-- A declaration at no type argument. -/
def plain {X : Type} (ts : Array Ty) (d : X) : Option X := if ts = #[] then some d else none

/-- The machine's own rule at a key, as a rule. -/
def machineRule (key : Nat × Array Ty) : Option (ContractSem.Decl base.I base.W (base.St key)) :=
  (wrapperAt M key.1 key.2).map fun w => .rule ⟨w.1, .machine w.2⟩

/-- The declarations of the logical operations and the rules, at each key. -/
def declOther (key : Nat × Array Ty) : Option (ContractSem.Decl base.I base.W (base.St key)) :=
  if key.1 = pos OpenTest.forallI.name then plain key.2 (.logical (forallOp true))
  else if key.1 = pos OpenTest.forallT.name then plain key.2 (.logical (forallOp false))
  else if key.1 = pos OpenTest.eq.name then plain key.2 (.rule eqOp)
  else if key.1 = pos Base.jump.name || key.1 = pos Base.branch.name ||
      key.1 = pos OpenTest.safeDiv.name || key.1 = pos OpenTest.part.name ||
      key.1 = pos OpenTest.assert.name then
    machineRule key
  else none

/-- The havocs' declarations at each key, then `declOther`'s. -/
def declHavoc (key : Nat × Array Ty) : Option (ContractSem.Decl base.I base.W (base.St key)) :=
  if key.1 = pos OpenTest.pick.name then plain key.2 (.havoc M.int)
  else if key.1 = pos OpenTest.pickPred.name then plain key.2 (.havoc predTag)
  else if key.1 = pos OpenTest.pickRefs.name then plain key.2 (.havoc refsTag)
  else if key.1 = pos OpenTest.initial.name then
    (match key.2.toList with
     | [t] => some (.havoc t)
     | _ => none)
  else declOther key

/-- **What the theory declares at each key**: the open operations' declarations, then
`declHavoc`'s. The chain is cut in three because `split` takes time exponential in the depth of
an `if` chain. -/
def decl (key : Nat × Array Ty) : Option (ContractSem.Decl base.I base.W (base.St key)) :=
  if key.1 = pos OpenTest.div.name then plain key.2 (.open divDecl)
  else if key.1 = pos OpenTest.f.name then plain key.2 (.open fDecl)
  else if key.1 = pos OpenTest.g.name then plain key.2 (.open gDecl)
  else if key.1 = pos OpenTest.openRefs.name then plain key.2 (.open openRefsDecl)
  else declHavoc key

/-- The heads whose values hold no handle: the primitives other than refs and closures. -/
def heads (h : Nat) : Bool := 2 ≤ h && h ≤ 10

/-! ## The theory -/

/-- The name of the operation at a position, from the table's lookup. -/
theorem name_eq {i : Nat} {h : i < M.ops.size} {n : Name} (hn : (M.ops[i]?).map (·.1) = some n) :
    M.ops[i].1 = n := by
  rw [Array.getElem?_eq_getElem h] at hn
  exact Option.some.inj hn

/-- A declaration fits the mark of the operation a reference names if it fits its signature's. -/
theorem fits_ref {St : Type} {isig : InsnSig OpenTest.env} (r : InsnRef OpenTest.env isig)
    {d : Option (ContractSem.Decl base.I base.W St)}
    (h : ContractSem.Decl.fits d isig.mark = true) :
    ContractSem.Decl.fits d (OpenTest.env.markOf r.name) = true := by
  rw [InsnRef.mark_eq]
  exact h

/-- A declaration at no type argument fits where the declaration does. -/
theorem fits_plain {St : Type} {ts : Array Ty} {d : ContractSem.Decl base.I base.W St}
    {m : ResultMark} (h : ContractSem.Decl.fits (some d) m = true) :
    ContractSem.Decl.fits (plain ts d) m = true := by
  unfold plain
  split
  · exact h
  · rfl

/-- The machine's own rule fits an unmarked operation. -/
theorem fits_machineRule (key : Nat × Array Ty) :
    ContractSem.Decl.fits (machineRule key) .none = true := by
  unfold machineRule
  cases wrapperAt M key.1 key.2 <;> rfl

/-- A declaration fits the mark of the operation at a position that `r` names if it fits `r`'s
signature's. -/
theorem fits_at {St : Type} {i : Nat} {h : i < M.ops.size} {isig : InsnSig OpenTest.env}
    (r : InsnRef OpenTest.env isig) (hn : (M.ops[i]?).map (·.1) = some r.name)
    {d : Option (ContractSem.Decl base.I base.W St)}
    (hd : ContractSem.Decl.fits d isig.mark = true) :
    ContractSem.Decl.fits d (OpenTest.env.markOf M.ops[i].1) = true := by
  rw [name_eq hn]
  exact fits_ref r hd

/-- **Each declaration fits its operation's mark**: an open declaration at an open operation, a
havoc at a havoc, and a rule or a logical reading at an unmarked one. -/
theorem marks : ∀ i (h : i < M.ops.size) ts,
    ContractSem.Decl.fits (decl (i, ts)) (OpenTest.env.markOf M.ops[i].1) = true := by
  intro i h ts
  simp only [decl]
  split
  · subst_vars; exact fits_at (OpenTest.div.ref (e := OpenTest.env)) (by dyn_kernel_rfl) (fits_plain rfl)
  split
  · subst_vars; exact fits_at (OpenTest.f.ref (e := OpenTest.env)) (by dyn_kernel_rfl) (fits_plain rfl)
  split
  · subst_vars; exact fits_at (OpenTest.g.ref (e := OpenTest.env)) (by dyn_kernel_rfl) (fits_plain rfl)
  split
  · subst_vars; exact fits_at (OpenTest.openRefs.ref (e := OpenTest.env)) (by dyn_kernel_rfl) (fits_plain rfl)
  simp only [declHavoc]
  split
  · subst_vars; exact fits_at (OpenTest.pick.ref (e := OpenTest.env)) (by dyn_kernel_rfl) (fits_plain rfl)
  split
  · subst_vars; exact fits_at (OpenTest.pickPred.ref (e := OpenTest.env)) (by dyn_kernel_rfl) (fits_plain rfl)
  split
  · subst_vars; exact fits_at (OpenTest.pickRefs.ref (e := OpenTest.env)) (by dyn_kernel_rfl) (fits_plain rfl)
  split
  · subst_vars; exact fits_at (OpenTest.initial.ref (e := OpenTest.env)) (by dyn_kernel_rfl) (by split <;> rfl)
  simp only [declOther]
  split
  · subst_vars; exact fits_at (OpenTest.forallI.ref (e := OpenTest.env)) (by dyn_kernel_rfl) (fits_plain rfl)
  split
  · subst_vars; exact fits_at (OpenTest.forallT.ref (e := OpenTest.env)) (by dyn_kernel_rfl) (fits_plain rfl)
  split
  · subst_vars; exact fits_at (OpenTest.eq.ref (e := OpenTest.env)) (by dyn_kernel_rfl) (fits_plain rfl)
  split
  · next hr =>
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hr
    rcases hr with (((hr | hr) | hr) | hr) | hr
    · subst_vars; exact fits_at (Base.jump.ref (e := OpenTest.env)) (by dyn_kernel_rfl) (fits_machineRule _)
    · subst_vars; exact fits_at (Base.branch.ref (e := OpenTest.env)) (by dyn_kernel_rfl) (fits_machineRule _)
    · subst_vars; exact fits_at (OpenTest.safeDiv.ref (e := OpenTest.env)) (by dyn_kernel_rfl) (fits_machineRule _)
    · subst_vars; exact fits_at (OpenTest.part.ref (e := OpenTest.env)) (by dyn_kernel_rfl) (fits_machineRule _)
    · subst_vars; exact fits_at (OpenTest.assert.ref (e := OpenTest.env)) (by dyn_kernel_rfl) (fits_machineRule _)
  · rfl

/-- A declaration at no type argument has the shape of the operation at no type argument. -/
theorem shape_plain {St : Type} {i : Nat} {ts : Array Ty} {x d : ContractSem.Decl base.I base.W St}
    (s : Shape) (h : plain ts x = some d) (hs : shapeAt M i #[] = some s)
    (hx : x.shape = s := by rfl) : shapeAt M i ts = some d.shape := by
  unfold plain at h
  split at h
  · subst_vars
    cases h
    exact hs
  · cases h

/-- The machine's own rule has the shape of its wrapper. -/
theorem shape_machineRule {key : Nat × Array Ty} {d : ContractSem.Decl base.I base.W (base.St key)}
    (h : machineRule key = some d) : shapeAt M key.1 key.2 = some d.shape := by
  unfold machineRule at h
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [← wrapperAt_shape, hw]
  rfl

/-- `initial`'s shape at every tag. -/
theorem shape_initial (t : Ty) : shapeAt M (pos OpenTest.initial.name) #[t] = some (havocShape t) :=
  rfl

/-- **Each declared key has the machine operation's shape** at its type arguments. -/
theorem shape_eq : ∀ i ts d, decl (i, ts) = some d → shapeAt M i ts = some d.shape := by
  intro i ts d h
  simp only [decl] at h
  split at h
  · subst_vars; exact shape_plain divDecl.shape h (by dyn_kernel_rfl)
  split at h
  · subst_vars; exact shape_plain fDecl.shape h (by dyn_kernel_rfl)
  split at h
  · subst_vars; exact shape_plain gDecl.shape h (by dyn_kernel_rfl)
  split at h
  · subst_vars; exact shape_plain openRefsDecl.shape h (by dyn_kernel_rfl)
  simp only [declHavoc] at h
  split at h
  · subst_vars; exact shape_plain (havocShape M.int) h (by dyn_kernel_rfl)
  split at h
  · subst_vars; exact shape_plain (havocShape predTag) h (by dyn_kernel_rfl)
  split at h
  · subst_vars; exact shape_plain (havocShape refsTag) h (by dyn_kernel_rfl)
  split at h
  · subst_vars
    split at h
    · next t ht =>
      cases h
      obtain ⟨l⟩ := ts
      cases ht
      exact shape_initial t
    · cases h
  simp only [declOther] at h
  split at h
  · subst_vars; exact shape_plain forallShape h (by dyn_kernel_rfl)
  split at h
  · subst_vars; exact shape_plain forallShape h (by dyn_kernel_rfl)
  split at h
  · subst_vars; exact shape_plain eqShape h (by dyn_kernel_rfl)
  split at h
  · exact shape_machineRule h
  · cases h

/-- **The parts of a value at a free tag are at free tags**: a sequence's elements and an
`Except`'s payload are at its argument tags. -/
theorem parts_free : ∀ t x w, Ty.freeBy heads t = true → base.parts t x w →
    Ty.freeBy heads w.1 = true := by
  intro t x w ht hp
  cases (hp : Parts t x w) <;>
    simp only [Ty.freeBy, Ty.freeByList, Bool.and_true, Bool.and_eq_true] at ht ⊢ <;> simp [ht]

/-- A declaration at no type argument is the declaration. -/
theorem plain_eq {X : Type} {ts : Array Ty} {x y : X} (h : plain ts x = some y) : x = y := by
  unfold plain at h
  split at h
  · exact Option.some.inj h
  · cases h

/-- **A rule of the theory is `eq`'s reading or the machine's own rule.** -/
theorem decl_rule {i : Nat} {ts : Array Ty} {o : Op base.I base.W (base.St (i, ts))}
    (h : decl (i, ts) = some (.rule o)) :
    i = pos OpenTest.eq.name ∧ ts = #[] ∧ o = eqOp ∨ machineRule (i, ts) = some (.rule o) := by
  simp only [decl] at h
  split at h
  · cases plain_eq h
  split at h
  · cases plain_eq h
  split at h
  · cases plain_eq h
  split at h
  · cases plain_eq h
  simp only [declHavoc] at h
  split at h
  · cases plain_eq h
  split at h
  · cases plain_eq h
  split at h
  · cases plain_eq h
  split at h
  · split at h <;> cases h
  simp only [declOther] at h
  split at h
  · cases plain_eq h
  split at h
  · cases plain_eq h
  split at h
  · next hi =>
    unfold plain at h
    split at h
    · next hts => cases h; exact .inl ⟨hi, hts, rfl⟩
    · cases h
  split at h
  · exact .inr h
  · cases h

/-- The machine's equality of two integers, at `eq`'s shape. -/
def eqFn (p : Payload ([M.int, M.int].map M.at.interp)) :
    Shape.Var M.at.interp eqShape (Shape.Pure M.at.interp eqShape) :=
  @BEq.beq Int _ p.1 p.2

/-- `eq`'s wrapper: the Boolean equality of its operands. -/
theorem eq_wrapper : wrapperAt M (pos OpenTest.eq.name) #[] =
    some ⟨eqShape, .pure (Fn.ofPayload [M.int, M.int] eqFn)⟩ := by
  dyn_kernel_rfl

/-- **`eq`'s reading agrees with the machine's strictly**: the request's answer is the truth of
the equality, which is the machine's Boolean equality of integers. -/
theorem eq_agree : RuleKeyAgree .strict rel (pos OpenTest.eq.name) #[] eqOp :=
  ⟨_, eq_wrapper, BeginAgree.id_operands_of (Γ := base) .strict _ eqOp _ fun vs => by
    refine Eq.mpr (congr (congrArg (BeginAgree .strict (ValRel.id base) (pos OpenTest.eq.name, #[]))
      (implBegin_pure_ofPayload (I := base.I) (W := base.W) (S := base.St (pos OpenTest.eq.name, #[]))
        (args := [M.int, M.int]) (ret := some M.bool) eqFn vs))
      (Op.begin_ofPayload (Γ := base) (args := [M.int, M.int]) (ret := some M.bool) _ vs)) ?_
    cases payload? [M.int, M.int] vs with
    | none => trivial
    | some p =>
      obtain ⟨x, y⟩ := p
      refine ⟨.eq (.ret ?_), fun z _ _ => nomatch z⟩
      change (@BEq.beq Int _ x y) = @decide (@Eq Int x y) (Classical.propDecidable _)
      by_cases hxy : @Eq Int x y
      · rw [@decide_eq_true _ (Classical.propDecidable _) hxy]
        exact beq_iff_eq.mpr hxy
      · rw [@decide_eq_false _ (Classical.propDecidable _) hxy]
        exact beq_false_of_ne hxy⟩

/-- **The rules agree with the machine's strictly**: `eq` by its request, and the others because
they are the machine's own rules. -/
theorem rule_agree : ∀ i ts o, decl (i, ts) = some (.rule o) → RuleKeyAgree .strict rel i ts o := by
  intro i ts o h
  rcases decl_rule h with ⟨rfl, rfl, rfl⟩ | h
  · exact eq_agree
  unfold machineRule at h
  obtain ⟨⟨s, impl⟩, hw, he⟩ := Option.map_eq_some_iff.mp h
  cases he
  exact ⟨impl, hw, BeginAgree.id_operands (Γ := base) .strict (i, ts) impl⟩

/-- **The logical readings are the universals'**: `forallI`'s strict one and `forallT`'s
tolerant one. -/
theorem decl_logical {i : Nat} {ts : Array Ty} {o : Op base.I base.W (base.St (i, ts))}
    (h : decl (i, ts) = some (.logical o)) :
    ts = #[] ∧ (i = pos OpenTest.forallI.name ∧ o = forallOp true ∨
      i = pos OpenTest.forallT.name ∧ o = forallOp false) := by
  simp only [decl] at h
  split at h
  · cases plain_eq h
  split at h
  · cases plain_eq h
  split at h
  · cases plain_eq h
  split at h
  · cases plain_eq h
  simp only [declHavoc] at h
  split at h
  · cases plain_eq h
  split at h
  · cases plain_eq h
  split at h
  · cases plain_eq h
  split at h
  · split at h <;> cases h
  simp only [declOther] at h
  split at h
  · next hi =>
    unfold plain at h
    split at h
    · next hts =>
      cases h
      exact ⟨hts, .inl ⟨hi, rfl⟩⟩
    · cases h
  split at h
  · next hi =>
    unfold plain at h
    split at h
    · next hts =>
      cases h
      exact ⟨hts, .inr ⟨hi, rfl⟩⟩
    · cases h
  split at h
  · cases plain_eq h
  split at h
  · unfold machineRule at h
    obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.mp h
    cases he
  · cases h

/-- `forallI`'s wrapper: a gap. -/
theorem forallI_wrapper : wrapperAt M (pos OpenTest.forallI.name) #[] =
    some ⟨forallShape, .sem (semanticGap "ot.forallI: a logical formula does not execute")⟩ := by
  dyn_kernel_rfl
/-- `forallT`'s wrapper: a gap. -/
theorem forallT_wrapper : wrapperAt M (pos OpenTest.forallT.name) #[] =
    some ⟨forallShape, .sem (semanticGap "ot.forallT: a logical formula does not execute")⟩ := by
  dyn_kernel_rfl

/-- **A universal's reading agrees laxly with a wrapper that gaps**, at a key with no machine
state. -/
theorem forall_of_gap {i : Nat} (strict : Bool) (msg : String)
    (hw : wrapperAt M i #[] = some ⟨forallShape, .sem (semanticGap msg)⟩)
    (hst : base.St (i, #[]) → False) :
    RuleKeyAgree .lax rel i #[] (forallOp strict) := by
  refine ⟨_, hw, BeginAgree.id_operands_of (Γ := base) .lax _ (forallOp strict) _ ?_⟩
  intro vs
  cases vs with
  | nil =>
    exact ⟨.gap rfl (.logical fun _ => .ret _), fun x _ _ => (hst x).elim⟩
  | cons => trivial

/-- **The universals' readings agree with the machine's laxly**: their wrappers gap. -/
theorem logical_agree : ∀ i ts o, decl (i, ts) = some (.logical o) →
    RuleKeyAgree .lax rel i ts o := by
  intro i ts o h
  obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := decl_logical h
  · exact forall_of_gap true _ forallI_wrapper fun x => nomatch x
  · exact forall_of_gap false _ forallT_wrapper fun x => nomatch x

/-- **The open declarations**: `div`, `f`, `g` and `openRefs`, at no type argument. -/
theorem decl_open {i : Nat} {ts : Array Ty} {d : OpenDecl base.I}
    (h : decl (i, ts) = some (.open d)) : ts = #[] ∧
      (i = pos OpenTest.div.name ∧ d = divDecl ∨ i = pos OpenTest.f.name ∧ d = fDecl ∨
        i = pos OpenTest.g.name ∧ d = gDecl ∨ i = pos OpenTest.openRefs.name ∧ d = openRefsDecl) := by
  have hp {x : OpenDecl base.I}
      (hx : plain ts (ContractSem.Decl.open (W := base.W) (St := base.St (i, ts)) x) =
        some (.open d)) : ts = #[] ∧ x = d := by
    unfold plain at hx
    split at hx
    · next hts => cases hx; exact ⟨hts, rfl⟩
    · cases hx
  simp only [decl] at h
  split at h
  · next hi => obtain ⟨hts, rfl⟩ := hp h; exact ⟨hts, .inl ⟨hi, rfl⟩⟩
  split at h
  · next hi => obtain ⟨hts, rfl⟩ := hp h; exact ⟨hts, .inr (.inl ⟨hi, rfl⟩)⟩
  split at h
  · next hi => obtain ⟨hts, rfl⟩ := hp h; exact ⟨hts, .inr (.inr (.inl ⟨hi, rfl⟩))⟩
  split at h
  · next hi => obtain ⟨hts, rfl⟩ := hp h; exact ⟨hts, .inr (.inr (.inr ⟨hi, rfl⟩))⟩
  simp only [declHavoc] at h
  split at h
  · cases plain_eq h
  split at h
  · cases plain_eq h
  split at h
  · cases plain_eq h
  split at h
  · split at h <;> cases h
  simp only [declOther] at h
  split at h
  · cases plain_eq h
  split at h
  · cases plain_eq h
  split at h
  · cases plain_eq h
  split at h
  · unfold machineRule at h
    obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.mp h
    cases he
  · cases h

/-- **An open declaration agrees with a wrapper that gives its fixed results and gaps where it is
open**, at a key whose rule keeps no state. -/
theorem open_of_wrapper {i : Nat} (d : OpenDecl base.I)
    (hw : wrapperAt M i #[] = some ⟨d.shape, .sem (Fn.ofPayload d.args fun p => fixedOr (d.fixed p))⟩)
    (hst : M.at.St (i, #[]) → False) : OpenKeyAgree rel i #[] d := by
  refine ⟨_, hw, hst, fun vs p hvs => ?_, fun p y hy => ?_,
    fun _ _ _ h h' => (ValRel.id_dyns_eq h).trans (ValRel.id_dyns_eq h').symm⟩
  · cases ValRel.id_dyns_eq hvs
    refine ⟨_, _, implBegin_ofPayload _ p, ?_⟩
    cases d.fixed p with
    | none => exact ⟨_, rfl, rfl⟩
    | some y => exact ⟨y, rfl, rfl⟩
  · have ha := implBegin_ofPayload (W := M.at.W) (S := M.at.St (i, #[])) (ret := some d.ret)
      (fun p => fixedOr (d.fixed p)) p
    rw [hy] at ha
    exact ⟨dynsOf d.args p, y, _, ValRel.id_dyns _, ha, rfl⟩

/-- `div`'s wrapper: `fixedOr` of its results where the divisor isn't `0`. -/
theorem div_wrapper : wrapperAt M (pos OpenTest.div.name) #[] =
    some ⟨divDecl.shape, .sem (Fn.ofPayload divDecl.args fun p => fixedOr (divDecl.fixed p))⟩ := by
  dyn_kernel_rfl
/-- `f`'s wrapper: `fixedOr` of no fixed result, so a gap at every operand. -/
theorem f_wrapper : wrapperAt M (pos OpenTest.f.name) #[] =
    some ⟨fDecl.shape, .sem (Fn.ofPayload fDecl.args fun p => fixedOr (fDecl.fixed p))⟩ := by
  dyn_kernel_rfl
/-- `g`'s wrapper: `fixedOr` of no fixed result, so a gap at every operand. -/
theorem g_wrapper : wrapperAt M (pos OpenTest.g.name) #[] =
    some ⟨gDecl.shape, .sem (Fn.ofPayload gDecl.args fun p => fixedOr (gDecl.fixed p))⟩ := by
  dyn_kernel_rfl

/-- **The open declarations agree with the machine's open rules**, at tags that hold no handle. -/
theorem open_agree : ∀ i ts d, decl (i, ts) = some (.open d) →
    (d.args.all (Ty.freeBy heads) && Ty.freeBy heads d.ret) = true → OpenKeyAgree rel i ts d := by
  intro i ts d h hfree
  obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := decl_open h
  · exact open_of_wrapper _ div_wrapper nofun
  · exact open_of_wrapper _ f_wrapper nofun
  · exact open_of_wrapper _ g_wrapper nofun
  · exact absurd hfree (by decide)

/-- **The havocs**: `pick`, `pickPred` and `pickRefs` at no type argument, and `initial` at one. -/
theorem decl_havoc {i : Nat} {ts : Array Ty} {t : Ty} (h : decl (i, ts) = some (.havoc t)) :
    ts = #[] ∧ (i = pos OpenTest.pick.name ∧ t = M.int ∨ i = pos OpenTest.pickPred.name ∧
      t = predTag ∨ i = pos OpenTest.pickRefs.name ∧ t = refsTag) ∨
    i = pos OpenTest.initial.name ∧ ts = #[t] := by
  have hp {u : Ty}
      (hx : plain ts (ContractSem.Decl.havoc (I := base.I) (W := base.W) (St := base.St (i, ts)) u) =
        some (.havoc t)) : ts = #[] ∧ u = t := by
    unfold plain at hx
    split at hx
    · next hts => cases hx; exact ⟨hts, rfl⟩
    · cases hx
  simp only [decl] at h
  split at h
  · cases plain_eq h
  split at h
  · cases plain_eq h
  split at h
  · cases plain_eq h
  split at h
  · cases plain_eq h
  simp only [declHavoc] at h
  split at h
  · next hi => obtain ⟨hts, rfl⟩ := hp h; exact .inl ⟨hts, .inl ⟨hi, rfl⟩⟩
  split at h
  · next hi => obtain ⟨hts, rfl⟩ := hp h; exact .inl ⟨hts, .inr (.inl ⟨hi, rfl⟩)⟩
  split at h
  · next hi => obtain ⟨hts, rfl⟩ := hp h; exact .inl ⟨hts, .inr (.inr ⟨hi, rfl⟩)⟩
  split at h
  · next hi =>
    split at h
    · next u hu =>
      cases h
      obtain ⟨l⟩ := ts
      cases hu
      exact .inr ⟨hi, rfl⟩
    · cases h
  simp only [declOther] at h
  split at h
  · cases plain_eq h
  split at h
  · cases plain_eq h
  split at h
  · cases plain_eq h
  split at h
  · unfold machineRule at h
    obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.mp h
    cases he
  · cases h

/-- **A havoc agrees laxly with a wrapper that gaps**: where the machine can't choose a value,
the reading's choice of any value can't stop the run. -/
theorem havoc_of_gap {i : Nat} {ts : Array Ty} {t : Ty} (msg : String)
    (hw : wrapperAt M i ts = some ⟨havocShape t, .sem (semanticGap msg)⟩) :
    RuleKeyAgree .lax rel i ts (havocOp t) :=
  ⟨_, hw, BeginAgree.id_operands_of (Γ := base) .lax _ (havocOp t) _ fun vs => by
    cases vs with
    | nil => exact ⟨.gap rfl (.logical fun _ => .ret _), fun _ _ _ => .fail nofun rfl⟩
    | cons => trivial⟩

/-- `pick`'s wrapper: the machine's choice of an integer. -/
theorem pick_wrapper : wrapperAt M (pos OpenTest.pick.name) #[] =
    some ⟨havocShape M.int, .sem chooseInt⟩ := by
  dyn_kernel_rfl
/-- `pickPred`'s wrapper: a gap, since the machine chooses no predicate. -/
theorem pickPred_wrapper : wrapperAt M (pos OpenTest.pickPred.name) #[] =
    some ⟨havocShape predTag, .sem (semanticGap "ot.pickPred: the machine chooses no predicate")⟩ := by
  dyn_kernel_rfl
/-- `initial`'s wrapper at every tag `t`: a gap, since the machine chooses no value of a type. -/
theorem initial_wrapper (t : Ty) : wrapperAt M (pos OpenTest.initial.name) #[t] =
    some ⟨havocShape t, .sem (semanticGap "ot.initial: the machine chooses no value of a type")⟩ :=
  rfl

/-- **`pick`'s havoc agrees with the machine's choice of an integer**: each machine choice is a
value of the reading's, which holds no handle, and any other value returns. -/
theorem pick_agree : RuleKeyAgree .lax rel (pos OpenTest.pick.name) #[] (havocOp M.int) :=
  ⟨_, pick_wrapper, BeginAgree.id_operands_of (Γ := base) .lax _ (havocOp M.int) _ fun vs => by
    cases vs with
    | nil =>
      exact ⟨.any (fun n => (intOfNat n : Int))
          (fun _ s => NoHandle.of_free parts_free s _ rfl) (fun _ => .ret rfl) fun _ _ => .ret _,
        fun _ _ _ => .fail nofun rfl⟩
    | cons => trivial⟩

/-- **The havocs' `any` requests agree with the machine's choices laxly**, at tags that hold no
handle: `pick` chooses as the machine does, and the others' wrappers gap. -/
theorem havoc_agree : ∀ i ts t, decl (i, ts) = some (.havoc t) → Ty.freeBy heads t = true →
    RuleKeyAgree .lax rel i ts (havocOp t) := by
  intro i ts t h hfree
  rcases decl_havoc h with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, rfl⟩
  · exact pick_agree
  · exact havoc_of_gap _ pickPred_wrapper
  · exact absurd hfree (by decide)
  · exact havoc_of_gap _ (initial_wrapper t)

/-- **`OpenTest`'s theory.** -/
def theory : Theory OpenTest.env M where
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
  open_agree := open_agree
  havoc_agree := havoc_agree

end

end Strata.Dyn.ContractSemTest.OpenTheory
