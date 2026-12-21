/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.ContractSem.Agree

set_option autoImplicit false

/-!
# Properties of agreement

* `End.ofFault_eq`: a fault ends a run as `FaultEnd.of` says.
* `Op.begin_machine`: a machine rule's reading begins with the machine's trees (`implBegin`),
  lifted.
* `TreeAgree.refl`: a machine tree and its lift (`CTree.ofMachine`) agree, in either mode, when the
  reading's carriers, world and rule states are the machine's, under the identity relation
  (`ValRel.id`).
* `TreeAgree.lax_of_strict`: a strict agreement is a lax one.
* `TreeAgree.gap_lax`, `gap_strict`, `not_gap_strict_ret`, `not_gap_lax_blocked`,
  `not_gap_lax_again`, `not_gap_lax_region`: a machine gap agrees laxly with a reading that can't
  stop the run, and strictly with one that stops unsupported; strictly with no value, and laxly
  with no block, no run of the operation again and no region.
* `TreeAgree.fixedOr`: an open rule (`fixedOr`) agrees laxly with any value that is related to its
  fixed result where it has one.
-/

namespace Strata.Dyn.ContractSem

open Exec

public section

/-! ## The machine's wrappers -/

/-- `wrapperAt`'s shape is `shapeAt`. -/
theorem wrapperAt_shape (M : Model) (i : Nat) (ts : Array Ty) :
    (wrapperAt M i ts).map (·.1) = shapeAt M i ts := by
  unfold wrapperAt shapeAt
  split
  · next h => simp only [h, Option.map_none]
  · next n o h =>
    simp only [h]
    split <;> rfl

/-! ## How a fault ends a run -/

/-- **A fault ends a run as `FaultEnd.of` says**: failed with the fault, blocked, or unsupported
as declined. -/
theorem End.ofFault_eq {R S : Type} (p : Site) (f : Fault) :
    (End.ofFault p f : End R S) = match FaultEnd.of f with
      | .failed => .failed [] p (.fault f)
      | .blocked => .blocked p
      | .unsupported => .unsupported [] p .declined := by
  cases f <;> rfl

/-! ## A machine rule's reading -/

section
variable {Γ : Interp} {St : Type}

/-- A pure machine rule's tree, lifted, is its reading's. -/
private theorem pureTree_eq (s : Shape) (v : s.Pure Γ.I) :
    pureTree (Γ := Γ) (W := Γ.W) (S := St) s v = CTree.ofMachine (pureTreeM s v) := by
  obtain ⟨as, var, ret, ps, rs⟩ := s
  cases ret <;> rfl

/-- **A machine rule's reading begins with the machine's trees** (`implBegin`), lifted. -/
theorem Op.begin_machine {s : Shape} (impl : Impl Exec.Run Γ.I Γ.W s St) (vs : List (Dyn Γ.I)) :
    Op.begin (Γ := Γ) ⟨s, .machine impl⟩ vs =
      (implBegin impl vs).map fun p => (CTree.ofMachine p.1, fun x => CTree.ofMachine (p.2 x)) := by
  cases impl with
  | pure f =>
    simp only [Op.begin, implBegin]
    cases Shape.app? s f vs <;> simp [Option.bind, pureTree_eq]
    · funext x; rfl
  | sem f =>
    simp only [Op.begin, implBegin]
    cases Shape.app? s f vs <;> simp [Option.bind]
    funext x; rfl
  | loop f again =>
    simp only [Op.begin, implBegin]
    cases Shape.app? s again vs <;> cases Shape.app? s f vs <;> simp [Option.bind]

end

/-! ## The identity relation -/

/-- The identity relation of `Γ`'s values, worlds and rule states with themselves. -/
@[expose] def ValRel.id (Γ : Interp) : ValRel Γ.I Γ.W Γ.St Γ := ⟨fun _ => Eq, Eq, fun _ => Eq⟩

namespace ValRel

variable {Γ : Interp}

/-- Under the identity relation, a value is related to itself. -/
private theorem id_dyn (v : Dyn Γ.I) : (ValRel.id Γ).dyn v v := ⟨rfl, rfl⟩

/-- Under the identity relation, related values are equal. -/
private theorem id_dyn_eq {v v' : Dyn Γ.I} (h : (ValRel.id Γ).dyn v v') : v = v' := by
  obtain ⟨t, x⟩ := v
  obtain ⟨t', x'⟩ := v'
  obtain ⟨ht, hx⟩ := h
  simp only at ht
  subst ht
  exact congrArg _ hx

/-- Under the identity relation, a list of values is related to itself. -/
private theorem id_dyns : (vs : List (Dyn Γ.I)) → (ValRel.id Γ).dyns vs vs
  | [] => trivial
  | v :: vs => ⟨id_dyn v, id_dyns vs⟩

/-- Under the identity relation, an exit is related to itself. -/
private theorem id_exit : {ps : List (List Ty)} → (e : Exit Γ.I ps) → (ValRel.id Γ).exit e e
  | _, .here p => id_dyns p.toList
  | _, .there e => id_exit e

/-- Under the identity relation, a rule's exit is related to itself. -/
private theorem id_out {ps : List (List Ty)} {S : Type} (o : Out Γ.I ps S) : (ValRel.id Γ).out Eq o o := by
  cases o with
  | exit e => exact id_exit e
  | again s => rfl

variable {rs : List (List Ty × Ty)}

/-- Under the identity relation, a request is related to itself. -/
private theorem id_req (q : MReq Γ.I rs) : (ValRel.id Γ).req q q := by
  cases q with
  | region slot args => exact ⟨rfl, id_dyns _⟩
  | call sig idx cap args => exact ⟨rfl, rfl, rfl, id_dyns _⟩
  | new t v => exact id_dyn _
  | get t l => exact ⟨rfl, rfl⟩
  | set t l v => exact ⟨rfl, id_dyn _⟩
  | modify t l f =>
    refine ⟨rfl, rfl, fun x y h => ?_⟩
    cases id_dyn_eq h
    exact id_dyn _
  | bind t v sig idx cap => exact ⟨id_dyn _, rfl, rfl, rfl⟩

/-- Under the identity relation, an answer is related to itself. -/
private theorem id_ans (q : MReq Γ.I rs) (a : q.Out Exec.Run) : (ValRel.id Γ).ans q q a a := by
  cases q with
  | region => exact id_dyn _
  | call => exact id_dyn _
  | new => rfl
  | get => exact id_dyn _
  | set => trivial
  | modify => trivial
  | bind => exact ⟨rfl, rfl⟩

/-- Under the identity relation, related answers are equal. -/
private theorem id_ans_eq {q : MReq Γ.I rs} {a a' : q.Out Exec.Run} (h : (ValRel.id Γ).ans q q a a') :
    a = a' := by
  cases q with
  | region => exact eq_of_heq (Sigma.mk.inj (id_dyn_eq h)).2
  | call => exact eq_of_heq (Sigma.mk.inj (id_dyn_eq h)).2
  | new =>
    obtain ⟨⟨l, _⟩⟩ := a
    obtain ⟨⟨l', _⟩⟩ := a'
    cases (h : l = l')
    rfl
  | get => exact eq_of_heq (Sigma.mk.inj (id_dyn_eq h)).2
  | set => rfl
  | modify => rfl
  | bind =>
    obtain ⟨⟨i, c, _⟩⟩ := a
    obtain ⟨⟨i', c', _⟩⟩ := a'
    obtain ⟨hi, hc⟩ := (h : i = i' ∧ c = c')
    cases hi; cases hc
    rfl

end ValRel

/-! ## Agreement -/

section
variable {I : Ty → Type} {W : Type} {St : Nat × Array Ty → Type} {Γ : Interp}
  {R : ValRel I W St Γ} {rs : List (List Ty × Ty)} {ps : List (List Ty)} {S S' X Y : Type}
  {rst : S → S' → Prop} {rr : X → Y → Prop}

/-- What a reading may do strictly where the machine gaps, it may do laxly. -/
private theorem GapOK.lax_of_strict {t : CTree Γ.I Γ.W rs ps S' Y} (h : GapOK .strict t) :
    GapOK .lax t := by
  obtain ⟨f, rfl, hf⟩ := h
  exact .fault (by rw [hf]; decide)

/-- **A strict agreement is a lax one.** -/
theorem TreeAgree.lax_of_strict {t : Tree I Exec.Run W rs ps S X}
    {c : CTree Γ.I Γ.W rs ps S' Y} (h : TreeAgree .strict R rst rr t c) :
    TreeAgree .lax R rst rr t c := by
  induction h with
  | gap hf hc => exact .gap hf hc.lax_of_strict
  | fail hf hf' => exact .fail hf hf'
  | ret h => exact .ret h
  | exit h => exact .exit h
  | choose _ ih => exact .choose ih
  | any pick hpick _ hgap ih => exact .any pick hpick ih fun y hy => (hgap y hy).lax_of_strict
  | eq _ ih => exact .eq ih
  | locs e he _ ih => exact .locs e he ih
  | vis hq _ hgap ih => exact .vis hq ih fun a' ha => (hgap a' ha).lax_of_strict
  | update hw _ hgap ih => exact .update hw ih fun w' hw' => (hgap w' hw').lax_of_strict

/-- **A machine gap agrees laxly with a reading that can't stop the run.** -/
theorem TreeAgree.gap_lax (msg : String) {c : CTree Γ.I Γ.W rs ps S' Y} (hc : LaxSafe c) :
    TreeAgree .lax R rst rr (semanticGap msg : Tree I Exec.Run W rs ps S X) c :=
  .gap rfl hc

/-- **A machine gap agrees strictly with a reading's gap.** -/
theorem TreeAgree.gap_strict (msg msg' : String) :
    TreeAgree .strict R rst rr (semanticGap msg : Tree I Exec.Run W rs ps S X)
      (semanticGap msg' : CTree Γ.I Γ.W rs ps S' Y) :=
  .gap rfl ⟨_, rfl, rfl⟩

/-- **A machine gap agrees strictly with no value**: a rule gives no value where the machine
gaps. -/
theorem TreeAgree.not_gap_strict_ret (msg : String) (b : Y) :
    ¬ TreeAgree .strict R rst rr (semanticGap msg : Tree I Exec.Run W rs ps S X)
      (.ret b : CTree Γ.I Γ.W rs ps S' Y) := by
  intro h
  cases h with
  | gap _ hc => obtain ⟨_, hc, _⟩ := hc; cases hc

/-- **A machine gap agrees laxly with no block**: a logical reading prunes no run where the
machine gaps. -/
theorem TreeAgree.not_gap_lax_blocked (msg msg' : String) :
    ¬ TreeAgree .lax R rst rr (semanticGap msg : Tree I Exec.Run W rs ps S X)
      (.stop (.fault (.blocked msg')) : CTree Γ.I Γ.W rs ps S' Y) := by
  intro h
  cases h with
  | gap _ hc => cases hc with | fault hf => exact hf rfl
  | fail hf _ => exact hf rfl

/-- **A machine gap agrees laxly with no run of the operation again**: a logical reading can't go
on where no rule state of the machine's stands for its own. -/
theorem TreeAgree.not_gap_lax_again (msg : String) (s' : S') :
    ¬ TreeAgree .lax R rst rr (semanticGap msg : Tree I Exec.Run W rs ps S X)
      (.stop (.jump (.again s')) : CTree Γ.I Γ.W rs ps S' Y) := by
  intro h
  cases h with
  | gap _ hc => cases hc

/-- **A machine gap agrees laxly with no region**: a logical reading runs no body of the module,
where an assumption of the module's could block the run. -/
theorem TreeAgree.not_gap_lax_region (msg : String) (slot : Fin rs.length)
    (args : Args Γ.I (rs.get slot).1) (k : Γ.I (rs.get slot).2 → CTree Γ.I Γ.W rs ps S' Y) :
    ¬ TreeAgree .lax R rst rr (semanticGap msg : Tree I Exec.Run W rs ps S X)
      (.vis (.inl (.region slot args)) k) := by
  intro h
  cases h with
  | gap _ hc => cases hc with | machine hq _ => cases hq

/-- **An open rule agrees laxly with a value** that is related to its fixed result where it has
one: where it has none, the machine gaps and the value is the reading's. -/
theorem TreeAgree.fixedOr {t : Ty} (x : Option (I t)) (y : Γ.I t)
    (h : ∀ v, x = some v → R.val t v y) :
    TreeAgree .lax R rst (R.val t) (Exec.fixedOr x : Tree I Exec.Run W rs ps S (I t))
      (.ret y : CTree Γ.I Γ.W rs ps S' (Γ.I t)) := by
  cases x with
  | none => exact .gap rfl (.ret y)
  | some v => exact .ret (h v rfl)

end

/-- **A machine tree and its lift agree** under the identity relation, in either mode: the
reading of a machine rule at the machine's own carriers is the machine's. -/
theorem TreeAgree.refl {Γ : Interp} (md : Mode) {rs : List (List Ty × Ty)} {ps : List (List Ty)}
    {S X : Type} (t : Tree Γ.I Exec.Run Γ.W rs ps S X) :
    TreeAgree md (ValRel.id Γ) Eq Eq t (CTree.ofMachine t) := by
  refine Sem.rec
    (motive_1 := fun t => TreeAgree md (ValRel.id Γ) Eq Eq t (CTree.ofMachine t))
    (motive_2 := fun p => TreeAgree md (ValRel.id Γ) Eq Eq p.2 (CTree.ofMachineAfter p).2 ∧
      (CTree.ofMachineAfter p).1 = p.1)
    (fun a => .ret rfl) (fun s => ?_) (fun _ ih => .choose ih)
    (fun q _ ih => .vis (ValRel.id_req q) (fun a a' h => by cases ValRel.id_ans_eq h; exact ih a)
      fun a' h => absurd (ValRel.id_ans q a') (h a'))
    (fun f ih => .update (fun w w' h => by cases h; exact (ih w).2.symm)
      (fun w w' h => by cases h; exact (ih w).1) fun w' h => absurd rfl (h w'))
    (fun _ _ ih => ⟨ih, rfl⟩) t
  cases s with
  | jump o => exact .exit (ValRel.id_out o)
  | fault f =>
    by_cases hf : FaultEnd.of f = .unsupported
    · refine .gap hf ?_
      cases md with
      | strict => exact ⟨f, rfl, hf⟩
      | lax => exact .fault (by rw [hf]; decide)
    · exact .fail hf rfl

end

end Strata.Dyn.ContractSem
