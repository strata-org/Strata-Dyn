/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.ContractSem.AgreeProps
public import StrataDynTest.ContractSem.OpenEnv
-- `#guard` reads the model's wrappers as compiled code.
meta import StrataDyn.ContractSem.AgreeProps
meta import StrataDynTest.ContractSem.OpenEnv

set_option autoImplicit false

/-!
# Agreement of machine rules and readings

* how each fault ends a run (`FaultEnd.of`);
* `OpenTest`'s wrappers (`wrapperAt`): their shapes (`shapeAt`), and the trees they begin with
  (`implBegin`): `div` returns its fixed result, and stops with a gap where it is open;
* agreement with an open rule and with a gap, at any interpretation: a value agrees laxly with an
  open result, never strictly with a gap;
* what a logical reading may do where the machine gaps: ask for a cell, but not call a closure;
  and that a reading may not block at an `any` value or a world that no machine choice or world
  stands for.
-/

namespace Strata.Dyn.ContractSemTest.AgreeTest

open Strata.Dyn.Exec Strata.Dyn.ContractSem

/-! ## Faults -/

#guard [Fault.gap "g", .failure "f", .blocked "b", .badCall .base, .badCell 0, .outOfFuel,
    .missingRules #[], .invalid "i", .noFunction .base].map FaultEnd.of ==
  [.unsupported, .failed, .blocked, .failed, .failed, .unsupported, .unsupported, .unsupported,
    .unsupported]

/-! ## The machine's wrappers -/

-- The helpers that read the model's table are public and exposed: the compiler infers their
-- types from the table's definitions, and in a module it must infer the same type that other
-- modules would.
@[expose] public section

/-- `OpenTest`'s machine model. -/
abbrev M := OpenSem.model

/-- The number of operations in the table. -/
def opCount : Nat := M.ops.size

/-- The position of `OpenTest`'s operation `n` in the table, or a position past the table if
`n` isn't one of its operations. -/
def pos (n : Name) : Nat :=
  match M.index.find? n with
  | some (.impl i) => i
  | _ => opCount

/-- What `div`'s wrapper begins with on `a` and `b`: its result, or its gap's message. -/
def divBegins (a b : Int) : String :=
  match wrapperAt M (pos OpenTest.div.name) #[] with
  | some ⟨_, impl⟩ =>
    match implBegin impl [M.arg a Exec.Run, M.arg b Exec.Run] with
    | some (.ret v, _) => s!"returns {repr (M.read? (.ok (Res.dyn _ v)) Int)}"
    | some (.stop (.fault (.gap msg)), _) => s!"gap: {msg}"
    | some _ => "another tree"
    | none => "no tree"
  | none => "no wrapper"

end

-- Each wrapper has its declaration's shape; no wrapper at a type argument it doesn't take.
#guard shapeAt M (pos OpenTest.div.name) #[] ==
  some { args := [M.int, M.int], ret := some M.int }
#guard shapeAt M (pos OpenTest.f.name) #[] ==
  some { args := [M.int], ret := some M.int }
#guard shapeAt M (pos OpenTest.pick.name) #[] ==
  some { args := [], ret := some M.int }
#guard (shapeAt M (pos OpenTest.div.name) #[M.int]).isNone
#guard (shapeAt M opCount #[]).isNone

#guard divBegins 6 3 == "returns some 2"
#guard divBegins 5 0 == "gap: an open result"

/-! ## Agreement at any interpretation -/

section
variable {Γ : ContractSem.Interp} {rs : List (List Ty × Ty)} {ps : List (List Ty)} {S : Type}

/-- An open result agrees laxly with any value where it is open, and with its fixed result. -/
example (y : Γ.I Γ.int) :
    TreeAgree .lax (ValRel.id Γ) (Eq : S → S → Prop) ((ValRel.id Γ).val Γ.int)
      (fixedOr none : Tree Γ.I Exec.Run Γ.W rs ps S (Γ.I Γ.int)) (.ret y) ∧
    TreeAgree .lax (ValRel.id Γ) (Eq : S → S → Prop) ((ValRel.id Γ).val Γ.int)
      (fixedOr (some y) : Tree Γ.I Exec.Run Γ.W rs ps S (Γ.I Γ.int)) (.ret y) :=
  ⟨.fixedOr none y (by simp), .fixedOr (some y) y fun _ h => (Option.some.inj h).symm⟩

/-- A rule that returns a value where the machine gaps does not agree strictly. -/
example (y : Γ.I Γ.int) :
    ¬ TreeAgree .strict (ValRel.id Γ) (Eq : S → S → Prop) ((ValRel.id Γ).val Γ.int)
      (fixedOr none : Tree Γ.I Exec.Run Γ.W rs ps S (Γ.I Γ.int)) (.ret y) :=
  TreeAgree.not_gap_strict_ret _ y

/-! ## What a logical reading may do where the machine gaps -/

/-- A logical reading may ask for a cell where the machine gaps. -/
example {t : Ty} (l : Nat) :
    TreeAgree .lax (ValRel.id Γ) (Eq : S → S → Prop) (Eq : Unit → Unit → Prop)
      (semanticGap "g" : Tree Γ.I Exec.Run Γ.W rs ps S Unit)
      (.vis (.inl (.get t l)) fun _ => .ret ()) :=
  .gap_lax "g" (.machine rfl fun _ => .ret ())

/-- A logical reading may not call a closure where the machine gaps. -/
example (sig : List Ty × Ty) (idx cap : Nat) (args : Payload (sig.1.map Γ.I))
    (k : Γ.I sig.2 → CTree Γ.I Γ.W rs ps S Unit) :
    ¬ TreeAgree .lax (ValRel.id Γ) (Eq : S → S → Prop) (Eq : Unit → Unit → Prop)
      (semanticGap "g" : Tree Γ.I Exec.Run Γ.W rs ps S Unit)
      (.vis (.inl (.call sig idx cap args)) k) := by
  intro h
  cases h with
  | gap _ hc => cases hc with | machine hq _ => cases hq

/-- A reading that blocks at an `any` value that no machine choice stands for doesn't agree, even
laxly: here every machine choice returns, so no value of the reading's may block. -/
example {t : Ty} (y b : Γ.I t) :
    ¬ TreeAgree .lax (ValRel.id Γ) (Eq : S → S → Prop) (fun (_ : Unit) (_ : Γ.I t) => True)
      (.choose fun _ => .ret () : Tree Γ.I Exec.Run Γ.W rs ps S Unit)
      (.vis (.inr (.any t)) fun v =>
        @ite _ (v = y) (Classical.propDecidable _) (.stop (.fault (.blocked "b"))) (.ret b)) := by
  intro h
  cases h with
  | any pick _ hk hgap =>
    by_cases hy : ∃ n, pick n = y
    · obtain ⟨n, hn⟩ := hy
      have hkn := hk n
      rw [hn] at hkn
      dsimp only at hkn
      rw [ite_eq_left_of_eq_true _ _ (eq_self y)] at hkn
      cases hkn
    · have hgy := hgap y fun n hn => hy ⟨n, hn⟩
      dsimp only at hgy
      rw [ite_eq_left_of_eq_true _ _ (eq_self y)] at hgy
      cases hgy with | fault hf => exact hf rfl

/-- A reading that blocks at a world that no machine world stands for doesn't agree, even
laxly. -/
example (w' : Γ.W) :
    ¬ TreeAgree .lax { ValRel.id Γ with world := fun _ _ => False } (Eq : S → S → Prop)
      (Eq : Unit → Unit → Prop)
      (.update fun w => (w, .ret ()) : Tree Γ.I Exec.Run Γ.W rs ps S Unit)
      (.update fun w => (w, .stop (.fault (.blocked "b")))) := by
  intro h
  cases h with
  | update _ _ hgap =>
    cases hgap w' (fun _ h => h) with | fault hf => exact hf rfl

/-- A reading that returns at a world that no machine world stands for doesn't agree strictly:
there, a strict reading must stop unsupported. -/
example (w' : Γ.W) :
    ¬ TreeAgree .strict { ValRel.id Γ with world := fun _ _ => False } (Eq : S → S → Prop)
      (Eq : Unit → Unit → Prop)
      (.update fun w => (w, .ret ()) : Tree Γ.I Exec.Run Γ.W rs ps S Unit)
      (.update fun w => (w, .ret ())) := by
  intro h
  cases h with
  | update _ _ hgap => nomatch hgap w' (fun _ h => h)

end

end Strata.Dyn.ContractSemTest.AgreeTest
