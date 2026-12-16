/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Lower
-- The theorems unfold `lower` and `Lower.firstClaim`.
import all StrataDyn.Lower

set_option autoImplicit false

/-!
# The lowering carries no claim

* `lower_noClaim`: in a module that `lower` accepts, no instruction of any block of any function,
  at any depth, contract regions included, is a claim (`Instruction.isClaim`).  It holds because
  `lower` refuses a module in which `Lower.firstClaim`, the search that it runs first, finds a
  claim, and that search finds one whenever the module holds one.
-/

namespace Strata.Dyn

public section

/-- `Lower.firstClaim m` finds nothing exactly when no instruction of any block of any function
of `m`, at any depth, contract regions included, is a claim. -/
private theorem Lower.firstClaim_eq_none_iff {src : Env Unit} [base ≼ src] {α : Type}
    (m : Module.Raw src α) :
    Lower.firstClaim m = none ↔ ∀ fn ∈ m.funcs, ∀ b ∈ Func.allBlocks fn,
      ∀ i ∈ (b : Block src α).instrs, Instruction.isClaim i = false := by
  simp only [Lower.firstClaim, List.findSome?_eq_none_iff, Array.mem_toList_iff]
  refine forall_congr' fun fn => imp_congr_right fun _ => forall_congr' fun b =>
    imp_congr_right fun _ => ⟨fun h i hi => ?_, fun h x hx => ?_⟩
  · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp (Array.mem_toList_iff.mpr hi)
    have hn := h (i, k) (List.mem_zipIdx_iff_getElem?.mpr hk)
    cases i with
    | const => rfl
    | apply => simpa using hn
  · obtain ⟨i, k⟩ := x
    have hi : i ∈ b.instrs := by
      obtain ⟨hk, hik⟩ := List.mem_zipIdx' hx
      exact Array.mem_toList_iff.mp (hik ▸ List.getElem_mem hk)
    have hc := h i hi
    cases i with
    | const => rfl
    | apply => simp [hc]

/-- A module that `lower` accepts, with any marking of the annotations, holds no claim: no
instruction of any block of any of its functions, at any depth, contract regions included, is a
verification instruction. -/
theorem lower_noClaim {src tgt : Env Unit} [base ≼ src] [base ≼ tgt] {α : Type}
    {P : Module.Raw src α → Prop} {tbl : Lower.Table src tgt} {s : Lower.Stage src α P}
    {mark : α → α} {s' : Lower.Stage tgt α NoSuccessors} (h : lower tbl s mark = .ok s') :
    ∀ fn ∈ s.module.raw.funcs, ∀ b ∈ Func.allBlocks fn,
      ∀ i ∈ (b : Block src α).instrs, Instruction.isClaim i = false := by
  refine (Lower.firstClaim_eq_none_iff _).mp ?_
  cases hc : Lower.firstClaim s.module.raw with
  | none => rfl
  | some c =>
    simp only [lower, hc] at h
    split at h <;>
      simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h

end

end Strata.Dyn
