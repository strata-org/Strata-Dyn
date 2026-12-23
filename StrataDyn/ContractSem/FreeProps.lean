/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.ContractSem.Free
public import StrataDyn.ContractSem.Step

set_option autoImplicit false

/-!
# Properties of free tags

* `Ty.freeBy_ref`, `Ty.freeBy_fn`: a ref's and a closure's tags are never free.
* `NoHandle.of_free`, `AllNoHandle.of_free`: if the parts of every value at a free tag are at
  free tags, every value at a free tag holds no handle, in every state.
* `Reach.withOp_iff`, `NoHandle.withOp_iff`: what a value reaches, and whether it holds a handle,
  don't depend on the interpretation's rules.
-/

namespace Strata.Dyn.ContractSem

open Exec

public section

/-- A ref's tag is never free. -/
@[simp] theorem Ty.freeBy_ref (heads : Nat → Bool) (u : Ty) : Ty.freeBy heads (Ty.ref u) = false :=
  rfl

/-- A closure's tag is never free. -/
@[simp] theorem Ty.freeBy_fn (heads : Nat → Bool) (ts : List Ty) (u : Ty) :
    Ty.freeBy heads (Ty.fn ts u) = false :=
  rfl

/-- A value at a free tag is no handle. -/
theorem not_isHandle_of_free {Γ : Interp} {heads : Nat → Bool} {v : Dyn Γ.I}
    (h : Ty.freeBy heads v.1 = true) : ¬ IsHandle v := by
  rintro (⟨u, hu⟩ | ⟨ts, u, hu⟩) <;> rw [hu] at h <;> simp at h

/-- **Every value at a free tag holds no handle**, in every state, if the parts of every value at
a free tag are at free tags: by induction on what is reachable from it, every reached value is at
a free tag, so it is no ref and no closure, and no cell or captures cell is reached. -/
theorem NoHandle.of_free {Γ : Interp} {heads : Nat → Bool}
    (hparts : ∀ t x w, Ty.freeBy heads t = true → Γ.parts t x w → Ty.freeBy heads w.1 = true)
    (s : Γ.S) (v : Dyn Γ.I) (hv : Ty.freeBy heads v.1 = true) : NoHandle Γ s v := by
  intro w hw
  suffices hfree : Ty.freeBy heads w.1 = true from not_isHandle_of_free hfree
  induction hw with
  | root hm => simp only [List.mem_singleton] at hm; subst hm; exact hv
  | part _ hp ih => exact hparts _ _ _ ih hp
  | cell _ _ ih => simp at ih
  | caps _ _ _ ih => simp at ih

/-- **No value at a free tag holds a handle**, in any state, if the parts of every value at a free
tag are at free tags. -/
theorem AllNoHandle.of_free {Γ : Interp} {heads : Nat → Bool}
    (hparts : ∀ t x w, Ty.freeBy heads t = true → Γ.parts t x w → Ty.freeBy heads w.1 = true)
    {t : Ty} (ht : Ty.freeBy heads t = true) : AllNoHandle Γ t :=
  fun s v => NoHandle.of_free hparts s ⟨t, v⟩ ht

section
variable (Γ : Interp) (op : (k : Nat × Array Ty) → Option (Op Γ.I Γ.W (Γ.St k)))

/-- What a list of values reaches under `Γ`, it reaches when `Γ`'s rules are replaced. -/
theorem Reach.withOp {Γ : Interp} (op : (k : Nat × Array Ty) → Option (Op Γ.I Γ.W (Γ.St k)))
    {s : Γ.S} {vs : List (Dyn Γ.I)} {w : Dyn Γ.I} (h : Reach Γ s vs w) :
    Reach { Γ with op := op } s vs w := by
  induction h with
  | root hm => exact .root hm
  | part _ hp ih => exact .part ih hp
  | cell _ hc ih => exact .cell ih hc
  | caps _ hc hx ih => exact .caps ih hc hx

/-- What is reachable from a list of values doesn't depend on the interpretation's rules. -/
theorem Reach.withOp_iff (s : Γ.S) (vs : List (Dyn Γ.I)) (w : Dyn Γ.I) :
    Reach { Γ with op := op } s vs w ↔ Reach Γ s vs w :=
  -- `Γ` is `{ Γ with op := op }` with `Γ`'s own rules again.
  ⟨Reach.withOp (Γ := { Γ with op := op }) Γ.op, Reach.withOp op⟩

/-- **Whether a value holds a handle doesn't depend on the interpretation's rules**: it reads only
the carriers, the parts and the states. -/
theorem NoHandle.withOp_iff (s : Γ.S) (v : Dyn Γ.I) :
    NoHandle { Γ with op := op } s v ↔ NoHandle Γ s v :=
  forall_congr' fun w => imp_congr_left (Reach.withOp_iff Γ op s [v] w)

end

end

end Strata.Dyn.ContractSem
