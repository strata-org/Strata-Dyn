/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.ContractSem.ModelsProps
public import StrataDyn.ContractSem.Simulation

set_option autoImplicit false

/-!
# Verdicts through a simulation

A pass that keeps the call structure is proved by a simulation of activations (`Simulates`), which
`whole_covers` lifts to coverage of the whole programs.  These theorems carry a verdict over a
family of models across such a pass, member by member:

* `Verified.of_whole_covers`: an obligation of the source is verified if, for each member, a
  member of the target's family simulates it, and every target obligation of its support or of
  the escape set is safe there.
* `Theory.ModuleVerified.of_whole_covers`: a module is verified if the target module is, and each
  member of the source's family is simulated by a member of the target's.
-/

namespace Strata.Dyn.ContractSem

open Exec

public section

section
variable {env env' : Env Unit} [Dyn.base ≼ env] [Dyn.base ≼ env'] {α β : Type}
  {Mod : Module.Raw env α} {Mod' : Module.Raw env' β} {H H' : Heads}

/-- **An obligation verified through a simulation**: over a non-empty family `fam` of
interpretations `Γ x` with laws `law x`, the whole program's obligation `o` is verified if, for each
member, a member of a family of the target's simulates it, and every target obligation that
supports `o` or escapes is safe in that member. -/
theorem Verified.of_whole_covers {X Y : Type _} {fam : X → Prop} {famB : Y → Prop}
    {Γ : X → Interp} {Γ' : Y → Interp} {law : ∀ x, Law (Γ x) Mod} {law' : ∀ y, Law (Γ' y) Mod'}
    {roots roots' : Name → Prop} {o : Obl} (hne : ∃ x, fam x)
    (h : ∀ x, fam x → ∃ y, famB y ∧
      ∃ (re : Entry (Γ x) Mod → Entry (Γ' y) Mod' → Prop)
        (ro : Dyn (Γ x).I × (Γ x).S → Dyn (Γ' y).I × (Γ' y).S → Prop)
        (support : Obl → Obl → Prop) (E' : Obl → Prop),
        LiftPremises (Γ x) (Γ' y) Mod Mod' (law x) (law' y) allFns allFns H' re ro E' ∧
        Simulates (law x) (law' y) allFns allFns H H' re ro support E' ∧
        (∀ d, (Whole (Γ x) Mod (law x) H roots).admitted d →
          ∃ d', re d d' ∧ (Whole (Γ' y) Mod' (law' y) H' roots').admitted d') ∧
        (∀ o o', Obl.Owed H o → support o o' → Obl.Owed H' o') ∧
        ∀ o', support o o' ∨ E' o' → (Whole (Γ' y) Mod' (law' y) H' roots').SafeAt o') :
    Verified fam (fun x => Whole (Γ x) Mod (law x) H roots) (fun _ => o) :=
  Verified.of_covers (famB := famB) (B := fun y => Whole (Γ' y) Mod' (law' y) H' roots') hne
    fun x hx => by
      obtain ⟨y, hy, re, ro, support, E', P, sim, entry, owed, hsafe⟩ := h x hx
      exact ⟨y, hy, re, ro, _, whole_covers P sim entry owed, hsafe⟩

variable {M M' : Exec.Model} {T : Theory env M} {T' : Theory env' M'} {law : Law T.base Mod}
  {law' : Law T'.base Mod'}

/-- **A module verified through a simulation**: a module is verified over a non-empty family if
the target module is verified over its family, each member's whole program is simulated by the
whole program of a member of the target's family, and the module has its own refusals, clause
modes and preconditions. -/
theorem Theory.ModuleVerified.of_whole_covers {fam : T.Family} {fam' : T'.Family}
    (hv : T'.ModuleVerified Mod' law' H' fam') (href : T.refuses Mod = false)
    (hcm : ClauseModes Mod) (hreq : T.RequiresDecided Mod fam) (hne : ∃ m, fam m)
    (h : ∀ m, fam m → ∃ m', fam' m' ∧
      ∃ (re : Entry m.interp Mod → Entry m'.interp Mod' → Prop)
        (ro : Dyn m.interp.I × m.interp.S → Dyn m'.interp.I × m'.interp.S → Prop)
        (support : Obl → Obl → Prop) (E' : Obl → Prop),
        LiftPremises m.interp m'.interp Mod Mod' (m.law law) (m'.law law') allFns allFns H' re ro
          E' ∧
        Simulates (m.law law) (m'.law law') allFns allFns H H' re ro support E' ∧
        (∀ d, (Whole m.interp Mod (m.law law) H allRoots).admitted d →
          ∃ d', re d d' ∧ (Whole m'.interp Mod' (m'.law law') H' allRoots).admitted d') ∧
        ∀ o o', Obl.Owed H o → support o o' → Obl.Owed H' o') :
    T.ModuleVerified Mod law H fam :=
  hv.of_covers href hcm hreq hne fun m hm => by
    obtain ⟨m', hm', re, ro, support, E', P, sim, entry, owed⟩ := h m hm
    exact ⟨m', hm', re, ro, _, whole_covers P sim entry owed⟩

end

end

end Strata.Dyn.ContractSem
