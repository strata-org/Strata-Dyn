/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.RefToReg
public import StrataDyn.RewriteProps
-- `refToRegWith_ok` unfolds `Module.Raw.check`.
import all StrataDyn.WF

set_option autoImplicit false

/-!
# Ref-to-reg keeps the control-flow graph, and what its check gives

* `refToRegWith_ok`: `refToRegWith`'s output (so `refToReg`'s) keeps the module's name and
  ghosts, and each of its functions is `P.apply S.maps f` for a function `f` of its input and a
  plan `P` that passes `Plan.check` with `S`, the start maps that `Plan.starts` computes from
  `f`'s dominator trees and `P`.  The facts below are about such a function.
* `applyInstrs_store`, `claimInstrs_length`, `claimInstrs_getElem?`, `mem_applyInstrs`: for
  given declarations `D`, in place of a removed store with an entry in `D` (a value `v`, an id
  and claims), the rewrite emits, for each claim in order, a string constant of its text and a
  `declareValue` of `v` with it; and it emits nothing but the kept instructions, rewritten, and
  these declarations.  `Plan.decls_store_exists` and `Plan.decls_stores`: the declarations that
  `Plan.apply` uses (`Plan.decls`) have an entry for each store of a cell with `declareCell`s
  (`Plan.allClaims`), and each entry is a store of the body with its stored value and the first
  of the cell's `declareCell`s of each text, in order; with the distinct results of a
  well-formed function, each store gets exactly its own.  That `Plan.allClaims` holds each
  promoted cell's `declareCell`s is tested, not proved, by `RefToRegSim.sameRuns`.
* `dedupClaims_append_singleton`, `dedupClaims_sublist`, `mem_dedupClaims_texts`,
  `dedupClaims_texts_nodup`, `Plan.claims_get?`: of a cell's `declareCell`s, the rewrite copies
  the first of each text, in order (`dedupClaims`): no two with the same text, and every text of
  the cell's `declareCell`s.
* `Func.edgeShape_apply`: `Plan.apply` keeps every block's label and every edge's target, in
  every body, regions included, in order (`edgeShape`, `StrataDyn/RewriteProps.lean`).  In a
  well-formed function each body's blocks are those its edges reach, so this keeps each body's
  control-flow graph, and with it the dominator trees at block level and the loops.
* `Plan.check_read`, `Plan.check_edge`, `Plan.check_entry`: what `Plan.check` gives about each
  event of the walk (`walk`): a removed read is replaced by its cell's content there, an edge
  passes what its target's plan expects, and a body's entry takes nothing new.
* `Plan.edges_apply_ok`: every edge of the rewritten blocks is `P.edge m k` for an edge `k` of
  the walk, leaving where the content map is `m`, that passes the check.
* `Plan.params_apply`, `Plan.extern_apply`, `Plan.contract_apply`: the rewrite keeps the
  function's parameters (its `params`), its extern flag and its contract, by definition, as it
  keeps its name, its return type and its annotation.
* `Plan.entryBlockParams_apply`: a checked plan keeps the parameters of the entry block.
* `Plan.entryParams_apply`: the rewrite's entry block still takes exactly the function's `params`.
* `Plan.apply_noBlocks`: a checked plan leaves a function with no blocks, such as an extern
  function, as it is.
* `cellOp?_plain`, `drops_plain`: the instructions the rewrite removes have no edges and no
  regions.
* `walkInstrs_snd`: the walk's map after a block's instructions is `View.step` folded over them;
  `promoteWith_ok`: a function that `promoteWith` returns is a checked plan's rewrite.

The dynamic half of ref-to-reg's soundness is proved in `StrataDyn/RefToRegSound/`: a target
that `PromotionOK` relates to its source improves on the source's runs (`refToReg_sound`), and
keeps its behaviour when no rule stops with a bad cell (`refToReg_sound_eq`).  Its
certificate admits the declarations that the rewrite removes and adds, as instructions that only
bind their result (`QuietInsn`), so the theorems still hold for modules with declared cells.
They say nothing about the claims: the certificate also accepts a target that drops a claim or
changes its text.

TODO, three statements:
1. The static half: for modules `m` and `m₁` with `refToReg m = .ok m₁`, the linked `m₁`
   satisfies `PromotionOK` against the linked `m`; for the declarations, that their linked rules
   are quiet.  It needs a static lemma about the start maps: for each edge of the walk into a
   block that is not a body's entry, every entry of the block's start map, except its carried
   cells, is in the edge's map with the same value, and no such entry's value is one of the
   block's parameters.
2. Each contract's verdict (its `requires` and `ensures` clauses and its frames) is the same.
   It doesn't follow from `refToReg_sound`, which observes only the world and the result, from
   the initial snapshot.  It follows from the step diagram's relation (`Rel`: the heaps agree off
   the promoted cells at corresponding states, calls and exits included), from any valid snapshot
   (`promote_sound_cell`), under `refToReg_sound_eq`'s hypothesis that no rule stops with a bad
   cell: the contract is unchanged, it sees only the parameters, the result and the state at the
   call and at the exit, and the promoted cells are allocated during the call.
3. The claims are kept: for the same choices, on every finite prefix of a run, the sequence of
   the pairs (value, claim text) of the output's `declareValue`s that the rewrite emits
   (`Plan.decls`) equals the sequence of the pairs (stored value, claim text) of the input's
   `refSet`s into promoted cells with a `declareCell`, in run order, with one pair per distinct
   claim text of the cell's `declareCell`s, in the order of the first `declareCell` of each text
   (`dedupClaims`), and every claim instruction that the rewrite doesn't remove stays where it
   is.  A second `declareCell` of a cell with the same text gives no pair of its own: it states
   the same pairs as the first.  Since a claim may be about a value's whole life, it also needs
   that at every step of the two runs of the whole program, from related starts, the heaps agree
   except at the contents of the promoted cells, which no claimed value can reach.  The claims'
   rules do nothing, so `refToReg_sound` says nothing about them.

Until then, the
evidence is `Plan.check`, the well-formedness check of the output, the side-by-side runs of
`RefToRegSim.sameRuns` (which also match each removed store of a declared cell with its
`declareValue`s), and `RefToRegSim.edgesAgree`, which tests that lemma, on the translator
goldens.
-/

namespace Strata.Dyn

public section

namespace RefToReg

variable {env : Env Unit} [base ≼ env] {α : Type}

/-- A base cell operation has no successors and no regions. -/
theorem cellOp?_plain {i : Instruction env α} {o : CellOp} (h : cellOp? i = some o) :
    i.succs = #[] ∧ i.regions = #[] := by
  cases i with
  | const => simp [cellOp?] at h
  | apply _ _ _ _ _ succs regions =>
    simp only [cellOp?] at h
    split at h
    · exact absurd h (by simp)
    · rename_i hp
      simp only [Bool.or_eq_true, Bool.not_eq_true', Array.isEmpty_iff, not_or,
        Bool.not_eq_false] at hp
      simp only [Instruction.succs, Instruction.regions]
      constructor <;> simp_all

/-- An instruction the rewrite removes has no successors and nests no blocks. -/
theorem drops_plain {P : Plan env} {i : Instruction env α} (h : P.drops i = true) :
    i.succs = #[] ∧ i.nestedBlocks = [] := by
  unfold Plan.drops at h
  split at h
  · rename_i o hc
    obtain ⟨hs, hr⟩ := cellOp?_plain hc
    refine ⟨hs, ?_⟩
    cases i with
    | const => rfl
    | apply _ _ _ _ _ _ regions =>
      obtain ⟨regions⟩ := regions
      simp only [Instruction.regions] at hr
      cases regions with
      | nil => rfl
      | cons _ _ => simp at hr
  · rename_i o _ hc
    obtain ⟨hs, hr⟩ := cellOp?_plain hc
    refine ⟨hs, ?_⟩
    cases i with
    | const => rfl
    | apply _ _ _ _ _ _ regions =>
      obtain ⟨regions⟩ := regions
      simp only [Instruction.regions] at hr
      cases regions with
      | nil => rfl
      | cons _ _ => simp at hr
  · rename_i o _ _ hc
    obtain ⟨hs, hr⟩ := cellOp?_plain hc
    refine ⟨hs, ?_⟩
    cases i with
    | const => rfl
    | apply _ _ _ _ _ _ regions =>
      obtain ⟨regions⟩ := regions
      simp only [Instruction.regions] at hr
      cases regions with
      | nil => rfl
      | cons _ _ => simp at hr
  · simp at h

/-! ## The declarations of promoted cells -/

/-- The declarations of a store, for `cs.length` claims, are two instructions per claim. -/
theorem claimInstrs_length (v : ValId) (k : Nat) (cs : List (Claim env α)) :
    (claimInstrs v k cs).length = 2 * cs.length := by
  induction cs generalizing k with
  | nil => rfl
  | cons cl cs ih => simp only [claimInstrs, List.length_cons, ih]; omega

/-- The declarations of a store of `v`, for the claims `cs` with ids from `k`: for the claim
`cs[j]`, a string constant of its text with the id `k + 2 * j`, then a `declareValue` of `v`
with that constant, with the id `k + 2 * j + 1`. -/
theorem claimInstrs_getElem? (v : ValId) (k : Nat) (cs : List (Claim env α)) (j : Nat)
    (hj : j < cs.length) :
    (claimInstrs v k cs)[2 * j]? =
        some (.const cs[j].info ⟨⟨k + 2 * j⟩, cs[j].strType⟩ (.str cs[j].text)) ∧
      (claimInstrs v k cs)[2 * j + 1]? =
        some (.apply cs[j].info ⟨⟨k + 2 * j + 1⟩, cs[j].unitType⟩
          (Base.declareValue.ref (e := env)) cs[j].typeArgs #[v, ⟨k + 2 * j⟩] #[] #[]) := by
  induction cs generalizing k j with
  | nil => simp at hj
  | cons cl cs ih =>
    cases j with
    | zero => simp [claimInstrs]
    | succ j =>
      have h := ih (k + 2) j (by simpa using hj)
      have e₁ : 2 * (j + 1) = 2 * j + 2 := by omega
      have e₂ : k + 2 + 2 * j = k + 2 * (j + 1) := by omega
      simp only [claimInstrs, e₁, List.getElem?_cons_succ, List.getElem_cons_succ] at h ⊢
      rw [e₂] at h
      exact h

/-- The declarations of a store have no edges and nest no blocks. -/
private theorem claimInstrs_plain {v : ValId} {k : Nat} {cs : List (Claim env α)}
    {x : Instruction env α} (hx : x ∈ claimInstrs v k cs) :
    x.succs = #[] ∧ x.nestedBlocks = [] := by
  induction cs generalizing k with
  | nil => simp [claimInstrs] at hx
  | cons cl cs ih =>
    simp only [claimInstrs, List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact ih hx

/-- What the rewrite emits for a removed instruction has no edges and nests no blocks. -/
private theorem Decls.extra_plain {D : Decls env α} {i x : Instruction env α} (hx : x ∈ D.extra i) :
    x.succs = #[] ∧ x.nestedBlocks = [] := by
  unfold Decls.extra at hx
  split at hx
  · split at hx
    · exact claimInstrs_plain hx
    · simp at hx
  · simp at hx

/-- A claim constant that the rewrite removes has no edges and nests no blocks. -/
private theorem Decls.drops_plain {D : Decls env α} {i : Instruction env α} (h : D.drops i = true) :
    i.succs = #[] ∧ i.nestedBlocks = [] := by
  cases i with
  | const => exact ⟨rfl, rfl⟩
  | apply => simp [Decls.drops] at h

omit [base ≼ env] in
/-- What the rewrite emits for instructions that have no edges and nest no blocks has none
either. -/
private theorem plain_shape {xs ys : List (Instruction env α)}
    (h : ∀ x ∈ xs, x.succs = #[] ∧ x.nestedBlocks = []) :
    (xs ++ ys).flatMap (·.succs.toList.map (·.label)) = ys.flatMap (·.succs.toList.map (·.label)) ∧
      Instruction.nestedBlocksList (xs ++ ys) = Instruction.nestedBlocksList ys ∧
      (xs ++ ys).flatMap (·.succs.toList) = ys.flatMap (·.succs.toList) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hs, hn⟩ := h x (by simp)
    obtain ⟨h₁, h₂, h₃⟩ := ih (fun y hy => h y (by simp [hy]))
    simp only [List.cons_append, List.flatMap_cons, hs, Array.toList_empty, List.map_nil,
      List.nil_append, Instruction.nestedBlocksList, hn, h₁, h₂, h₃]
    simp

/-- **The rewrite moves a removed store's declarations into its place.**  In place of a `refSet`
of a promoted cell whose result `d` has declarations in `D` (the stored value `v`, the first id
`k` and the claims `cs`), the rewrite emits, for each claim in order, a string constant of its
text and a `declareValue` of `v` with it (`claimInstrs_getElem?`), then the rest. -/
theorem applyInstrs_store (P : Plan env) (S : Std.HashMap Label CMap) (D : Decls env α)
    (m : CMap) {i : Instruction env α} (is : List (Instruction env α)) {d c w v : ValId}
    {k : Nat} {cs : List (Claim env α)} (hd : P.drops i = true)
    (hi : cellOp? i = some (.set d c w)) (hs : D.stores.get? d = some (v, k, cs)) :
    applyInstrs P S D m (i :: is) = claimInstrs v k cs ++ applyInstrs P S D (P.step m i) is := by
  have hs' : D.stores[d]? = some (v, k, cs) := by simpa using hs
  simp [applyInstrs, hd, Decls.extra, hi, hs']

/-- **The rewrite emits nothing else.**  Each instruction that the rewrite of `is` emits is
either an instruction of `is` that neither the plan nor the declarations remove, rewritten, or
one of the declarations of a store of `is` that the plan removes. -/
theorem mem_applyInstrs (P : Plan env) (S : Std.HashMap Label CMap) (D : Decls env α) :
    ∀ (m : CMap) (is : List (Instruction env α)) {x : Instruction env α},
    x ∈ applyInstrs P S D m is →
      (∃ i ∈ is, P.drops i = false ∧ D.drops i = false ∧ ∃ m', x = applyInstr P S D m' i) ∨
      ∃ i ∈ is, P.drops i = true ∧ x ∈ D.extra i
  | _, [], _, hx => by simp [applyInstrs] at hx
  | m, i :: is, x, hx => by
    have ih := mem_applyInstrs P S D (P.step m i) is (x := x)
    simp only [applyInstrs] at hx
    split at hx
    · rename_i hd
      rcases List.mem_append.mp hx with hx | hx
      · exact .inr ⟨i, List.mem_cons_self, hd, hx⟩
      · rcases ih hx with ⟨j, hj, h⟩ | ⟨j, hj, h⟩
        · exact .inl ⟨j, List.mem_cons_of_mem _ hj, h⟩
        · exact .inr ⟨j, List.mem_cons_of_mem _ hj, h⟩
    · rename_i hd
      split at hx
      · rcases ih hx with ⟨j, hj, h⟩ | ⟨j, hj, h⟩
        · exact .inl ⟨j, List.mem_cons_of_mem _ hj, h⟩
        · exact .inr ⟨j, List.mem_cons_of_mem _ hj, h⟩
      · rename_i hD
        rcases List.mem_cons.mp hx with rfl | hx
        · exact .inl ⟨i, List.mem_cons_self, by simpa using hd, by simpa using hD, _, rfl⟩
        · rcases ih hx with ⟨j, hj, h⟩ | ⟨j, hj, h⟩
          · exact .inl ⟨j, List.mem_cons_of_mem _ hj, h⟩
          · exact .inr ⟨j, List.mem_cons_of_mem _ hj, h⟩

/-- One step of `dedupClaims`'s pass keeps its invariant: the set holds exactly the texts of the
kept claims. -/
private theorem dedupClaimsStep_inv {st : Array (Claim env α) × Std.HashSet String}
    (cl : Claim env α) (h : ∀ t, st.2.contains t = true ↔ t ∈ st.1.toList.map (·.text)) :
    ∀ t, (dedupClaimsStep st cl).2.contains t = true ↔
      t ∈ (dedupClaimsStep st cl).1.toList.map (·.text) := by
  intro t
  unfold dedupClaimsStep
  split
  · exact h t
  · simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, h t, Array.toList_push,
      List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton]
    exact or_comm.trans (or_congr_right eq_comm)

/-- A step of `dedupClaims`'s pass leaves a state whose set has the claim's text as it is. -/
private theorem dedupClaimsStep_of_contains {st : Array (Claim env α) × Std.HashSet String}
    {cl : Claim env α} (h : st.2.contains cl.text = true) : dedupClaimsStep st cl = st := by
  simp [dedupClaimsStep, h]

/-- A step of `dedupClaims`'s pass keeps a claim whose text its state's set lacks. -/
private theorem dedupClaimsStep_of_not_contains {st : Array (Claim env α) × Std.HashSet String}
    {cl : Claim env α} (h : st.2.contains cl.text = false) :
    dedupClaimsStep st cl = (st.1.push cl, st.2.insert cl.text) := by
  simp [dedupClaimsStep, h]

/-- `dedupClaims`'s pass from a state `st` whose set holds exactly the texts of its claims: the
state it ends with has the same invariant, its claims are `st`'s followed by a sublist of `cs`,
its texts are those of `st` and of `cs`, and it repeats no text if `st` repeats none. -/
private theorem foldl_dedupClaimsStep :
    ∀ (cs : List (Claim env α)) (st : Array (Claim env α) × Std.HashSet String),
    (∀ t, st.2.contains t = true ↔ t ∈ st.1.toList.map (·.text)) →
    (∀ t, (cs.foldl dedupClaimsStep st).2.contains t = true ↔
        t ∈ (cs.foldl dedupClaimsStep st).1.toList.map (·.text)) ∧
      (∃ ys, (cs.foldl dedupClaimsStep st).1.toList = st.1.toList ++ ys ∧ ys.Sublist cs) ∧
      (∀ t, t ∈ (cs.foldl dedupClaimsStep st).1.toList.map (·.text) ↔
        t ∈ st.1.toList.map (·.text) ∨ t ∈ cs.map (·.text)) ∧
      ((st.1.toList.map (·.text)).Nodup →
        ((cs.foldl dedupClaimsStep st).1.toList.map (·.text)).Nodup)
  | [], st, h => ⟨h, ⟨[], by simp, .slnil⟩, by simp, id⟩
  | cl :: cs, st, h => by
    have ih := foldl_dedupClaimsStep cs (dedupClaimsStep st cl) (dedupClaimsStep_inv cl h)
    simp only [List.foldl_cons, List.map_cons, List.mem_cons]
    cases hc : st.2.contains cl.text with
    | true =>
      rw [dedupClaimsStep_of_contains hc] at ih ⊢
      obtain ⟨h₁, ⟨ys, hys, hsub⟩, h₃, h₄⟩ := ih
      have hm := (h cl.text).mp hc
      refine ⟨h₁, ⟨ys, hys, hsub.cons cl⟩, fun t => (h₃ t).trans ?_, h₄⟩
      constructor
      · rintro (ht | ht)
        · exact .inl ht
        · exact .inr (.inr ht)
      · rintro (ht | rfl | ht)
        · exact .inl ht
        · exact .inl hm
        · exact .inr ht
    | false =>
      rw [dedupClaimsStep_of_not_contains hc] at ih ⊢
      obtain ⟨h₁, ⟨ys, hys, hsub⟩, h₃, h₄⟩ := ih
      have hm : cl.text ∉ st.1.toList.map (·.text) := fun hm => by
        simp [(h cl.text).mpr hm] at hc
      simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.append_assoc,
        List.cons_append, List.nil_append] at hys h₃ h₄
      refine ⟨h₁, ⟨cl :: ys, hys, hsub.cons_cons cl⟩, fun t => (h₃ t).trans or_assoc, ?_⟩
      intro hn
      apply h₄
      refine List.nodup_append.mpr ⟨hn, by simp, ?_⟩
      intro a ha b hb hab
      rw [List.mem_singleton] at hb
      subst hb hab
      exact hm ha

/-- The state `dedupClaims`'s pass ends with, from no claims: its set holds exactly the texts of
`dedupClaims cs`, which is a sublist of `cs` with the same texts, none repeated. -/
private theorem dedupClaims_pass (cs : List (Claim env α)) :
    (∀ t, (cs.foldl dedupClaimsStep (#[], {})).2.contains t = true ↔
        t ∈ (dedupClaims cs).map (·.text)) ∧
      (dedupClaims cs).Sublist cs ∧
      (∀ t, t ∈ (dedupClaims cs).map (·.text) ↔ t ∈ cs.map (·.text)) ∧
      ((dedupClaims cs).map (·.text)).Nodup := by
  obtain ⟨h₁, ⟨ys, hys, hsub⟩, h₃, h₄⟩ := foldl_dedupClaimsStep cs (#[], {}) (by simp)
  simp only [List.map_nil, List.not_mem_nil, false_or, List.nil_append] at hys h₃
  refine ⟨h₁, ?_, h₃, h₄ List.nodup_nil⟩
  unfold dedupClaims
  rw [hys]
  exact hsub

/-- `dedupClaims cs` only leaves claims of `cs` out, and keeps the order of the others. -/
theorem dedupClaims_sublist (cs : List (Claim env α)) : (dedupClaims cs).Sublist cs :=
  (dedupClaims_pass cs).2.1

/-- `dedupClaims cs` has every text of `cs`, and no other. -/
theorem mem_dedupClaims_texts (cs : List (Claim env α)) (t : String) :
    t ∈ (dedupClaims cs).map (·.text) ↔ t ∈ cs.map (·.text) :=
  (dedupClaims_pass cs).2.2.1 t

/-- No two claims of `dedupClaims cs` have the same text. -/
theorem dedupClaims_texts_nodup (cs : List (Claim env α)) :
    ((dedupClaims cs).map (·.text)).Nodup :=
  (dedupClaims_pass cs).2.2.2

/-- **`dedupClaims` keeps the first claim of each text.**  A claim after `cs` is kept exactly
when no claim of `cs` has its text.  With `dedupClaims [] = []`, this determines `dedupClaims`. -/
theorem dedupClaims_append_singleton (cs : List (Claim env α)) (cl : Claim env α) :
    dedupClaims (cs ++ [cl]) =
      if cl.text ∈ cs.map (·.text) then dedupClaims cs else dedupClaims cs ++ [cl] := by
  have hinv := (dedupClaims_pass cs).1 cl.text
  rw [mem_dedupClaims_texts] at hinv
  unfold dedupClaims
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  by_cases h : cl.text ∈ cs.map (·.text)
  · rw [dedupClaimsStep_of_contains (hinv.mpr h)]
    simp [h]
  · have hc : (cs.foldl dedupClaimsStep (#[], {})).2.contains cl.text = false := by
      simpa using fun hc => h (hinv.mp hc)
    rw [dedupClaimsStep_of_not_contains hc]
    simp [h]

/-- **The claims map holds the first claim of each text.**  For each cell, the claims that the
rewrite copies (`Plan.claims`) are, in order, the first `declareCell` of each text among the
cell's `declareCell`s (`Plan.allClaims`), by `dedupClaims`. -/
theorem Plan.claims_get? (P : Plan env) (fn : Func env α) (c : ValId) :
    ((P.claims fn).toOption.getD {}).get? c =
      (((P.allClaims fn).toOption.getD {}).get? c).map
        fun cs => (dedupClaims cs.toList).toArray := by
  unfold Plan.claims
  cases P.allClaims fn <;> simp [Functor.map, Except.map, Except.toOption]

/-- Each store that `storeDecls` gives declarations is a `refSet` of `is`, of a cell with
claims: its entry holds the value the `refSet` stores, and the cell's claims, in order. -/
private theorem storeDecls_get? {claims : Std.HashMap ValId (Array (Claim env α))} :
    ∀ {k : Nat} {is : List (Instruction env α)} {d v : ValId} {k' : Nat} {cs : List (Claim env α)},
    (storeDecls claims k is).get? d = some (v, k', cs) →
      ∃ i ∈ is, ∃ c arr, cellOp? i = some (.set d c v) ∧ claims.get? c = some arr ∧
        cs = arr.toList
  | _, [], _, _, _, _, h => by simp [storeDecls] at h
  | k, i :: is, d, v, k', cs, h => by
    simp only [storeDecls] at h
    split at h
    · rename_i d₀ c₀ v₀ hi
      split at h
      · rename_i arr ha
        rw [Std.HashMap.get?_insert] at h
        split at h
        · rename_i heq
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -, rfl⟩ := h
          have : d₀ = d := by simpa using heq
          subst this
          exact ⟨i, List.mem_cons_self, c₀, arr, hi, ha, rfl⟩
        · obtain ⟨j, hj, c, a, h₁, h₂, h₃⟩ := storeDecls_get? h
          exact ⟨j, List.mem_cons_of_mem _ hj, c, a, h₁, h₂, h₃⟩
      · obtain ⟨j, hj, c, a, h₁, h₂, h₃⟩ := storeDecls_get? h
        exact ⟨j, List.mem_cons_of_mem _ hj, c, a, h₁, h₂, h₃⟩
    · obtain ⟨j, hj, c, a, h₁, h₂, h₃⟩ := storeDecls_get? h
      exact ⟨j, List.mem_cons_of_mem _ hj, c, a, h₁, h₂, h₃⟩

/-- **The rewrite's declarations belong to their stores.**  Each store that `Plan.decls` gives
declarations is a `refSet` of `fn`'s body, of a promoted cell with `declareCell`s (`arr`,
`Plan.allClaims`): its entry holds the value that `refSet` stores, and the first claim of each
text of `arr`, in order (`dedupClaims`), so one declaration of the stored value per text. -/
theorem Plan.decls_stores (P : Plan env) (fn : Func env α) (start : Nat) (names : Array Name)
    {d v : ValId} {k : Nat} {cs : List (Claim env α)}
    (h : (P.decls fn start names).stores.get? d = some (v, k, cs)) :
    ∃ i ∈ (bodyBlocks fn).flatMap (·.instrs.toList), ∃ c arr, cellOp? i = some (.set d c v) ∧
      ((P.allClaims fn).toOption.getD {}).get? c = some arr ∧ cs = dedupClaims arr.toList := by
  unfold Plan.decls at h
  simp only [Id.run] at h
  split at h
  · simp [pure] at h
  · obtain ⟨i, hi, c, arr, h₁, h₂, rfl⟩ := storeDecls_get? h
    rw [Plan.claims_get?] at h₂
    obtain ⟨raw, hraw, rfl⟩ := Option.map_eq_some_iff.mp h₂
    exact ⟨i, hi, c, raw, h₁, hraw, by simp⟩

/-- Each `refSet` of `is` of a cell with claims has an entry in `storeDecls`, under its
result. -/
private theorem storeDecls_isSome {claims : Std.HashMap ValId (Array (Claim env α))} :
    ∀ {k : Nat} {is : List (Instruction env α)} {i : Instruction env α} {d c v : ValId}
      {arr : Array (Claim env α)},
    i ∈ is → cellOp? i = some (.set d c v) → claims.get? c = some arr →
      ((storeDecls claims k is).get? d).isSome
  | _, [], _, _, _, _, _, hi, _, _ => by simp at hi
  | k, j :: is, i, d, c, v, arr, hi, hc, ha => by
    simp only [storeDecls]
    rcases List.mem_cons.mp hi with rfl | hi
    · rw [hc]
      simp only [ha, Std.HashMap.get?_insert, beq_self_eq_true, ite_true, Option.isSome_some]
    · split
      · split
        · rw [Std.HashMap.get?_insert]
          split
          · rfl
          · exact storeDecls_isSome hi hc ha
        · exact storeDecls_isSome hi hc ha
      · exact storeDecls_isSome hi hc ha

/-- **Every store of a cell with claims gets its declarations.**  Each `refSet` of `fn`'s body
into a cell `c` whose `declareCell`s `Plan.allClaims` holds (`arr`) has an entry in the
declarations that `Plan.apply` uses, under its result: with `Plan.decls_stores`, the stored
value and the first claim of each text of `arr`, in order, when the function's results are
distinct, as a well-formed function's are.  That `Plan.allClaims` holds every `declareCell` of
each promoted cell, with its text, in the order of `bodyBlocks`, is its definition, tested by
`RefToRegSim.sameRuns`, which finds the claims, and the first of each text, by its own scan. -/
theorem Plan.decls_store_exists (P : Plan env) (fn : Func env α) (start : Nat)
    (names : Array Name) {i : Instruction env α} {d c v : ValId} {arr : Array (Claim env α)}
    (hi : i ∈ (bodyBlocks fn).flatMap (·.instrs.toList)) (hs : cellOp? i = some (.set d c v))
    (hc : ((P.allClaims fn).toOption.getD {}).get? c = some arr) :
    ((P.decls fn start names).stores.get? d).isSome := by
  have hc' : ((P.claims fn).toOption.getD {}).get? c = some (dedupClaims arr.toList).toArray := by
    rw [Plan.claims_get?, hc]
    rfl
  unfold Plan.decls
  simp only [Id.run]
  split
  · rename_i hempty
    have : ((P.claims fn).toOption.getD {}).get? c = none := by
      rw [Std.HashMap.get?_eq_getElem?]
      exact Std.HashMap.getElem?_eq_none (fun hm => by
        simp [Std.HashMap.isEmpty_eq_false_iff_exists_mem.mpr ⟨c, hm⟩] at hempty)
    rw [this] at hc'
    cases hc'
  · exact storeDecls_isSome hi hs hc'

omit [base ≼ env] in
/-- The edge rewrite keeps the target's label. -/
@[simp] theorem Plan.edge_label (P : Plan env) (m : CMap) (k : Target.Raw) :
    (P.edge m k).label = k.label := rfl

/-! ## The rewrite keeps the graph -/

section apply
variable (P : Plan env) (S : Std.HashMap Label CMap) (D : Decls env α)

mutual

/-- The rewritten instructions have the same edge targets, and nest blocks of the same
shapes. -/
private theorem applyInstrs_shape : ∀ (m : CMap) (is : List (Instruction env α)),
    (applyInstrs P S D m is).flatMap (·.succs.toList.map (·.label)) =
        is.flatMap (·.succs.toList.map (·.label)) ∧
      (Instruction.nestedBlocksList (applyInstrs P S D m is)).map blockShape =
        (Instruction.nestedBlocksList is).map blockShape
  | _, [] => ⟨rfl, rfl⟩
  | m, i :: is => by
    have ih := applyInstrs_shape (P.step m i) is
    rw [applyInstrs]
    split
    · rename_i hd
      obtain ⟨hs, hn⟩ := drops_plain hd
      obtain ⟨h₁, h₂, -⟩ := plain_shape (ys := applyInstrs P S D (P.step m i) is)
        (fun x hx => Decls.extra_plain hx)
      rw [h₁, h₂]
      simp only [List.flatMap_cons, hs, Array.toList_empty, List.map_nil, List.nil_append,
        Instruction.nestedBlocksList, hn, ih.1, ih.2]
      constructor <;> first | rfl | trivial
    split
    · rename_i hD
      obtain ⟨hs, hn⟩ := Decls.drops_plain hD
      simp only [List.flatMap_cons, hs, Array.toList_empty, List.map_nil, List.nil_append,
        Instruction.nestedBlocksList, hn, ih.1, ih.2]
      constructor <;> first | rfl | trivial
    · have hi := applyInstr_shape (m.drop (instrWrites i)) i
      simp only [List.flatMap_cons, Instruction.nestedBlocksList, List.map_append, hi.1, hi.2,
        ih.1, ih.2]
      constructor <;> first | rfl | trivial

/-- The rewritten instruction has the same edge targets, and nests blocks of the same
shapes. -/
private theorem applyInstr_shape : ∀ (m : CMap) (i : Instruction env α),
    (applyInstr P S D m i).succs.toList.map (·.label) = i.succs.toList.map (·.label) ∧
      (applyInstr P S D m i).nestedBlocks.map blockShape = i.nestedBlocks.map blockShape
  | _, .const .. => ⟨rfl, rfl⟩
  | m, .apply _ _ _ _ _ succs ⟨regions⟩ => by
    refine ⟨?_, applyRegions_shape m regions⟩
    simp [applyInstr, Instruction.succs, Function.comp_def]

/-- The rewritten terminator has the same edge targets, and nests blocks of the same
shapes. -/
private theorem applyTerm_shape : ∀ (m : CMap) (t : Terminator env α),
    (applyTerm P S D m t).succs.toList.map (·.label) = t.succs.toList.map (·.label) ∧
      (applyTerm P S D m t).nestedBlocks.map blockShape = t.nestedBlocks.map blockShape
  | m, .apply _ _ _ _ succs ⟨regions⟩ => by
    refine ⟨?_, applyRegions_shape m regions⟩
    simp [applyTerm, Terminator.succs, Function.comp_def]

/-- Rewritten regions nest blocks of the same shapes. -/
private theorem applyRegions_shape : ∀ (m : CMap) (rs : List (Region env α)),
    (Region.blocksList (applyRegions P S D m rs)).map blockShape =
      (Region.blocksList rs).map blockShape
  | _, [] => rfl
  | m, ⟨⟨blocks⟩⟩ :: rs => by
    simp only [applyRegions, Region.blocksList, List.map_append]
    rw [applyBody_shape (some m) blocks, applyRegions_shape m rs]

/-- A rewritten body's blocks, with what is nested in them, have the same shapes. -/
private theorem applyBody_shape : ∀ (entry : Option CMap) (bs : List (Block env α)),
    (Block.withNestedList (applyBody P S D entry bs)).map blockShape =
      (Block.withNestedList bs).map blockShape
  | _, [] => rfl
  | entry, ⟨l, ps, ⟨instrs⟩, t, info⟩ :: bs => by
    have hi := applyInstrs_shape (entry.getD ((P.view S).entryMap l)) instrs
    have ht := applyTerm_shape
      ((instrs.foldl P.step (entry.getD ((P.view S).entryMap l))).drop (termWrites t)) t
    simp only [applyBody, Block.withNestedList, List.map_cons, List.map_append, hi.2, ht.2,
      applyBody_shape none bs]
    simp only [blockShape, hi.1, ht.1]

end

end apply


end RefToReg

open RefToReg

/-- **Ref-to-reg keeps the graph.**  `Plan.apply` keeps every block's label and every edge's
target, in every body, regions included, in order.  The rewrite adds block parameters and edge
arguments, removes instructions that have no edges and no regions, and replaces uses of
values. -/
theorem Func.edgeShape_apply {env : Env Unit} [base ≼ env] {α : Type} (P : Plan env)
    (S : Std.HashMap Label CMap) (fn : Func env α) :
    edgeShape (P.apply S fn).blocks.toList = edgeShape fn.blocks.toList := by
  simp only [Plan.apply]
  rw [Func.edgeShape_mapUses]
  exact applyBody_shape P S _ (some {}) fn.blocks.toList

/-! ## What the check gives -/

namespace RefToReg.Plan

variable {env : Env Unit} [base ≼ env] {α : Type} {P : Plan env} {S : Starts} {fn : Func env α}

/-- A checked plan meets the rules about the walk's events: a body's entry takes nothing new,
each edge passes what its target expects, and each removed read is replaced by its cell's
content. -/
private theorem events_of_check (h : P.check S fn = true) :
    ((walk P S.maps fn).all fun
      | .entry l => (P.block l).carried.isEmpty && (P.block l).fixed.isEmpty
      | _ => true) = true ∧
    ((walk P S.maps fn).all fun
      | .edge m k => P.edgeOk m k
      | _ => true) = true ∧
    ((walk P S.maps fn).all fun
      | .read r c v => !P.promoted.contains c || (v.isSome && P.sigma.get? r == v)
      | _ => true) = true := by
  simp only [check, rules, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  obtain ⟨_, _, _, _, h₅, h₆, h₇, _⟩ := h
  exact ⟨h₅, h₆, h₇⟩

/-- In a checked plan, each removed read is replaced by the content its cell has at the read:
for a `refGet` of a promoted cell `c` with result `r`, the walk knows `c`'s content `u`, and
`sigma` replaces `r` by `u`. -/
theorem check_read (h : P.check S fn = true) {r c : ValId} {v : Option ValId}
    (he : Event.read r c v ∈ walk P S.maps fn) (hc : c ∈ P.promoted) :
    ∃ u, v = some u ∧ P.sigma.get? r = some u := by
  have hr := List.all_eq_true.mp (events_of_check h).2.2 _ he
  have hc₁ : P.promoted.contains c = true := Std.HashSet.mem_iff_contains.mp hc
  simp only [hc₁, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hr
  obtain ⟨hs, hl⟩ := hr
  obtain ⟨u, rfl⟩ := Option.isSome_iff_exists.mp hs
  exact ⟨u, rfl, hl⟩

/-- In a checked plan, each edge passes what its target's plan expects: the edge leaves from
where the content map is `m`, and `edgeOk` holds. -/
theorem check_edge (h : P.check S fn = true) {m : CMap} {k : Target.Raw}
    (he : Event.edge m k ∈ walk P S.maps fn) : P.edgeOk m k = true :=
  List.all_eq_true.mp (events_of_check h).2.1 _ he

/-- In a checked plan, a body's entry block takes no new parameter and no fixed content. -/
theorem check_entry (h : P.check S fn = true) {l : Label} (he : Event.entry l ∈ walk P S.maps fn) :
    (P.block l).carried = [] ∧ (P.block l).fixed = [] := by
  have := List.all_eq_true.mp (events_of_check h).1 _ he
  simpa [List.isEmpty_iff] using this

end RefToReg.Plan

namespace RefToReg

variable {env : Env Unit} [base ≼ env] {α : Type}

/-- The walk's content map after `is` is `View.step` folded over them. -/
theorem walkInstrs_snd (V : View) : ∀ (m : CMap) (is : List (Instruction env α)),
    (walkInstrs V m is).2 = is.foldl V.step m
  | _, [] => rfl
  | m, i :: is => by
    rw [walkInstrs, List.foldl_cons]
    exact walkInstrs_snd V (V.step m i) is

/-- The rewrite made `k₁` from an edge of the events `evs`. -/
@[expose] def FromWalk (P : Plan env) (evs : List Event) (k₁ : Target.Raw) : Prop :=
  ∃ m k, Event.edge m k ∈ evs ∧ k₁ = P.edge m k

section
variable (P : Plan env) (S : Std.HashMap Label CMap) (D : Decls env α)

/-- The plan's walk steps as the plan does, so that `simp` sees one form of the step. -/
@[simp] private theorem view_step (m : CMap) (i : Instruction env α) :
    (P.view S).step m i = P.step m i := rfl

omit [base ≼ env] in
/-- `edgesOf` of two lists is the edges of each. -/
private theorem edgesOf_append (a b : List (Block env α)) :
    edgesOf (a ++ b) = edgesOf a ++ edgesOf b := by
  simp [edgesOf]

mutual
/-- Each edge of rewritten instructions, or of the blocks nested in them, was made from an
edge of their walk. -/
private theorem applyInstrs_from : ∀ (m : CMap) (is : List (Instruction env α)) (k₁ : Target.Raw),
    (k₁ ∈ (applyInstrs P S D m is).flatMap (·.succs.toList) ∨
      k₁ ∈ edgesOf (Instruction.nestedBlocksList (applyInstrs P S D m is))) →
    FromWalk P (walkInstrs (P.view S) m is).1 k₁
  | _, [], _, h => by simp [applyInstrs, edgesOf, Instruction.nestedBlocksList] at h
  | m, i :: is, k₁, h => by
    have ih := applyInstrs_from (P.step m i) is k₁
    rw [walkInstrs]
    simp only
    rw [applyInstrs] at h
    split at h
    · rename_i hd
      obtain ⟨-, h₂, h₃⟩ := plain_shape (ys := applyInstrs P S D (P.step m i) is)
        (fun x hx => Decls.extra_plain hx)
      rw [h₂, h₃] at h
      have : FromWalk P (walkInstrs (P.view S) (P.step m i) is).1 k₁ := ih h
      obtain ⟨mm, kk, hm, rfl⟩ := this
      exact ⟨mm, kk, by simp [hm], rfl⟩
    split at h
    · have : FromWalk P (walkInstrs (P.view S) (P.step m i) is).1 k₁ := ih h
      obtain ⟨mm, kk, hm, rfl⟩ := this
      exact ⟨mm, kk, by simp [hm], rfl⟩
    · simp only [List.flatMap_cons, Instruction.nestedBlocksList, edgesOf_append,
        List.mem_append] at h
      rcases h with (h | h) | (h | h)
      · -- an edge of the kept instruction
        have hi := applyInstr_succ (m.drop (instrWrites i)) i k₁ h
        obtain ⟨kk, hk, rfl⟩ := hi
        exact ⟨_, kk, by simp [Array.mem_toList_iff.mp hk], rfl⟩
      · obtain ⟨mm, kk, hm, rfl⟩ := ih (Or.inl h)
        exact ⟨mm, kk, by simp [hm], rfl⟩
      · obtain ⟨mm, kk, hm, rfl⟩ := applyInstr_from (m.drop (instrWrites i)) i k₁ h
        exact ⟨mm, kk, by simp [hm], rfl⟩
      · obtain ⟨mm, kk, hm, rfl⟩ := ih (Or.inr h)
        exact ⟨mm, kk, by simp [hm], rfl⟩

/-- Each edge of a rewritten instruction is one of its edges, rewritten. -/
private theorem applyInstr_succ : ∀ (m : CMap) (i : Instruction env α) (k₁ : Target.Raw),
    k₁ ∈ (applyInstr P S D m i).succs.toList → ∃ k ∈ i.succs.toList, k₁ = P.edge m k
  | _, .const .., _, h => by simp [applyInstr, Instruction.succs] at h
  | m, .apply _ _ _ _ _ succs ⟨regions⟩, k₁, h => by
    simp only [applyInstr, Instruction.succs, Array.toList_map, List.mem_map] at h
    obtain ⟨k, hk, rfl⟩ := h
    exact ⟨k, by simpa [Instruction.succs] using hk, rfl⟩

/-- Each edge of the blocks nested in a rewritten instruction was made from an edge of the
walk of its regions. -/
private theorem applyInstr_from : ∀ (m : CMap) (i : Instruction env α) (k₁ : Target.Raw),
    k₁ ∈ edgesOf (applyInstr P S D m i).nestedBlocks → FromWalk P (walkInstrRegions (P.view S) m i) k₁
  | _, .const .., _, h => by simp [applyInstr, Instruction.nestedBlocks, edgesOf] at h
  | m, .apply _ _ _ _ _ succs ⟨regions⟩, k₁, h => by
    simp only [applyInstr, Instruction.nestedBlocks] at h
    exact applyRegions_from m regions k₁ h

/-- Each edge of rewritten regions was made from an edge of their walk. -/
private theorem applyRegions_from : ∀ (m : CMap) (rs : List (Region env α)) (k₁ : Target.Raw),
    k₁ ∈ edgesOf (Region.blocksList (applyRegions P S D m rs)) →
      FromWalk P (walkRegions (P.view S) m rs) k₁
  | _, [], _, h => by simp [applyRegions, Region.blocksList, edgesOf] at h
  | m, ⟨⟨blocks⟩⟩ :: rs, k₁, h => by
    simp only [applyRegions, Region.blocksList, edgesOf_append, List.mem_append] at h
    rw [walkRegions]
    rcases h with h | h
    · obtain ⟨mm, kk, hm, rfl⟩ := applyBody_from (some m) blocks k₁ h
      exact ⟨mm, kk, by simp [hm], rfl⟩
    · obtain ⟨mm, kk, hm, rfl⟩ := applyRegions_from m rs k₁ h
      exact ⟨mm, kk, by simp [hm], rfl⟩

/-- Each edge of a rewritten body, nested blocks included, was made from an edge of its walk. -/
private theorem applyBody_from :
    ∀ (entry : Option CMap) (bs : List (Block env α)) (k₁ : Target.Raw),
    k₁ ∈ edgesOf (Block.withNestedList (applyBody P S D entry bs)) →
    FromWalk P (walkBody (P.view S) entry bs) k₁
  | _, [], _, h => by simp [applyBody, Block.withNestedList, edgesOf] at h
  | entry, ⟨l, ps, ⟨instrs⟩, t, info⟩ :: bs, k₁, h => by
    have key : ∀ m₀ : CMap, entry.getD ((P.view S).entryMap l) = m₀ →
        (walkBody (P.view S) entry (⟨l, ps, ⟨instrs⟩, t, info⟩ :: bs) =
          (match entry with | some _ => [Event.entry l] | none => []) ++
          (walkInstrs (P.view S) m₀ instrs).1 ++
          t.succs.toList.map (Event.edge ((instrs.foldl P.step m₀).drop (termWrites t))) ++
          walkTermRegions (P.view S) ((instrs.foldl P.step m₀).drop (termWrites t)) t ++
          walkBody (P.view S) none bs) := by
      intro m₀ hm₀
      cases entry <;>
        (simp only [Option.getD] at hm₀; subst hm₀; simp only [walkBody, walkInstrs_snd]; rfl)
    rw [key _ rfl]
    simp only [applyBody, Block.withNestedList, edgesOf, List.flatMap_cons, List.mem_append] at h
    rw [← edgesOf, edgesOf_append, edgesOf_append] at h
    simp only [List.mem_append] at h
    rcases h with (h | h) | ((h | h) | h)
    · obtain ⟨mm, kk, hm, rfl⟩ := applyInstrs_from _ instrs k₁ (Or.inl h)
      exact ⟨mm, kk, by simp [hm], rfl⟩
    · obtain ⟨_, _, _, _, succs, ⟨regions⟩⟩ := t
      simp only [applyTerm, Terminator.succs, Array.toList_map, List.mem_map] at h
      obtain ⟨kk, hk, rfl⟩ := h
      exact ⟨_, kk, by simp [Terminator.succs, Array.mem_toList_iff.mp hk], rfl⟩
    · obtain ⟨mm, kk, hm, rfl⟩ := applyInstrs_from _ instrs k₁ (Or.inr h)
      exact ⟨mm, kk, by simp [hm], rfl⟩
    · obtain ⟨_, _, _, _, succs, ⟨regions⟩⟩ := t
      simp only [applyTerm, Terminator.nestedBlocks] at h
      obtain ⟨mm, kk, hm, rfl⟩ := applyRegions_from _ regions k₁ h
      exact ⟨mm, kk, by simp [walkTermRegions, hm], rfl⟩
    · obtain ⟨mm, kk, hm, rfl⟩ := applyBody_from none bs k₁ h
      exact ⟨mm, kk, by simp [hm], rfl⟩

end
end
/-- `insertAt` of nothing changes nothing. -/
private theorem insertAt_nil {β : Type} (a : Array β) (i : Nat) : insertAt a i [] = a := by
  simp [insertAt]

/-- A checked plan keeps the parameters of the function's entry block: the first block of
`P.apply S.maps fn` takes the same parameters as the first block of `fn`, since a body's entry
takes no new parameter. -/
theorem Plan.entryBlockParams_apply (P : Plan env) (S : Starts) (fn : Func env α)
    (h : P.check S fn = true) :
    (P.apply S.maps fn).blocks.toList.head?.map (·.params) =
      fn.blocks.toList.head?.map (·.params) := by
  rcases hfn : fn with ⟨name, params, ret, ext, ⟨bs⟩, contract, names, info⟩
  cases bs with
  | nil => simp [Plan.apply, applyBody, Func.mapUses, Block.mapUsesList]
  | cons b bs =>
    obtain ⟨l, ps, ⟨instrs⟩, t, binfo⟩ := b
    have he : Event.entry l ∈ walk P S.maps fn := by
      subst hfn; simp [walk, walkBody]
    have hce := Plan.check_entry h he
    subst hfn
    simp [Plan.apply, applyBody, Func.mapUses, Block.mapUsesList, Block.mapUses, hce.1,
      insertAt_nil]

/-- The rewrite keeps the function's parameters. -/
@[simp] theorem Plan.params_apply (P : Plan env) (S : Std.HashMap Label CMap)
    (fn : Func env α) : (P.apply S fn).params = fn.params := rfl

/-- The rewrite keeps whether the function is extern. -/
@[simp] theorem Plan.extern_apply (P : Plan env) (S : Std.HashMap Label CMap)
    (fn : Func env α) : (P.apply S fn).extern = fn.extern := rfl

/-- The rewrite keeps the function's contract: its clauses and its frames. -/
@[simp] theorem Plan.contract_apply (P : Plan env) (S : Std.HashMap Label CMap)
    (fn : Func env α) : (P.apply S fn).contract = fn.contract := rfl

/-- A checked plan keeps the rule that a defined function's entry block takes exactly the
function's parameters (`Func.WF.entryParams`): if `fn`'s entry block does, so does the entry
block of its rewrite.  The parameters stay (`Plan.params_apply`), and the entry block takes no
new one. -/
theorem Plan.entryParams_apply (P : Plan env) (S : Starts) (fn : Func env α)
    (h : P.check S fn = true)
    (hfn : fn.extern = false → ∀ b ∈ fn.blocks[0]?, b.params = fn.params) :
    (P.apply S.maps fn).extern = false →
      ∀ b ∈ (P.apply S.maps fn).blocks[0]?, b.params = (P.apply S.maps fn).params := by
  intro hext b hb
  have hkeep := Plan.entryBlockParams_apply P S fn h
  rw [← Array.getElem?_toList, ← List.head?_eq_getElem?] at hb
  rw [Option.mem_def] at hb
  rw [hb] at hkeep
  obtain ⟨b₀, hb₀, hps⟩ := Option.map_eq_some_iff.mp hkeep.symm
  have hb₀' : b₀ ∈ fn.blocks[0]? := by
    rw [← Array.getElem?_toList, ← List.head?_eq_getElem?]; exact hb₀
  simp only at hps
  rw [Plan.params_apply, ← hps]
  exact hfn hext b₀ hb₀'

/-- A checked plan has no plan for a block that is not in `fn`'s body. -/
private theorem blocks_of_check {P : Plan env} {S : Starts} {fn : Func env α}
    (h : P.check S fn = true) :
    (P.blocks.toList.all fun (l, bp) =>
      match (blockParams fn).get? l with
      | some ps => P.blockOk ps bp
      | none => false) = true := by
  simp only [Plan.check, Plan.rules, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true] at h
  exact h.2.1

/-- A checked plan leaves a function with no blocks as it is.  A well-formed extern function has
none (`Func.WF.externIff`). -/
theorem Plan.apply_noBlocks (P : Plan env) (S : Starts) (fn : Func env α)
    (h : P.check S fn = true) (hb : fn.blocks = #[]) : P.apply S.maps fn = fn := by
  have hbody : bodyBlocks fn = [] := by simp [bodyBlocks, hb, Block.withNestedList]
  have hplans : P.blocks.toList = [] := by
    have hall := blocks_of_check h
    simp only [blockParams, hbody, List.foldl_nil, Std.HashMap.get?_eq_getElem?,
      Std.HashMap.getElem?_empty, List.all_eq_true] at hall
    exact List.eq_nil_iff_forall_not_mem.mpr fun x hx => by simpa using hall x hx
  have hnone : ∀ l : List (ValId × Name), l.filter (fun _ => false) = [] := fun _ =>
    List.filter_eq_nil_iff.mpr (by simp)
  have hnames : P.newNames fn = fn.names := by
    simp [Plan.newNames, Std.HashMap.fold_eq_foldl_toList, hplans, hnone]
  obtain ⟨name, params, ret, ext, blocks, contract, names, info⟩ := fn
  simp only at hb hnames
  subst hb
  simp [Plan.apply, Func.mapUses, applyBody, Block.mapUsesList, hnames, Plan.decls, Plan.claims,
    Plan.allClaims, bodyBlocks, Block.withNestedList, pure, Except.pure, Functor.map, Except.map,
    Except.toOption, Id.run]

/-- In a checked plan, every edge of the rewritten blocks (before uses are replaced) is
`P.edge m k` for an edge `k` of the walk that leaves where the content map is `m` and passes
what its target's plan expects. -/
theorem Plan.edges_apply_ok (P : Plan env) (S : Starts) (fn : Func env α)
    (h : P.check S fn = true) (D : Decls env α) (k₁ : Target.Raw)
    (hk : k₁ ∈ edgesOf (Block.withNestedList (applyBody P S.maps D (some {}) fn.blocks.toList))) :
    ∃ m k, Event.edge m k ∈ walk P S.maps fn ∧ P.edgeOk m k = true ∧ k₁ = P.edge m k := by
  obtain ⟨m, k, he, rfl⟩ := applyBody_from P S.maps D (some {}) fn.blocks.toList k₁ hk
  exact ⟨m, k, he, Plan.check_edge h he, rfl⟩

/-- A function that `promoteWith` returns is a checked plan's rewrite of its input, with the
start maps that the check computes from the function's tree parents and the plan. -/
theorem promoteWith_ok
    {planner : Std.HashMap Label Point → Func env α → Except String (Plan env)}
    {f f₁ : Func env α} (h : promoteWith planner f = .ok f₁) :
    ∃ (parents : Std.HashMap Label Point) (P : Plan env) (S : Starts), trees f = .ok parents ∧
      P.starts parents f = .ok S ∧ P.check S f = true ∧ f₁ = P.apply S.maps f := by
  unfold promoteWith at h
  cases ht : trees f with
  | error e => simp [ht, bind, Except.bind] at h
  | ok parents =>
    cases hp : planner parents f with
    | error e => simp [ht, hp, bind, Except.bind] at h
    | ok P =>
      cases hs : P.starts parents f with
      | error e => simp [ht, hp, hs, bind, Except.bind] at h
      | ok S =>
        simp only [ht, hp, hs, bind, Except.bind] at h
        by_cases hc : P.check S f = true
        · simp only [hc, ite_true, pure, Except.pure, Except.ok.injEq] at h
          exact ⟨parents, P, S, rfl, hs, hc, h.symm⟩
        · simp only [hc] at h
          generalize List.find? _ _ = o at h
          rcases o with _ | ⟨_, _⟩ <;> simp only [Bool.false_eq_true, ite_false] at h <;> cases h

/-- **`refToRegWith`'s output is checked rewrites.**  The output keeps the module's name and its
ghosts, and each of its functions is `P.apply S.maps f` for a function `f` of the input and a
plan `P` that passes `Plan.check` with `S`, the start maps that the check computes from `f`'s
tree parents and `P`. -/
theorem refToRegWith_ok
    {planner : Std.HashMap Label Point → Func env α → Except String (Plan env)}
    {m m₁ : Module env α} (h : refToRegWith planner m = .ok m₁) :
    m₁.raw.name = m.raw.name ∧ m₁.raw.ghosts = m.raw.ghosts ∧
    ∀ f₁ ∈ m₁.raw.funcs, ∃ f ∈ m.raw.funcs, ∃ (parents : Std.HashMap Label Point)
      (P : Plan env) (S : Starts), trees f = .ok parents ∧ P.starts parents f = .ok S ∧
        P.check S f = true ∧ f₁ = P.apply S.maps f := by
  unfold refToRegWith at h
  simp only at h
  split at h
  · simp at h
  · rename_i hnone
    split at h
    · rename_i m₂ hck
      simp only [Except.ok.injEq] at h
      subst h
      unfold Module.Raw.check at hck
      split at hck
      · simp only [Except.ok.injEq] at hck
        subst hck
        refine ⟨rfl, rfl, ?_⟩
        intro f₁ hf₁
        simp only [Array.mem_filterMap, Array.mem_map] at hf₁
        obtain ⟨⟨n, r⟩, ⟨f, hf, hfr⟩, hr⟩ := hf₁
        simp only [Prod.mk.injEq] at hfr
        obtain ⟨rfl, rfl⟩ := hfr
        split at hr
        · rename_i _ _ g hg
          simp only [Option.some.injEq] at hr
          subst hr
          simp only [Prod.mk.injEq] at hg
          obtain ⟨_, hg⟩ := hg
          exact ⟨f, hf, promoteWith_ok hg⟩
        · simp at hr
      · simp at hck
    · simp at h

end RefToReg

end

end Strata.Dyn
