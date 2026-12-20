/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Core.Vocab
public import StrataDyn.Exec.Effects
import StrataDyn.Env.WF
import StrataDyn.Exec.Table
-- `#guard` and `#eval` read the vocabulary's environment as compiled code.
meta import StrataDyn.Core.Vocab
meta import StrataDyn.Env.WF
meta import StrataDyn.Exec.Table

set_option autoImplicit false

/-!
# The vocabulary's effects, marks and rules

The conversion to Core reads an instruction as a value an expression may stand for when it at
most reads, has no successors and is not marked `havoc` (`Lower.computesValue`).  So it relies on
the vocabulary's rules: a rule that may choose is marked `havoc`, and an unmarked `pure` or
`reads` rule makes no choice, allocates nothing and updates no world.  The tests:

* every operation's effect and mark, pinned, and its mark through `Env.markOf`;
* every rule that is a tree, but those of `chooseInt` and `chooseBool`, is inert: it returns or
  stops at once, so it makes no choice, sends no request, and neither reads nor updates the world;
  so it stays within every level;
* `chooseInt` and `chooseBool` choose: within `reads`, not within `pure`;
* the rule registry gives every operation a rule that is a function of its operands, or one of
  the trees these theorems cover.
-/

namespace Strata.Dyn.Core.VocabTest

open Strata.Dyn.Exec Strata.Dyn.Exec.Effects

private abbrev V := Vocab.env

/-! ## Effects and marks -/

/-- The vocabulary's own instructions, each with its signature's effect and mark, in
declaration order: the base's are not its. -/
private def own : Array (Name × Effect × ResultMark) :=
  V.entries.filterMap fun
    | .insn (isig := σ) r => if base.get? r.name |>.isSome then none
      else some (r.name, σ.effect, σ.mark)
    | _ => none

/--
info: core.forallInt pure none
core.forallIntFree pure none
core.forallIntTrigger pure none
core.forallIntTriggers pure none
core.forallStrTrigger pure none
core.forallStrFree pure none
core.add pure none
core.sub pure none
core.mul pure none
core.div pure none
core.mod pure none
core.neg pure none
core.eq pure none
core.ne pure none
core.lt pure none
core.le pure none
core.gt pure none
core.ge pure none
core.boolNot pure none
core.boolAnd pure none
core.boolOr pure none
core.boolImplies pure none
core.boolEq pure none
core.strEq pure none
core.strConcat pure none
core.strFromInt pure none
core.assertProperty pure none
core.assertFault pure none
core.assertUnmodelled pure none
core.assumeFact pure none
core.assumeLowering pure none
core.assumeSpecification pure none
core.assumeDowncast pure none
core.initial reads havoc
core.chooseInt reads havoc
core.chooseBool reads havoc
core.choose reads havoc
core.havocState writes none
core.isOk pure none
core.getOk_value pure none
core.isError pure none
core.getError_err pure none
core.atCall reads none
core.callState reads none
core.same pure none
core.allocated reads none
core.noLoc pure none
core.objLoc pure none
core.anyLoc pure none
core.mapSelect pure none
core.mapUpdate pure none
core.seqEmpty pure none
core.seqLength pure none
core.seqSelect pure none
core.seqUpdate pure none
core.seqBuild pure none
core.seqContains pure none
core.kept reads none
core.keptFrozen reads none
-/
#guard_msgs in
#eval do
  for (n, e, m) in own do
    IO.println s!"{n.escaped.drop 1} {(repr e).pretty.drop "Strata.Dyn.Effect.".length} \
      {(repr m).pretty.drop "Strata.Dyn.ResultMark.".length}"

-- The environment declares each with its signature's mark.
#guard own.all fun (n, _, m) => V.markOf n == m

/-! ## The rules

A rule that is a function of its operands has no tree: its wrapper is `Impl.pure`.  Every other
rule is a tree, at any requests and exits. -/

/-- A tree that returns or stops at once: it makes no choice, sends no request, and neither reads
nor updates the world. -/
def Inert {ε : Eff} {E α : Type} : Sem ε E α → Prop
  | .ret _ | .stop _ => True
  | _ => False

/-- An inert tree stays within every level, under the post-condition that always holds. -/
theorem Inert.within {I : Ty → Type} {σ : Type} [Store σ] {W St : Type}
    {rs : List (List Ty × Ty)} {ps : List (List Ty)} {S R : Type} (sp : WorldSpec W St) (s : St)
    (e : Level) (N : Cells) {t : Tree I σ W rs ps S R} (ht : Inert t) :
    Within sp s e (fun _ _ => True) N t := by
  cases t <;> simp_all [Inert, Within]

section
variable {ε : Eff} {E : Type}

open VocabRules

/-- The quantifiers are gaps. -/
theorem inert_quantifiers {a b : Type} (body : Exec.Region ε [Int] Bool)
    (tr : Exec.Region ε [Int] a) (tr' : Exec.Region ε [Int] b) (sbody : Exec.Region ε [String] Bool)
    (str : Exec.Region ε [String] a) :
    Inert (forallInt (E := E) body) ∧ Inert (forallIntFree (E := E) body) ∧
      Inert (forallIntTrigger (E := E) body tr) ∧ Inert (forallIntTriggers (E := E) body tr tr') ∧
      Inert (forallStrTrigger (E := E) sbody str) ∧ Inert (forallStrFree (E := E) sbody str) :=
  ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

/-- An assertion returns or fails, and an assumption returns or blocks. -/
theorem inert_checks (c : Bool) :
    Inert (assertProperty (ε := ε) (E := E) c) ∧ Inert (assertFault (ε := ε) (E := E) c) ∧
      Inert (assertUnmodelled (ε := ε) (E := E) c) ∧ Inert (assumeFact (ε := ε) (E := E) c) ∧
      Inert (assumeLowering (ε := ε) (E := E) c) ∧
      Inert (assumeSpecification (ε := ε) (E := E) c) ∧
      Inert (assumeDowncast (ε := ε) (E := E) c) := by
  cases c <;> exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

/-- The havocs of a value of any type and of the state, and `initial`, are gaps. -/
theorem inert_gaps {a : Type} :
    Inert (initial (ε := ε) (E := E) (a := a)) ∧ Inert (choose (ε := ε) (E := E) (A := a)) ∧
      Inert (havocState (ε := ε) (E := E)) :=
  ⟨trivial, trivial, trivial⟩

/-- A field of `Except` returns it or fails. -/
theorem inert_except {e a : Type} (v : Except e a) :
    Inert (getOk_value (ε := ε) (E := E) v) ∧ Inert (getError_err (ε := ε) (E := E) v) := by
  cases v <;> exact ⟨trivial, trivial⟩

/-- A sequence's read and update return or fail; its membership is a gap. -/
theorem inert_seqs {a : Type} (s : Array a) (i : Int) (x : a) :
    Inert (seqSelect (ε := ε) (E := E) s i) ∧ Inert (seqUpdate (ε := ε) (E := E) s i x) ∧
      Inert (seqContains (ε := ε) (E := E) s x) := by
  refine ⟨?_, ?_, trivial⟩
  · unfold seqSelect; split <;> trivial
  · unfold seqUpdate; split <;> trivial

/-- The contracts' operations and the checks of what a body keeps are gaps. -/
theorem inert_contracts {a : Type} (v w : a) :
    Inert (atCall (ε := ε) (E := E) v) ∧ Inert (callState (ε := ε) (E := E)) ∧
      Inert (same (ε := ε) (E := E) v w) ∧ Inert (allocated (ε := ε) (E := E) v) ∧
      Inert (noLoc (ε := ε) (E := E)) ∧ Inert (objLoc (ε := ε) (E := E) v) ∧
      Inert (anyLoc (ε := ε) (E := E)) ∧ Inert (kept (ε := ε) (E := E)) ∧
      Inert (keptFrozen (ε := ε) (E := E)) :=
  ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

end

/-- `chooseInt` and `chooseBool` choose: they stay within `reads`, but not within `pure`. -/
theorem choosers_within {I : Ty → Type} {σ : Type} [Store σ] {W St : Type}
    {rs : List (List Ty × Ty)} {ps : List (List Ty)} {S : Type} (sp : WorldSpec W St) (s : St)
    (N : Cells) :
    Within sp s .reads (fun _ _ => True) N
        (VocabRules.chooseInt : Tree I σ W rs ps S Int) ∧
      Within sp s .reads (fun _ _ => True) N
        (VocabRules.chooseBool : Tree I σ W rs ps S Bool) ∧
      ¬ Within sp s .pure (fun _ _ => True) N
        (VocabRules.chooseInt : Tree I σ W rs ps S Int) ∧
      ¬ Within sp s .pure (fun _ _ => True) N
        (VocabRules.chooseBool : Tree I σ W rs ps S Bool) := by
  refine ⟨⟨by decide, fun _ => trivial⟩, ⟨by decide, fun _ => trivial⟩, fun h => h.1 rfl,
    fun h => h.1 rfl⟩

/-! ## Coverage -/

/-- The rules that are trees, each covered by a theorem above. -/
private def trees : List Lean.Name :=
  [``VocabRules.forallInt, ``VocabRules.forallIntFree, ``VocabRules.forallIntTrigger,
    ``VocabRules.forallIntTriggers, ``VocabRules.forallStrTrigger, ``VocabRules.forallStrFree,
    ``VocabRules.assertProperty, ``VocabRules.assertFault, ``VocabRules.assertUnmodelled,
    ``VocabRules.assumeFact, ``VocabRules.assumeLowering, ``VocabRules.assumeSpecification,
    ``VocabRules.assumeDowncast, ``VocabRules.initial, ``VocabRules.choose,
    ``VocabRules.havocState, ``VocabRules.getOk_value, ``VocabRules.getError_err,
    ``VocabRules.seqSelect, ``VocabRules.seqUpdate, ``VocabRules.seqContains, ``VocabRules.atCall,
    ``VocabRules.callState, ``VocabRules.same, ``VocabRules.allocated, ``VocabRules.noLoc,
    ``VocabRules.objLoc, ``VocabRules.anyLoc, ``VocabRules.kept, ``VocabRules.keptFrozen,
    ``VocabRules.chooseInt, ``VocabRules.chooseBool]

-- The registry gives each of the vocabulary's operations a rule: a function of its operands, or
-- a tree of `trees`.  Every tree of `trees` is one of them.
open Lean Elab Command in
#guard_msgs in
#eval show CommandElabM Unit from do
  let entry ← Exec.resolveEnv (mkIdent `Strata.Dyn.Core.Vocab)
  let env ← getEnv
  let mut used : Array Lean.Name := #[]
  for o in entry.ops do
    match Exec.findSemRule? env o.fullName with
    | none => throwError "{o.envName}: no rule"
    | some r =>
      if !r.pure then
        unless trees.contains r.decl do
          throwError "{o.envName}: its rule {r.decl} is a tree that no theorem above covers"
        used := used.push r.decl
  for d in trees do
    unless used.contains d do throwError "{d} is the tree rule of no operation of the vocabulary"

-- Every tree but the two choosers is inert, and both choosers are marked `havoc`: so every
-- unmarked `pure` or `reads` rule makes no choice, allocates nothing and updates no world.
#guard own.all fun (n, _, m) =>
  ![Vocab.chooseInt.name, Vocab.chooseBool.name].contains n || m == .havoc

end Strata.Dyn.Core.VocabTest
