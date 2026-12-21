/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Base
public import StrataDyn.Exec
public import StrataDyn.Exec.Base
import StrataDyn.Env.WF
import StrataDyn.DSL

set_option autoImplicit false

/-!
# An environment with open and chosen results

`OpenTest` extends the base with a small vocabulary:

* `div`, whose result is open at a zero divisor, and `f` and `g`, whose results are open
  everywhere: their rules give the fixed result, or stop with a gap where it is open
  (`Exec.fixedOr`);
* `pick`, an integer chosen afresh at each execution, with the rule `Exec.chooseInt`;
* the havocs `pickPred`, at a type whose values are the predicates on the naturals, `pickRefs`,
  at a list of refs, and `initial`, at any type; their rules are gaps, since the machine can't
  choose such a value;
* `openRefs`, open everywhere at a list of refs;
* `safeDiv`, which fails at a zero divisor, `part`, whose rule is a gap at `0`, `eq` on
  integers and `assert`;
* the universals `forallI`, `forallGap` and the tolerant `forallT` over the integers, whose rules
  are gaps.
-/

namespace Strata.Dyn.ContractSemTest

/-- A small vocabulary with open and chosen results. -/
public environment OpenTest extends Base where
  namespace ot
  open base
  /-- `a / b`, open at `b = 0`. -/
  pure open insn div (a b : Int) : Int
  /-- A function of `x`, open everywhere. -/
  pure open insn f (x : Int) : Int
  /-- A function of `s`, open everywhere. -/
  pure open insn g (s : String) : Int
  /-- An integer, chosen afresh at each execution. -/
  reads havoc insn pick : Int
  /-- A predicate on the naturals. -/
  type Pred
  /-- A predicate, chosen afresh at each execution. -/
  reads havoc insn pickPred : Pred
  /-- A list of refs, chosen afresh at each execution. -/
  reads havoc insn pickRefs : Sequence (Ref Int)
  /-- A function of a list of refs, open everywhere. -/
  pure open insn openRefs (xs : Sequence (Ref Int)) : Int
  /-- A value of any type, chosen afresh at each execution. -/
  reads havoc insn initial [a] : a
  /-- `a / b`, a failure at `b = 0`. -/
  pure insn safeDiv (a b : Int) : Int
  /-- `x`, where `x ≠ 0`; the rule has no result at `0`. -/
  pure insn part (x : Int) : Int
  /-- `a = b`. -/
  pure insn eq (a b : Int) : Bool
  /-- A failure unless `c`. -/
  pure insn assert (c : Bool) : Unit
  /-- Whether `body` holds at every integer. -/
  pure insn forallI (&body (i : Int) : Bool) : Bool
  /-- Whether `body` holds at every integer, with no reading in the test theory. -/
  pure insn forallGap (&body (i : Int) : Bool) : Bool
  /-- Whether `body` is false at no integer: the tolerant universal. -/
  pure insn forallT (&body (i : Int) : Bool) : Bool
  end ot

#dyn_types OpenTest

/-- `ot.Pred`'s Lean type: a predicate on the naturals. -/
public structure NatPred where
  holds : Nat → Bool

attribute [dyn_type OpenTest.Pred] NatPred

namespace OpenRules

open Strata.Dyn.Exec

@[expose] public section

variable {ε : Eff} {E : Type}

/-- `div`'s fixed results: `a / b` where `b ≠ 0`. -/
def divFixed (a b : Int) : Option Int := if b = 0 then none else some (a / b)

@[dyn_sem OpenTest.div] def div (a b : Int) : Sem ε E Int := fixedOr (divFixed a b)

@[dyn_sem OpenTest.f] def f (_x : Int) : Sem ε E Int := fixedOr none

@[dyn_sem OpenTest.g] def g (_s : String) : Sem ε E Int := fixedOr none

@[dyn_sem OpenTest.pick] def pick : Sem ε E Int := chooseInt

@[dyn_sem OpenTest.pickPred] def pickPred : Sem ε E NatPred :=
  semanticGap "ot.pickPred: the machine chooses no predicate"

@[dyn_sem OpenTest.pickRefs] def pickRefs {σ : Type} [Store σ] : Sem ε E (Array (Ref σ Int)) :=
  semanticGap "ot.pickRefs: the machine chooses no list of refs"

@[dyn_sem OpenTest.openRefs]
def openRefs {σ : Type} [Store σ] (_xs : Array (Ref σ Int)) : Sem ε E Int := fixedOr none

@[dyn_sem OpenTest.initial] def initial {a : Type} : Sem ε E a :=
  semanticGap "ot.initial: the machine chooses no value of a type"

@[dyn_sem OpenTest.safeDiv] def safeDiv (a b : Int) : Sem ε E Int :=
  if b = 0 then semanticFailure "ot.safeDiv: division by zero" else pure (a / b)

@[dyn_sem OpenTest.part] def part (x : Int) : Sem ε E Int :=
  if x = 0 then semanticGap "ot.part: no result at 0" else pure x

@[dyn_sem OpenTest.eq] def eq (a b : Int) : Bool := a == b

@[dyn_sem OpenTest.assert] def assert (c : Bool) : Sem ε E Unit :=
  if c then pure () else semanticFailure "ot.assert: false condition"

@[dyn_sem OpenTest.forallI]
def forallI (_body : Exec.Region ε [Int] Bool) : Sem ε E Bool :=
  semanticGap "ot.forallI: a logical formula does not execute"

@[dyn_sem OpenTest.forallGap]
def forallGap (_body : Exec.Region ε [Int] Bool) : Sem ε E Bool :=
  semanticGap "ot.forallGap: a logical formula does not execute"

@[dyn_sem OpenTest.forallT]
def forallT (_body : Exec.Region ε [Int] Bool) : Sem ε E Bool :=
  semanticGap "ot.forallT: a logical formula does not execute"

end

end OpenRules

@[expose] public section
#dyn_sem_table OpenSem for OpenTest
end

end Strata.Dyn.ContractSemTest
