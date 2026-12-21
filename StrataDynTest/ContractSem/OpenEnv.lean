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

* `div`, whose result is open at a zero divisor, and `f`, whose result is open everywhere: their
  rules give the fixed result, or stop with a gap where it is open (`Exec.fixedOr`);
* `pick`, an integer chosen afresh at each execution, with the rule `Exec.chooseInt`;
* `eq` on integers.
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
  /-- An integer, chosen afresh at each execution. -/
  reads havoc insn pick : Int
  /-- `a = b`. -/
  pure insn eq (a b : Int) : Bool
  end ot

#dyn_types OpenTest

namespace OpenRules

open Strata.Dyn.Exec

@[expose] public section

variable {ε : Eff} {E : Type}

/-- `div`'s fixed results: `a / b` where `b ≠ 0`. -/
def divFixed (a b : Int) : Option Int := if b = 0 then none else some (a / b)

@[dyn_sem OpenTest.div] def div (a b : Int) : Sem ε E Int := fixedOr (divFixed a b)

@[dyn_sem OpenTest.f] def f (_x : Int) : Sem ε E Int := fixedOr none

@[dyn_sem OpenTest.pick] def pick : Sem ε E Int := chooseInt

@[dyn_sem OpenTest.eq] def eq (a b : Int) : Bool := a == b

end

end OpenRules

@[expose] public section
#dyn_sem_table OpenSem for OpenTest
end

end Strata.Dyn.ContractSemTest
