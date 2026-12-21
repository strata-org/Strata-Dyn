/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDynTest.ContractSem.OpenEnv
public import StrataDyn.Exec.Run
import StrataDyn.DDMRead
import StrataDyn.Env.WF
-- `#eval` runs the reader and the engine as compiled code.
meta import StrataDynTest.ContractSem.OpenEnv
meta import StrataDyn.Exec.Run
meta import StrataDyn.DDMRead
meta import StrataDyn.Env.WF

set_option autoImplicit false

/-!
# Open results on the machine

The machine runs a parsed module of `OpenTest` (`StrataDynTest/ContractSem/OpenEnv.lean`): an open
operation gives its fixed result, and stops with a gap where its result is open; a havoc gives
the oracle's choice.
-/

namespace Strata.Dyn.ContractSemTest.OpenRunTest

open Strata.Dyn.Exec

#guard_msgs in
#dyn_coverage OpenTest (complete)

/-- `@m.main` returns `div(a, b)`; `@m.open` returns `f(1)`; `@m.pick` returns `pick`. -/
private def text (a b : Int) : String := s!"module m \{
  func @m.main() -> base.Int \{
    entry.0():
      %r.0 : base.Int = ot.div({a}, {b})
      ret(%r.0)
  }
  func @m.open() -> base.Int \{
    entry.0():
      %r.0 : base.Int = ot.f(1)
      ret(%r.0)
  }
  func @m.pick() -> base.Int \{
    entry.0():
      %r.0 : base.Int = ot.pick
      ret(%r.0)
  }
}"

/-- Read `text a b`, run its function `f`, and print the result as an `Int`, or the fault. -/
private def run (a b : Int) (f : String) : IO Unit := do
  match ← Module.read OpenTest.env (text a b) "t.dyn" with
  | .error e => IO.println e
  | .ok m =>
    let o := runModule OpenSem.model m (.str (.str .base "m") f) #[] 1000
    match o.result with
    | .fault f => IO.println (repr f)
    | _ => IO.println (repr (o.read? Int))

/-- info: some 2 -/
#guard_msgs in
#eval run 6 3 "main"

/-- info: Strata.Dyn.Exec.Fault.gap "an open result" -/
#guard_msgs in
#eval run 5 0 "main"

/-- info: Strata.Dyn.Exec.Fault.gap "an open result" -/
#guard_msgs in
#eval run 0 0 "open"

/-- info: some 0 -/
#guard_msgs in
#eval run 0 0 "pick"

end Strata.Dyn.ContractSemTest.OpenRunTest
