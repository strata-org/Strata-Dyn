/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
meta import all StrataDynTest.Lower.StagesTest

set_option autoImplicit false

/-! # Runs of the chain's tests, part 6 of 6

The checks of the sections "The loop-head pass", "A run of the loop-head pass's stage" and
"Threading without a heap" of `StrataDynTest/Lower/StagesTest.lean`, which holds the definitions
that they run. The checks are split over six modules, so that Lake checks them in parallel. -/

namespace Strata.Dyn.StagesTest

open Strata.Dyn.Exec
open Strata.Dyn.LowerTest
open Strata.Dyn.ToyCore (nm)

-- An irreducible cycle has no head: its facts stay as they are, and the conversion refuses it.
/--
info: module irreducible {
  func @irreducible(%a.0 : core.Value) -> base.Except(core.Value, core.Value) {
    entry.0(%a.0 : core.Value):
      %x.0 : base.Int = core.getInteger_value(%a.0)
      %p.0 : base.Bool = core.gt(%x.0, 0)
      branch(%p.0) ^left.0(%x.0) ^right.0(%x.0)
    left.0(%l.0 : base.Int):
      %ge.0 : base.Bool = core.ge(%l.0, -100)
      %fl.0 : base.Unit = core.assertFault(%ge.0)
      %ul.0 : base.Unit = core.assumeFact(%ge.0)
      %l.1 : base.Int = core.sub(%l.0, 1)
      %more.0 : base.Bool = core.gt(%l.1, 0)
      branch(%more.0) ^right.0(%l.1) ^done.0()
    right.0(%r.0 : base.Int):
      %r.1 : base.Int = core.sub(%r.0, 1)
      %more.1 : base.Bool = core.gt(%r.1, 0)
      branch(%more.1) ^left.0(%r.1) ^done.0()
    done.0():
      %ok.0 : base.Except(core.Value, core.Value) = base.ok[core.Value, core.Value](%a.0)
      ret(%ok.0)
  }
}

monitored: false
.irreducible:.cases#3:1: a cycle through ^.left#0 has more than one entry, so no loop head dominates it and Core's verifier cannot cut it
-/
#guard_msgs in
#eval marked irreducible ["irreducible"] (arity := 1)

-- A loop without facts has no invariant.
/--
info: module count {
  func @count(%n.0 : core.Value, %m.0 : core.Value) -> base.Except(core.Value, core.Value) {
    entry.0(%n.0 : core.Value, %m.0 : core.Value):
      %x.0 : base.Int = core.getInteger_value(%n.0)
      %y.0 : base.Int = core.getInteger_value(%m.0)
      jump ^loop.0(%x.0, 0, false)
    loop.0(%i.0 : base.Int, %acc.0 : base.Int, %odd.0 : base.Bool):
      %pos.0 : base.Bool = core.gt(%i.0, 0)
      branch(%pos.0) ^step.0() ^exit.0()
    step.0():
      %i.1 : base.Int = core.sub(%i.0, 1)
      %sum.0 : base.Int = core.add(%acc.0, %i.0)
      %acc.1 : base.Int = core.add(%sum.0, %y.0)
      %odd.1 : base.Bool = core.boolNot(%odd.0)
      jump ^loop.0(%i.1, %acc.1, %odd.1)
    exit.0():
      branch(%odd.0) ^negate.0() ^keep.0()
    negate.0():
      %neg.0 : base.Int = core.neg(%acc.0)
      jump ^finish.0(%neg.0)
    keep.0():
      jump ^finish.0(%acc.0)
    finish.0(%res.0 : base.Int):
      %v.0 : core.Value = core.integer(%res.0)
      %ok.0 : base.Except(core.Value, core.Value) = base.ok[core.Value, core.Value](%v.0)
      ret(%ok.0)
  }
}

monitored: false
dyn and core agree on 109 inputs
-/
#guard_msgs in
#eval marked plainCount ["count"]

/--
info: before: exact true, on (3, -1): failed fault
after: exact false, on (3, -1): returned 3
-/
#guard_msgs in
#eval show IO Unit from do
  let m ← IO.ofExcept ((← Module.read CoreRes.env counted "t.dyn").mapError toString)
  if h : NoSuccessors m.raw then
    let before := (Lower.Stage.of m).next m h
    let after ← IO.ofExcept (before.invariants.mapError toString)
    let f := nm ["counted"]
    IO.println s!"before: exact {before.exact}, on (3, -1): {dynRun before f #[3, -1]}"
    IO.println s!"after: exact {after.exact}, on (3, -1): {dynRun after f #[3, -1]}"
  else IO.println "an instruction has successors"

/--
info: module res {
  extern func @res.ext(%x.0 : base.Int) -> base.Int
  func @res.main(%x.0 : base.Int) -> base.Int {
    entry.0(%x.0 : base.Int):
      %u.0 : base.Unit = const unit
      jump ^call.0()
    call.0():
      %y.0 : base.Int = base.callCode[[base.Int], base.Int](@res.ext, %x.0)
      ret(%y.0)
  }
}

approximate: true
converts
-/
#guard_msgs in
#eval threadRes (entries := ["main"]) "module res {
  extern func @res.ext(%x.0 : base.Int) -> base.Int
  func @res.main(%x.0 : base.Int) -> base.Int {
    entry.0(%x.0 : base.Int):
      %u.0 : base.Unit = core.havocState
      jump ^call.0()
    call.0():
      %y.0 : base.Int = base.callCode[[base.Int], base.Int](@res.ext, %x.0)
      ret(%y.0)
  }
}"

/--
info: module t {
  func @t.main() -> base.Int {
    entry.0():
      jump ^head.0()
    head.0():
      %begin.0 : base.Unit = core.callState
      %yes.0 : base.Bool = core.atCall[base.Bool](true)
      %check.0 : base.Unit = core.assertFault(%yes.0)
      %fact.0 : base.Unit = core.assumeFact(%yes.0)
      %cell.0 : base.Ref(base.Int) = base.refNew[base.Int](0)
      branch(false) ^head.0() ^out.0()
    out.0():
      ret(0)
  }
}

monitored: false
.t.main: demote: .t.main: a reference of the function is not a private cell
-/
#guard_msgs in
#eval marked (bracketHead true) ["t", "main"] (arity := 0)

/--
info: module t {
  func @t.main() -> base.Int {
    entry.0():
      jump ^head.0()
    head.0():
      %check.0 : base.Unit = base.loopInvariant {
        inv.0():
          %yes.1 : base.Bool = core.ge(1, 0)
          ret(%yes.1)
      }
      %cell.0 : base.Ref(base.Int) = base.refNew[base.Int](0)
      branch(false) ^head.0() ^out.0()
    out.0():
      ret(0)
  }
}

monitored: true
.t.main: demote: .t.main: a reference of the function is not a private cell
-/
#guard_msgs in
#eval marked (bracketHead false) ["t", "main"] (arity := 0)

end Strata.Dyn.StagesTest
