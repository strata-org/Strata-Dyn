/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
meta import all StrataDynTest.Lower.StagesTest

set_option autoImplicit false

/-! # Runs of the chain's tests, part 4 of 6

The checks of the section "The loop-head pass" of `StrataDynTest/Lower/StagesTest.lean`, which holds
the definitions that they run. The checks are split over six modules, so that Lake checks them in
parallel. -/

namespace Strata.Dyn.StagesTest

open Strata.Dyn.Exec
open Strata.Dyn.LowerTest
open Strata.Dyn.ToyCore (nm)

-- The twin: the stages of the loop whose fact is that `b` is an integer, which a pass writing
-- that weaker invariant would make of `byTwo`.  Core's run and the demoted stage agree on every
-- input, and on each where the source faults neither does.
/--
info: module byTwo {
  func @byTwo(%a.0 : core.Value, %b.0 : core.Value) -> base.Except(core.Value, core.Value) {
    entry.0(%a.0 : core.Value, %b.0 : core.Value):
      jump ^head.0(%a.0, %b.0)
    head.0(%a.1 : core.Value, %b.1 : core.Value):
      %fb.0 : base.Unit = base.loopInvariant {
        inv.0():
          %nonneg.1 : base.Bool = core.isInteger(%b.1)
          ret(%nonneg.1)
      }
      %x.0 : base.Int = core.getInteger_value(%b.1)
      %pos.0 : base.Bool = core.gt(%x.0, 0)
      branch(%pos.0) ^body.0() ^done.0()
    body.0():
      %y.0 : base.Int = core.sub(%x.0, 2)
      %r.0 : core.Value = core.integer(%y.0)
      jump ^head.0(%a.1, %r.0)
    done.0():
      %ok.0 : base.Except(core.Value, core.Value) = base.ok[core.Value, core.Value](%a.1)
      ret(%ok.0)
  }
}

monitored: true
.byTwo	.byTwo!.head#0	0	.byTwo!fault.fb#0	fact
they disagree on 77 inputs
#[-7, -3]: source failed fault, dyn returned -7, core returned -7
#[-7, -2]: source failed fault, dyn returned -7, core returned -7
#[-7, -1]: source failed fault, dyn returned -7, core returned -7
-/
#guard_msgs in
#eval marked byTwo ["byTwo"] (twin := byTwo.replace "%nonneg.0 : base.Bool = core.ge(%x.0, 0)"
  "%nonneg.0 : base.Bool = core.isInteger(%b.1)")

-- An assertion that restates nothing ends the items: the fact about `b` after it is no item.
-- On the input that counts down from `10 ^ 20` neither run finishes, and both runs say their fuel
-- ran out, Core's where it ran out inside an expression.
/--
info: module counted {
  func @counted(%a.0 : core.Value, %b.0 : core.Value) -> base.Except(core.Value, core.Value)
    requires "a is an integer" {
      pre.0():
        %ia.0 : base.Bool = core.isInteger(%a.0)
        ret(%ia.0)
    }
    requires "b is a natural number" {
      pre.1():
        %ib.0 : base.Bool = core.isInteger(%b.0)
        branch(%ib.0) ^int.0() ^none.0()
      int.0():
        %n.0 : base.Int = core.getInteger_value(%b.0)
        %ge.0 : base.Bool = core.ge(%n.0, 0)
        ret(%ge.0)
      none.0():
        ret(false)
    }
  {
    entry.0(%a.0 : core.Value, %b.0 : core.Value):
      jump ^head.0(%a.0, %b.0)
    head.0(%a.1 : core.Value, %b.1 : core.Value):
      %isA.0 : base.Bool = core.isInteger(%a.1)
      %fa.0 : base.Unit = core.assertProperty(%isA.0)
      %x.0 : base.Int = core.getInteger_value(%b.1)
      %nonneg.0 : base.Bool = core.ge(%x.0, 0)
      %fb.0 : base.Unit = core.assertFault(%nonneg.0)
      %ub.0 : base.Unit = core.assumeFact(%nonneg.0)
      %pos.0 : base.Bool = core.gt(%x.0, 0)
      branch(%pos.0) ^body.0() ^done.0()
    body.0():
      %y.0 : base.Int = core.sub(%x.0, 1)
      %r.0 : core.Value = core.integer(%y.0)
      jump ^head.0(%a.1, %r.0)
    done.0():
      %ok.0 : base.Except(core.Value, core.Value) = base.ok[core.Value, core.Value](%a.1)
      ret(%ok.0)
  }
}

monitored: false
dyn and core agree on 63 inputs, Core's run stops at the specification on 46
-/
#guard_msgs in
#eval marked (counted.replace "      %fa.0 : base.Unit = core.assertFault(%isA.0)
      %ua.0 : base.Unit = core.assumeFact(%isA.0)
" "      %fa.0 : base.Unit = core.assertProperty(%isA.0)
") ["counted"]

end Strata.Dyn.StagesTest
