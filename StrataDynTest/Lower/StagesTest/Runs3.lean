/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
meta import all StrataDynTest.Lower.StagesTest

set_option autoImplicit false

/-! # Runs of the chain's tests, part 3 of 6

The checks of the section "The loop-head pass" of `StrataDynTest/Lower/StagesTest.lean`, which holds
the definitions that they run. The checks are split over six modules, so that Lake checks them in
parallel. -/

namespace Strata.Dyn.StagesTest

open Strata.Dyn.Exec
open Strata.Dyn.LowerTest
open Strata.Dyn.ToyCore (nm)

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
      %fa.0 : base.Unit = base.loopInvariant {
        inv.0():
          %isA.1 : base.Bool = core.isInteger(%a.1)
          ret(%isA.1)
      }
      %fb.0 : base.Unit = base.loopInvariant {
        inv.1():
          %x.1 : base.Int = core.getInteger_value(%b.1)
          %nonneg.1 : base.Bool = core.ge(%x.1, 0)
          ret(%nonneg.1)
      }
      %x.0 : base.Int = core.getInteger_value(%b.1)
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

monitored: true
.counted	.counted!.head#0	0	.counted!fault.fa#0	fact
.counted	.counted!.head#0	1	.counted!fault.fb#0	fact
dyn and core agree on 63 inputs, Core's run stops at the specification on 46
-/
#guard_msgs in
#eval marked counted ["counted"]

-- Core's run stops at the fact's invariant on every input where the source faults.
/--
info: module byTwo {
  func @byTwo(%a.0 : core.Value, %b.0 : core.Value) -> base.Except(core.Value, core.Value) {
    entry.0(%a.0 : core.Value, %b.0 : core.Value):
      jump ^head.0(%a.0, %b.0)
    head.0(%a.1 : core.Value, %b.1 : core.Value):
      %fb.0 : base.Unit = base.loopInvariant {
        inv.0():
          %x.1 : base.Int = core.getInteger_value(%b.1)
          %nonneg.1 : base.Bool = core.ge(%x.1, 0)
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
dyn and core agree on 32 inputs, Core's run stops at the specification on 77, on 77 of them at a fact's invariant where the source faults
-/
#guard_msgs in
#eval marked byTwo ["byTwo"]

end Strata.Dyn.StagesTest
