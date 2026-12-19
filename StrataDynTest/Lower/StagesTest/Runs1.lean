/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
meta import all StrataDynTest.Lower.StagesTest

set_option autoImplicit false

/-! # Runs of the chain's tests, part 1 of 6

The checks that run the three residual modules through the whole chain, with the definitions of
`StrataDynTest/Lower/StagesTest.lean`. The checks are split over six modules, so that Lake checks
them in parallel. -/

namespace Strata.Dyn.StagesTest

open Strata.Dyn.Exec
open Strata.Dyn.LowerTest
open Strata.Dyn.ToyCore (nm)

/--
info: program Core;

type $dyn.Closure;
datatype $dyn.type.base.Unit {
  $dyn.ctor.base.unit()
};
type $dyn.type.base.Float64;
type $dyn.type.base.Ref (a : Type);
datatype $dyn.type.base.Except ($dyn.param.0 : Type, $dyn.param.1 : Type) {
  $dyn.ctor.base.ok($dyn.field.base.ok.value : $dyn.param.1),
  $dyn.ctor.base.error($dyn.field.base.error.err : $dyn.param.0)
};
type $dyn.type.base.Loc;
datatype $dyn.type.core.Value {
  $dyn.ctor.core.integer($dyn.field.core.integer.value : int),
  $dyn.ctor.core.exceptional()
};
datatype $dyn.type.core.Completion {
  $dyn.ctor.core.completionNormal(),
  $dyn.ctor.core.completionReturn($dyn.field.core.completionReturn.value : $dyn.type.core.Value),
  $dyn.ctor.core.completionRaise($dyn.field.core.completionRaise.error : $dyn.type.core.Value),
  $dyn.ctor.core.completionBreak(),
  $dyn.ctor.core.completionContinue()
};
procedure |.gcd.gcd| (|.a#0| : $dyn.type.core.Value, |.b#0| : $dyn.type.core.Value, out result : $dyn.type.base.Except $dyn.type.core.Value $dyn.type.core.Value)
opaque cfg |.gcd.gcd!.entry#0| {
  |.gcd.gcd!.entry#0|: {
    var |.a#1| : $dyn.type.core.Value;
    var |.b#1| : $dyn.type.core.Value;
    var |.zero#0| : $dyn.type.core.Value;
    var |.x#0| : int;
    var |.x#1| : int;
    var |.x#2| : int;
    var |.x#3| : int;
    var |.m#0| : int;
    var |.r#0| : $dyn.type.core.Value;
    var |.r#1| : $dyn.type.core.Value;
    var |.k#1| : $dyn.type.core.Completion;
    var |.value#0| : $dyn.type.core.Value;
    var |.error#0| : $dyn.type.core.Value;
    var |.v#0| : $dyn.type.core.Value;
    var |.e#0| : $dyn.type.core.Value;
    var |.k#3| : $dyn.type.core.Completion;
    var |.value#1| : $dyn.type.core.Value;
    var |.error#1| : $dyn.type.core.Value;
    var |.ok#0| : ($dyn.type.base.Except $dyn.type.core.Value $dyn.type.core.Value);
    var |.err#0| : ($dyn.type.base.Except $dyn.type.core.Value $dyn.type.core.Value);
    var |.a.cell#0| : $dyn.type.core.Value := $dyn.ctor.core.exceptional;
    var |.b.cell#0| : $dyn.type.core.Value := $dyn.ctor.core.exceptional;
    var |.t.cell#0| : $dyn.type.core.Value := $dyn.ctor.core.exceptional;
    var |.a.cell#1| : $dyn.type.core.Value := $dyn.ctor.core.exceptional;
    var |.b.cell#1| : $dyn.type.core.Value := $dyn.ctor.core.exceptional;
    var |.k.cell#0| : $dyn.type.core.Completion := $dyn.ctor.core.completionNormal;
    var |.v.cell#0| : $dyn.type.core.Value := $dyn.ctor.core.exceptional;
    var |.e.cell#0| : $dyn.type.core.Value := $dyn.ctor.core.exceptional;
    var |.k.cell#1| : $dyn.type.core.Completion := $dyn.ctor.core.completionNormal;
    var |.v.cell#1| : $dyn.type.core.Value := $dyn.ctor.core.exceptional;
    var |.e.cell#1| : $dyn.type.core.Value := $dyn.ctor.core.exceptional;
    goto |.gcd.gcd!.pre#0|;
  }
  |.gcd.gcd!.pre#0|: {
    |.a.cell#0| := |.a#0|;
    |.b.cell#0| := |.b#0|;
    goto |.gcd.gcd!.head#0|;
  }
  |.gcd.gcd!.head#0|: {
    |.a#1| := |.a.cell#0|;
    |.b#1| := |.b.cell#0|;
    |.zero#0| := $dyn.ctor.core.integer(0);
    assert [|.gcd.gcd!fault.x#0|]: $dyn.type.core.Value..is$dyn.ctor.core.integer(|.b#1|);
    |.x#0| := $dyn.type.core.Value..$dyn.field.core.integer.value!(|.b#1|);
    assert [|.gcd.gcd!fault.x#1|]: $dyn.type.core.Value..is$dyn.ctor.core.integer(|.zero#0|);
    |.x#1| := $dyn.type.core.Value..$dyn.field.core.integer.value!(|.zero#0|);
    branch (!(|.x#0| == |.x#1|)) goto |.gcd.gcd!.body#0| else goto |.gcd.gcd!.normal#0|;
  }
  |.gcd.gcd!.body#0|: {
    assert [|.gcd.gcd!fault.x#2|]: $dyn.type.core.Value..is$dyn.ctor.core.integer(|.a#1|);
    |.x#2| := $dyn.type.core.Value..$dyn.field.core.integer.value!(|.a#1|);
    assert [|.gcd.gcd!fault.x#3|]: $dyn.type.core.Value..is$dyn.ctor.core.integer(|.b#1|);
    |.x#3| := $dyn.type.core.Value..$dyn.field.core.integer.value!(|.b#1|);
    assert [|.gcd.gcd!fault.u#0|]: !(|.x#3| == 0);
    |.m#0| := if |.x#3| == 0 then |.x#2| else int.mod(|.x#2|, |.x#3|);
    |.r#0| := $dyn.ctor.core.integer(|.m#0|);
    |.r#1| := $dyn.ctor.core.integer(int.add(|.m#0|, |.x#3|));
    branch (int.lt(|.x#3|, 0) && !(|.m#0| == 0)) goto |.gcd.gcd!.cases#0| else goto |.gcd.gcd!.cases#1|;
  }
  |.gcd.gcd!.cases#0|: {
    |.t.cell#0| := |.r#1|;
    goto |.gcd.gcd!.lower#0|;
  }
  |.gcd.gcd!.cases#1|: {
    |.t.cell#0| := |.r#0|;
    goto |.gcd.gcd!.lower#0|;
  }
  |.gcd.gcd!.lower#0|: {
    |.a.cell#1| := |.b#1|;
    |.b.cell#1| := |.t.cell#0|;
    goto |.gcd.gcd!.latch#0|;
  }
  |.gcd.gcd!.latch#0|: {
    |.a.cell#0| := |.a.cell#1|;
    |.b.cell#0| := |.b.cell#1|;
    goto |.gcd.gcd!.head#0|;
  }
  |.gcd.gcd!.normal#0|: {
    |.k.cell#0| := $dyn.ctor.core.completionNormal;
    goto |.gcd.gcd!.done#0|;
  }
  |.gcd.gcd!.done#0|: {
    |.k#1| := |.k.cell#0|;
    branch ($dyn.type.core.Completion..is$dyn.ctor.core.completionNormal(|.k#1|)) goto |.gcd.gcd!.after#0| else goto |.gcd.gcd!.cases#6|;
  }
  |.gcd.gcd!.cases#6|: {
    branch ($dyn.type.core.Completion..is$dyn.ctor.core.completionReturn(|.k#1|)) goto |.gcd.gcd!.cases#2| else goto |.gcd.gcd!.cases#5|;
  }
  |.gcd.gcd!.cases#2|: {
    assert [|.gcd.gcd!fault.value#0|]: $dyn.type.core.Completion..is$dyn.ctor.core.completionReturn(|.k#1|);
    |.value#0| := $dyn.type.core.Completion..$dyn.field.core.completionReturn.value!(|.k#1|);
    |.v.cell#0| := |.value#0|;
    goto |.gcd.gcd!.dead#0|;
  }
  |.gcd.gcd!.cases#5|: {
    branch ($dyn.type.core.Completion..is$dyn.ctor.core.completionRaise(|.k#1|)) goto |.gcd.gcd!.cases#3| else goto |.gcd.gcd!.cases#4|;
  }
  |.gcd.gcd!.cases#3|: {
    assert [|.gcd.gcd!fault.error#0|]: $dyn.type.core.Completion..is$dyn.ctor.core.completionRaise(|.k#1|);
    |.error#0| := $dyn.type.core.Completion..$dyn.field.core.completionRaise.error!(|.k#1|);
    |.e.cell#0| := |.error#0|;
    goto |.gcd.gcd!.dead#1|;
  }
  |.gcd.gcd!.cases#4|: {
    branch ($dyn.type.core.Completion..is$dyn.ctor.core.completionBreak(|.k#1|)) goto |.gcd.gcd!.dead#2| else goto |.gcd.gcd!.dead#3|;
  }
  |.gcd.gcd!.after#0|: {
    |.k.cell#1| := $dyn.ctor.core.completionReturn(|.a#1|);
    goto |.gcd.gcd!.post#0|;
  }
  |.gcd.gcd!.dead#0|: {
    |.v#0| := |.v.cell#0|;
    assert [|.gcd.gcd!fault^.dead#0|]: false;
    return;
  }
  |.gcd.gcd!.dead#1|: {
    |.e#0| := |.e.cell#0|;
    assert [|.gcd.gcd!fault^.dead#1|]: false;
    return;
  }
  |.gcd.gcd!.dead#2|: {
    assert [|.gcd.gcd!fault^.dead#2|]: false;
    return;
  }
  |.gcd.gcd!.dead#3|: {
    assert [|.gcd.gcd!fault^.dead#3|]: false;
    return;
  }
  |.gcd.gcd!.post#0|: {
    |.k#3| := |.k.cell#1|;
    branch ($dyn.type.core.Completion..is$dyn.ctor.core.completionNormal(|.k#3|)) goto |.gcd.gcd!.dead#4| else goto |.gcd.gcd!.cases#11|;
  }
  |.gcd.gcd!.cases#11|: {
    branch ($dyn.type.core.Completion..is$dyn.ctor.core.completionReturn(|.k#3|)) goto |.gcd.gcd!.cases#7| else goto |.gcd.gcd!.cases#10|;
  }
  |.gcd.gcd!.cases#7|: {
    assert [|.gcd.gcd!fault.value#1|]: $dyn.type.core.Completion..is$dyn.ctor.core.completionReturn(|.k#3|);
    |.value#1| := $dyn.type.core.Completion..$dyn.field.core.completionReturn.value!(|.k#3|);
    |.v.cell#1| := |.value#1|;
    goto |.gcd.gcd!.ret#0|;
  }
  |.gcd.gcd!.cases#10|: {
    branch ($dyn.type.core.Completion..is$dyn.ctor.core.completionRaise(|.k#3|)) goto |.gcd.gcd!.cases#8| else goto |.gcd.gcd!.cases#9|;
  }
  |.gcd.gcd!.cases#8|: {
    assert [|.gcd.gcd!fault.error#1|]: $dyn.type.core.Completion..is$dyn.ctor.core.completionRaise(|.k#3|);
    |.error#1| := $dyn.type.core.Completion..$dyn.field.core.completionRaise.error!(|.k#3|);
    |.e.cell#1| := |.error#1|;
    goto |.gcd.gcd!.raise#0|;
  }
  |.gcd.gcd!.cases#9|: {
    branch ($dyn.type.core.Completion..is$dyn.ctor.core.completionBreak(|.k#3|)) goto |.gcd.gcd!.dead#5| else goto |.gcd.gcd!.dead#6|;
  }
  |.gcd.gcd!.dead#4|: {
    assert [|.gcd.gcd!fault^.dead#4|]: false;
    return;
  }
  |.gcd.gcd!.ret#0|: {
    |.ok#0| := $dyn.ctor.base.ok(|.v.cell#1|);
    result := |.ok#0|;
    return;
  }
  |.gcd.gcd!.raise#0|: {
    |.err#0| := $dyn.ctor.base.error(|.e.cell#1|);
    result := |.err#0|;
    return;
  }
  |.gcd.gcd!.dead#5|: {
    assert [|.gcd.gcd!fault^.dead#5|]: false;
    return;
  }
  |.gcd.gcd!.dead#6|: {
    assert [|.gcd.gcd!fault^.dead#6|]: false;
    return;
  }
};

round trip: same text
table matches: true
dyn and core agree on 109 inputs
dyn and core agree on 109 inputs
-/
#guard_msgs in
#eval check gcd ["gcd", "gcd"] (print := true)

/--
info: round trip: same text
table matches: true
dyn and core agree on 109 inputs
dyn and core agree on 109 inputs
core on #[12, 0]: raised
core on #[0, 0]: raised
core on #[-7, 3]: returned 2
-/
#guard_msgs in
#eval check unguardedMod ["unguarded_mod", "unguarded_mod"] (inputs := [#[12, 0], #[0, 0], #[-7, 3]])

/--
info: round trip: same text
table matches: true
dyn and core agree on 109 inputs
dyn and core agree on 109 inputs
-/
#guard_msgs in
#eval check guardedMod ["guarded_mod", "guarded_mod"]

end Strata.Dyn.StagesTest
