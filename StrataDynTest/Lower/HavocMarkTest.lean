/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
-- The toys' helpers bring the reader, the conversion and Core's printer.
import StrataDynTest.Lower.ToyCore
import StrataDyn.Lower.Expression
import StrataDyn.Env.WF
import StrataDyn.DSL
import StrataDyn.Core.Admit
import StrataDyn.Lower.Invariants
-- The target below is written through the seal (`Core.Target.Seal`).
import all StrataDyn.Core.Policy
meta import StrataDynTest.Lower.ToyCore
meta import StrataDyn.Lower.Expression
meta import StrataDyn.Env.WF
meta import StrataDyn.Core.Admit
meta import StrataDyn.Lower.Invariants

set_option autoImplicit false

/-!
# The lowering reads the `havoc` mark

The conversion to Core reads an operation marked `havoc` as a choice, whatever its name: never as
a value an expression may stand for (`Lower.computesValue`, `Lower.pureExpressionOn`), and in
Core as a havoc of its result, a local declared without a value.  The tests use a target of its
own, `HavocToy`, with a marked `pick` and an unmarked `peek`, both `reads`:

* `pick` computes no value (`computesValue`) and makes no expression; `peek` does;
* so the loop-head pass (`Stage.invariants`), which reads `computesValue` too, never copies
  `pick` into a loop invariant: a fact after `pick` at a loop head stays where it is, and the same
  fact after `peek` becomes a loop invariant;
* the classifier reads `pick` and the vocabulary's four marked operations as choices, and
  `peek` as no Core form;
* the admission refuses `HavocToy` at `pick`: it admits only the vocabulary's and the target's
  generated operations, so the only havocs that reach Core are the vocabulary's four;
* so the conversion runs over `CoreToy`: `a := chooseInt; b := chooseInt; assert a == b`
  converts to two havocs and an assertion that compares them.
-/

namespace Strata.Dyn.HavocMarkTest

/-- The vocabulary, with one marked and one unmarked read of an integer. -/
private environment HavocToy extends Core.Vocab where
  namespace toy
  open base
  /-- An integer, chosen afresh at each execution. -/
  reads havoc insn pick : Int
  /-- An integer read from the state. -/
  reads insn peek : Int
  end toy

-- A target that represents no source primitive, written through the seal.
private instance : Core.Target HavocToy.env := ⟨{ primitives := #[] }, ⟨⟩⟩

/-- `pick2` compares two picks; `once` returns a pick; `read` returns a peek. -/
private def text := "module t {
  func @t.pick2() -> base.Int {
    entry.0():
      %a.0 : base.Int = toy.pick
      %b.0 : base.Int = toy.pick
      %c.0 : base.Bool = core.eq(%a.0, %b.0)
      %u.0 : base.Unit = core.assertProperty(%c.0)
      ret(0)
  }
  func @t.once() -> base.Int {
    entry.0():
      %a.0 : base.Int = toy.pick
      ret(%a.0)
  }
  func @t.read() -> base.Int {
    entry.0():
      %a.0 : base.Int = toy.peek
      ret(%a.0)
  }
}"

/-! ## Values and expressions -/

/--
info: pick2: computes [false, false, true, true, true], an expression: false
once: computes [false], an expression: false
read: computes [true], an expression: true
-/
#guard_msgs in
#eval show IO Unit from do
  let m ← IO.ofExcept ((← Module.read HavocToy.env text "t.dyn").mapError toString)
  for fn in m.raw.funcs do
    let computes := fn.blocks.toList.flatMap (·.instrs.toList.map Lower.computesValue)
    IO.println s!"{(fn.name.escaped.drop 3)}: computes {computes}, an expression: \
      {Lower.pureExpressionOn (fun _ => true) fn}"

/-! ## The classifier -/

/-- Whether the classifier reads `name` as a choice. -/
private def isChoice (name : Name) : Bool :=
  match Convert.classifyName HavocToy.env (Core.Target.policy HavocToy.env)
      (Core.Accessors.ofPolicy HavocToy.env (Core.Target.policy HavocToy.env)) #[] name with
  | .op ⟨_, .chooses⟩ => true
  | _ => false

/-- Whether the classifier gives `name` no Core form. -/
private def isOther (name : Name) : Bool :=
  match Convert.classifyName HavocToy.env (Core.Target.policy HavocToy.env)
      (Core.Accessors.ofPolicy HavocToy.env (Core.Target.policy HavocToy.env)) #[] name with
  | .other => true
  | _ => false

#guard [HavocToy.pick.name, Core.Vocab.initial.name, Core.Vocab.choose.name,
  Core.Vocab.chooseBool.name, Core.Vocab.chooseInt.name].all isChoice
#guard !isChoice HavocToy.peek.name && isOther HavocToy.peek.name
-- An unmarked operation is no choice.
#guard !isChoice Core.Vocab.add.name && !isChoice Core.Vocab.havocState.name

/-! ## The loop-head pass -/

/-- A loop whose head starts with `%a.0 = op`, then a fact about `%a.0`. -/
private def headed (op : String) : String := s!"module h \{
  func @h.loop(%n.0 : base.Int) -> base.Int \{
    entry.0(%n.0 : base.Int):
      jump ^head.0(%n.0)
    head.0(%i.0 : base.Int):
      %a.0 : base.Int = {op}
      %c.0 : base.Bool = core.ge(%a.0, 0)
      %f.0 : base.Unit = core.assertFault(%c.0)
      %u.0 : base.Unit = core.assumeFact(%c.0)
      %more.0 : base.Bool = core.gt(%i.0, 0)
      branch(%more.0) ^body.0() ^done.0()
    body.0():
      %j.0 : base.Int = core.sub(%i.0, 1)
      jump ^head.0(%j.0)
    done.0():
      ret(%i.0)
  }
}"

/-- Read `headed op`, make its head's items loop invariants (`Stage.invariants`), and print the
head and whether the stage is monitored. -/
private def markedHead (op : String) : IO Unit := do
  let m ← IO.ofExcept ((← Module.read HavocToy.env (headed op) "h.dyn").mapError toString)
  if h : NoSuccessors m.raw then
    match (Lower.Stage.first m h).invariants with
    | .error e => IO.println s!"refused: {e}"
    | .ok s =>
      let lines := (toString s.module).splitOn "\n"
      let head := lines.dropWhile (!·.startsWith "    head.0")
      for l in head.takeWhile (!·.startsWith "    body.0") do IO.println l
      IO.println s!"monitored: {s.monitored}"
  else IO.println "an instruction has successors"

-- The pass never copies a havoc into a loop invariant: `toy.pick` ends the head's leading
-- instructions, so the fact after it stays where it is, and no invariant is made.
/--
info:     head.0(%i.0 : base.Int):
      %a.0 : base.Int = toy.pick
      %c.0 : base.Bool = core.ge(%a.0, 0)
      %f.0 : base.Unit = core.assertFault(%c.0)
      %u.0 : base.Unit = core.assumeFact(%c.0)
      %more.0 : base.Bool = core.gt(%i.0, 0)
      branch(%more.0) ^body.0() ^done.0()
monitored: false
-/
#guard_msgs in
#eval markedHead "toy.pick"

-- With the unmarked `toy.peek` instead, the fact is an item of the head: it becomes a loop
-- invariant whose region computes `%a.0` again.  So the mark decides.
/--
info:     head.0(%i.0 : base.Int):
      %f.0 : base.Unit = base.loopInvariant {
        inv.0():
          %a.1 : base.Int = toy.peek
          %c.5 : base.Bool = core.ge(%a.1, 0)
          ret(%c.5)
      }
      %more.0 : base.Bool = core.gt(%i.0, 0)
      branch(%more.0) ^body.0() ^done.0()
monitored: true
-/
#guard_msgs in
#eval markedHead "toy.peek"

/-! ## The conversion -/

-- The admission refuses an operation of the target's own, a marked one too.
#guard match Core.Ref.admit HavocToy.env (Core.Target.policy HavocToy.env) with
  | .error (.unclassified n) => n == HavocToy.pick.name
  | _ => false

/-- `pick2` compares two integers, each chosen afresh. -/
private def pick2 := "module toy {
  func @toy.pick2() -> base.Int {
    entry.0():
      %a.0 : base.Int = core.chooseInt
      %b.0 : base.Int = core.chooseInt
      %c.0 : base.Bool = core.eq(%a.0, %b.0)
      %u.0 : base.Unit = core.assertProperty(%c.0)
      ret(0)
  }
}"

/--
info: procedure |.toy.pick2| (out result : int)
opaque cfg |.toy.pick2!.entry#0| {
  |.toy.pick2!.entry#0|: {
    var |.a#0| : int;
    var |.b#0| : int;
    check [|.toy.pick2!property.u#0|]: |.a#0| == |.b#0|;
    result := 0;
    return;
  }
};
-/
#guard_msgs in
#eval show IO Unit from do
  let m ← IO.ofExcept (← ToyCore.read pick2)
  match ToyCore.toCore m with
  | .error e => IO.println s!"refused: {e}"
  | .ok c =>
    let lines := (toString c.program).splitOn "\n"
    let from_ := lines.dropWhile (!·.startsWith "procedure |.toy.pick2|")
    for l in from_.take ((from_.findIdx? (· == "};")).getD 0 + 1) do IO.println l

end Strata.Dyn.HavocMarkTest
