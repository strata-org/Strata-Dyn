/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
meta import all StrataDynTest.Lower.StagesTest

set_option autoImplicit false

/-! # Runs of the chain's tests, part 2 of 6

The checks of the sections "A source's loop invariant through the chain", "A source's loop invariant
in code a gap cuts off" and "The gaps a check may come after" of
`StrataDynTest/Lower/StagesTest.lean`, which holds the definitions that they run. The checks are
split over six modules, so that Lake checks them in parallel. -/

namespace Strata.Dyn.StagesTest

open Strata.Dyn.Exec
open Strata.Dyn.LowerTest
open Strata.Dyn.ToyCore (nm)

/--
info:     head.0():
      %inv.0 : base.Unit = base.loopInvariant {
        inv.0():
          %a.3 : core.Value = base.refGet[core.Value](%a.cell.0)
          %one.0 : core.Value = core.integer(1)
          %x.0 : base.Int = core.getInteger_value(%a.3)
          %x.1 : base.Int = core.getInteger_value(%one.0)
          %nonzero.0 : base.Bool = core.ne(%x.1, 0)
          %u.0 : base.Unit = core.assertFault(%nonzero.0)
          %m.1 : base.Int = core.mod(%x.0, %x.1)
          %neg.0 : base.Bool = core.lt(%x.1, 0)
          %nonexact.0 : base.Bool = core.ne(%m.1, 0)
          %fix.0 : base.Bool = core.boolAnd(%neg.0, %nonexact.0)
          %shifted.0 : base.Int = core.add(%m.1, %x.1)
          %r.0 : core.Value = core.integer(%m.1)
          %r.1 : core.Value = core.integer(%shifted.0)
          branch(%fix.0) ^cases.0() ^cases.1()
        cases.0():
          jump ^lower.0(%r.1)
        cases.1():
          jump ^lower.0(%r.0)
        lower.0(%m.0 : core.Value):
          %x.2 : base.Int = core.getInteger_value(%m.0)
          %x.3 : base.Int = core.getInteger_value(%one.0)
          %ne.1 : base.Bool = core.ne(%x.2, %x.3)
          ret(%ne.1)
      }
      %a.1 : core.Value = base.refGet[core.Value](%a.cell.0)
.gcd.gcd	.gcd.gcd!.head#0	0	.gcd.gcd!property.inv#0	source
table matches: true
agree on 110 inputs
dyn and core agree on 109 inputs
-/
#guard_msgs in
#eval sourceInvariants (gcdWith modOne) ["gcd", "gcd"]

/--
info:     head.0():
      %inv.0 : base.Unit = base.loopInvariant {
        inv.0():
          %a.3 : core.Value = base.refGet[core.Value](%a.cell.0)
          %one.0 : core.Value = core.integer(1)
          %x.0 : base.Int = core.getInteger_value(%a.3)
          %x.1 : base.Int = core.getInteger_value(%one.0)
          %nonzero.0 : base.Bool = core.ne(%x.1, 0)
          %u.0 : base.Unit = core.assertFault(%nonzero.0)
          %m.1 : base.Int = core.mod(%x.0, %x.1)
          %neg.0 : base.Bool = core.lt(%x.1, 0)
          %nonexact.0 : base.Bool = core.ne(%m.1, 0)
          %fix.0 : base.Bool = core.boolAnd(%neg.0, %nonexact.0)
          %shifted.0 : base.Int = core.add(%m.1, %x.1)
          %r.1 : core.Value = core.integer(%m.1)
          %r.2 : core.Value = core.integer(%shifted.0)
          branch(%fix.0) ^cases.0() ^cases.1()
        cases.0():
          jump ^lower.0(%r.2)
        cases.1():
          jump ^lower.0(%r.1)
        lower.0(%m.0 : core.Value):
          %x.2 : base.Int = core.getInteger_value(%m.0)
          %x.3 : base.Int = core.getInteger_value(%one.0)
          %ne.1 : base.Bool = core.ne(%x.2, %x.3)
          ret(%ne.1)
      }
      %inv.1 : base.Unit = base.loopInvariant {
        inv.1():
          %a.4 : core.Value = base.refGet[core.Value](%a.cell.0)
          %b.3 : core.Value = base.refGet[core.Value](%b.cell.0)
          %x.4 : base.Int = core.getInteger_value(%a.4)
          %x.5 : base.Int = core.getInteger_value(%b.3)
          %nonzero.1 : base.Bool = core.ne(%x.5, 0)
          %exc.1 : core.Value = core.exceptional
          branch(%nonzero.1) ^lower.2() ^cases.2()
        cases.2():
          jump ^fail.0(%exc.1)
        lower.2():
          %m.2 : base.Int = core.mod(%x.4, %x.5)
          %neg.1 : base.Bool = core.lt(%x.5, 0)
          %nonexact.1 : base.Bool = core.ne(%m.2, 0)
          %fix.1 : base.Bool = core.boolAnd(%neg.1, %nonexact.1)
          %shifted.1 : base.Int = core.add(%m.2, %x.5)
          %r.3 : core.Value = core.integer(%m.2)
          %r.4 : core.Value = core.integer(%shifted.1)
          branch(%fix.1) ^cases.3() ^cases.4()
        cases.3():
          jump ^lower.1(%r.4)
        cases.4():
          jump ^lower.1(%r.3)
        lower.1(%r.0 : core.Value):
          %h.0 : core.Value = core.integer(100)
          %x.6 : base.Int = core.getInteger_value(%r.0)
          %x.7 : base.Int = core.getInteger_value(%h.0)
          %ok.1 : base.Bool = core.ne(%x.6, %x.7)
          ret(%ok.1)
        fail.0(%exc.0 : core.Value):
          ret(false)
      }
      %a.1 : core.Value = base.refGet[core.Value](%a.cell.0)
.gcd.gcd	.gcd.gcd!.head#0	0	.gcd.gcd!property.inv#0	source
.gcd.gcd	.gcd.gcd!.head#0	1	.gcd.gcd!property.inv#1	source
table matches: true
agree on 110 inputs
dyn and core agree on 0 inputs, Core's run stops at the specification on 109
-/
#guard_msgs in
#eval sourceInvariants (gcdWith (modOne ++ modB)) ["gcd", "gcd"]

/--
info: .gcd.gcd:.inv#0:0: lower: a loop invariant applies base.old, the state at the function's call
lowers
-/
#guard_msgs in
#eval show IO Unit from do
  for old in [true, false] do
    let m ← match ← Module.read Res.env (oldA old) "t.dyn" with
      | .ok m => pure m
      | .error e => throw (.userError (toString e))
    match Lower.Pipeline.run table m with
    | .error e => IO.println (toString e)
    | .ok _ => IO.println "lowers"

-- On given inputs, the exact outcome: `gcd(12, 8)` returns `4` with the true invariant, and with
-- both, Core's run stops at the second's label at the visit that ends the loop.
/--
info: modOne: gcd(12, 8): returned 4
modOne, modB: gcd(12, 8): stopped at invariant .gcd.gcd!property.inv#1 @.gcd.gcd ^.head#0
-/
#guard_msgs in
#eval show IO Unit from do
  for (text, name) in [(gcdWith modOne, "modOne"), (gcdWith (modOne ++ modB), "modOne, modB")] do
    let .ok m ← Module.read Res.env text "t.dyn" | IO.println "unread"
    match Lower.Pipeline.toCore table m with
    | .error e => IO.println (toString e)
    | .ok (_, c) =>
      IO.ofExcept (ToyCore.premises c)
      match Convert.Exec.run c (nm ["gcd", "gcd"]) [boxed 12, boxed 8] with
      | .ok r => IO.println s!"{name}: gcd(12, 8): {seenCore r}"
      | .error e => IO.println e

-- The end of the chain finds each of the source's loop invariants: the catalog's claims of the
-- source are the copies the lowering kept, by procedure and label, an invariant in the catalog
-- with its row or a check where its block is entered by its assertion, a row without a site or of
-- no copy refused; a copy not held is refused for what it lacks, its entry, its row at its site or
-- that row's assertion.  Each program's catalog is what the conversion makes of its rows of
-- invariants but where a case changes it: an entry gone, or one for a check.
/--
info: each copy: kept
a copy dropped: .f: the source's loop invariant property.b#0 is not in the program's catalog as the source's
a copy cut off: kept
a copy checked: kept
one relabelled: .f: the source's loop invariant property.b#0 is not in the program's catalog as the source's
one without a site: .f: the catalog holds property.d#0 as the source's, which the source does not state
one of no copy: .f: the catalog holds property.d#0 as the source's, which the source does not state
a copy at another site: .f: no row of the statements table places the source's loop invariant property.c#0 at its site as the source's
its catalog entry gone: .f: the source's loop invariant property.b#0 is not in the program's catalog as the source's
its row an assumption: .f: the row of the source's loop invariant property.b#0 at its site does not assert a property
a check dropped: .f: no row of the statements table places the check of the source's loop invariant property.b#0 at its site
a check in the catalog: .f: the catalog holds property.b#0 as the source's, which the source does not state
-/
#guard_msgs in
#eval show IO Unit from do
  let row (label : String) (site : Option Nat) (supplier : Core.Supplier := .source) :
      Convert.Statement (Lower.Sited Unit) :=
    { procedure := ".f", label, role := .asserts supplier.kind, place := .invariant supplier
      origin := { info := (), site } }
  let copy (label : String) (site : Nat) (invariant : Bool := true) : Lower.SourceCopy :=
    { procedure := ".f", label, site, invariant }
  let copies := #[copy "property.a#0" 0, copy "property.b#0" 0, copy "property.c#0" 1]
  let catalogOf (statements : Array (Convert.Statement (Lower.Sited Unit))) :
      Array Convert.Invariant :=
    statements.filterMap fun st => match st.place with
      | .invariant supplier =>
        some { procedure := st.procedure, head := ".f!.head#0", index := 0, label := st.label
               supplier, origin := .empty }
      | _ => none
  let held (kept : Array Lower.SourceCopy)
      (statements : Array (Convert.Statement (Lower.Sited Unit)))
      (invariants : Array Convert.Invariant := catalogOf statements) :=
    match Lower.sourceKept kept
        { program := default, statements, state := #[], approximate := false, invariants } with
    | .ok () => "kept"
    | .error e => toString e
  let all := #[row "property.a#0" (some 0), row "property.b#0" (some 0), row "property.c#0" (some 1)]
  -- A copy the lowering cut off, and one it checks where its block is entered.
  let checked := { row "property.b#0" (some 0) with place := .command }
  let bChecked := copies.set! 1 (copy "property.b#0" 0 (invariant := false))
  for (name, kept, statements) in [
      ("each copy", copies, all),
      ("a copy dropped", copies, #[row "property.a#0" (some 0), row "property.c#0" (some 1)]),
      ("a copy cut off", copies.eraseIdx! 1, #[row "property.a#0" (some 0), row "property.c#0" (some 1)]),
      ("a copy checked", bChecked, all.set! 1 checked),
      ("one relabelled", copies, all.set! 1 (row "property.b#0" (some 0) .fact)),
      ("one without a site", copies, all.push (row "property.d#0" none)),
      ("one of no copy", copies, all.push (row "property.d#0" (some 1))),
      ("a copy at another site", copies, all.set! 2 (row "property.c#0" (some 0))),
      ("its row an assumption", copies,
        all.set! 1 { row "property.b#0" (some 0) with role := .assumes .fact }),
      ("a check dropped", bChecked, all.eraseIdx! 1)] do
    IO.println s!"{name}: {held kept statements}"
    if name == "a copy at another site" then
      IO.println s!"its catalog entry gone: {held copies all ((catalogOf all).eraseIdx! 1)}"
  IO.println s!"a check in the catalog: {held bChecked (all.set! 1 checked) (catalogOf all)}"

-- A real loop's catalog entry and its row, both gone, and its head's assertion left: the table
-- still describes the program's commands, and the end of the chain finds the invariant dropped;
-- with its row alone gone, it finds the row lacking, the entry still there.
/--
info: as converted: table ok; kept
its catalog entry and row gone: table ok; .gcd.gcd: the source's loop invariant .gcd.gcd!property.inv#0 is not in the program's catalog as the source's
its row alone gone: table ok; .gcd.gcd: no row of the statements table places the source's loop invariant .gcd.gcd!property.inv#0 at its site as the source's
-/
#guard_msgs in
#eval show IO Unit from do
  let m ← IO.ofExcept ((← Module.read Res.env (gcdWith modOne) "t.dyn").mapError toString)
  let stages ← IO.ofExcept ((Lower.Pipeline.run table m).mapError toString)
  let c ← IO.ofExcept (ToyCore.premised stages.threaded.toCore)
  let kept := Lower.sourceCopies stages.lowered.module.raw
  let verdict (c : Converted (Lower.Sited Info)) : String :=
    let table := match Lower.Audit.check c.program c.statements with
      | .ok () => "table ok"
      | .error e => toString e
    match Lower.sourceKept kept c with
    | .ok () => s!"{table}; kept"
    | .error e => s!"{table}; {e}"
  IO.println s!"as converted: {verdict c}"
  let gone := { c with
    invariants := c.invariants.filter (·.supplier != .source)
    statements := c.statements.filter (·.place != .invariant .source) }
  IO.println s!"its catalog entry and row gone: {verdict gone}"
  IO.println s!"its row alone gone: \
    {verdict { c with statements := c.statements.filter (·.place != .invariant .source) }}"

-- A consumer reads the catalog by procedure, head and position (`Lower.attribution`), so at each
-- entry's position the program's head must hold an invariant of the expression the head asserts
-- under the entry's label: a real loop's two invariants with their positions exchanged
-- are refused, every label and row as converted, as are an entry twice, an entry whose row is of
-- another supplier, and an invariant without an entry; as converted, the catalog agrees.
/--
info: as converted: ok
positions exchanged: the catalog gives .gcd.gcd!property.inv#0 as the invariant 1 at .gcd.gcd!.head#0 of .gcd.gcd, which the program's head does not hold there under that label
an entry twice: the catalog gives the invariant 0 at .gcd.gcd!.head#0 of .gcd.gcd twice
its supplier another: the catalog holds .gcd.gcd!property.inv#0 of .gcd.gcd as the fact's, which no row of the statements table places so
an entry gone: the program's invariant 1 at .gcd.gcd!.head#0 of .gcd.gcd is not in the catalog
-/
#guard_msgs in
#eval show IO Unit from do
  let m ← IO.ofExcept ((← Module.read Res.env (gcdWith (modOne ++ modB)) "t.dyn").mapError toString)
  let stages ← IO.ofExcept ((Lower.Pipeline.run table m).mapError toString)
  let c ← IO.ofExcept (ToyCore.premised stages.threaded.toCore)
  let audit (invariants : Array Convert.Invariant) : String :=
    match Lower.Audit.checkCatalog c.program c.statements invariants with
    | .ok () => "ok"
    | .error e => toString e
  let some first := c.invariants[0]? | throw (IO.userError "no invariant")
  IO.println s!"as converted: {audit c.invariants}"
  IO.println s!"positions exchanged: {audit (c.invariants.map fun i => { i with index := 1 - i.index })}"
  IO.println s!"an entry twice: {audit (c.invariants.push first)}"
  IO.println s!"its supplier another: {audit (c.invariants.set! 0 { first with supplier := .fact })}"
  IO.println s!"an entry gone: {audit c.invariants.pop}"

/--
info: converted; approximate: true
converted; approximate: false
.gcd.gcd	.gcd.gcd!.head#0	0	.gcd.gcd!property.inv#0	source
assert [|.gcd.gcd!property.inv#0|]
converted; approximate: true
assert [|.gcd.gcd!property.inv#0|]
converted; approximate: false
.gcd.gcd	.gcd.gcd!.head#0	0	.gcd.gcd!property.inv#0	source
assert [|.gcd.gcd!property.inv#0|]
-/
#guard_msgs in
#eval show IO Unit from do
  cut (gapping (nm ["res", "completionRaise"]) 1) raiseBefore
  cut table raiseBefore
  cut (gapping Res.intMod.name 2) (gcdWith notOne)
  cut table (gcdWith notOne)

/--
info: approximate: true
.t.f!fault.x#1 (command): gaps before [.t.f!unmodelled.u#0]
.t.f!fault.x#2 (command): gaps before [.t.f!unmodelled.u#0]
.t.f!unmodelled.u#0 (command): gaps before []
.t.f!fault^.body#0 (command): gaps before [.t.f!unmodelled.u#0]
.t.f!fault.x#3 (command): gaps before [.t.f!unmodelled.u#0]
.t.f!fault.x#4 (command): gaps before [.t.f!unmodelled.u#0]
.t.f!fault.u#1 (command): gaps before [.t.f!unmodelled.u#0]
approximate: false
.t.f!fault.x#1 (command): gaps before []
.t.f!fault.x#2 (command): gaps before []
.t.f!fault.x#3 (command): gaps before []
.t.f!fault.x#4 (command): gaps before []
.t.f!fault.x#5 (command): gaps before []
.t.f!fault.x#6 (command): gaps before []
.t.f!fault.u#0 (command): gaps before []
-/
#guard_msgs in
#eval show IO Unit from do
  recorded (gapping (nm ["res", "intModMayRaise"]) 2 (exits := 2)) halving
  recorded table halving

/--
info: .toy.need!fault$.toy.need$@requires.0 (precondition): gaps before [.toy.cut!unmodelled.u#0]
.toy.need!property.a#0 (command): gaps before []
.toy.cut!unmodelled.u#0 (command): gaps before []
.toy.cut!fault^.entry#0 (command): gaps before [.toy.cut!unmodelled.u#0]
.toy.need!fault$.toy.need$@requires.0 (precondition): gaps before []
.toy.need!property.a#0 (command): gaps before []
Core's run of cut: failed .toy.need!fault$.toy.need$@requires.0
Core's run of survives: returned 1
.toy.need!fault$.toy.need$@requires.0 (precondition): gaps before [.toy.cut!unmodelled.u#0]
.toy.cut!unmodelled.u#0 (command): gaps before []
.toy.cut!fault^.entry#0 (command): gaps before [.toy.cut!unmodelled.u#0]
.toy.need!fault$.toy.need$@requires.0 (precondition): gaps before []
Core's run of cut: failed .toy.need!fault$.toy.need$@requires.0
.toy.branch!unmodelled.u#0 (command): gaps before []
.toy.branch!fault^.gap#0 (command): gaps before [.toy.branch!unmodelled.u#0]
.toy.need!property$.toy.need$@requires.0 (precondition): gaps before [.toy.branch!unmodelled.u#0]
.toy.caller!property.a#0 (command): gaps before [.toy.branch!unmodelled.u#0]
.toy.need!property$.toy.need$@requires.0 (precondition): gaps before []
.toy.caller!property.a#0 (command): gaps before []
.toy.need!property.a#0 (command): gaps before []
.toy.cut!unmodelled.u#0 (command): gaps before []
.toy.cut!fault^.gap#0 (command): gaps before [.toy.cut!unmodelled.u#0]
.toy.need!property.a#0 (command): gaps before []
Core's run of need: failed .toy.need!property.a#0
Core's run of cut: failed .toy.need!property.a#0
-/
#guard_msgs in
#eval show IO Unit from do
  recordedOver true cutCall
  recordedOver false cutCall [("cut", []), ("survives", [])]
  recordedOver true madeCall
  recordedOver false madeCall [("cut", [])]
  recordedOver true afterCall
  recordedOver false afterCall
  recordedOver true intoCallee
  recordedOver false intoCallee [("need", [.int 0]), ("cut", [.bool true])]

-- A gap built without the flag approximates all the same: the table reads the gap in the function
-- it lowered (`Lower.holdsGap`), wherever its `false` may come from, the gap's block, a block before
-- it, a jump, or a loop's back edge, so the lowered stage and the program are for verification
-- only, and Core's run is refused; the twin, without the gap, is exact and runs.
/--
info: unflagged gap: lowered approximate: true; converted approximate: true; approximate: not executed
its false a block before: lowered approximate: true; converted approximate: true; approximate: not executed
its false passed by a jump: lowered approximate: true; converted approximate: true; approximate: not executed
its false carried around a loop: lowered approximate: true; converted approximate: true; approximate: not executed
no gap: lowered approximate: false; converted approximate: false; returned 4
-/
#guard_msgs in
#eval show IO Unit from do
  let m ← IO.ofExcept ((← Module.read Res.env raiseBefore "t.dyn").mapError toString)
  let raise := nm ["res", "completionRaise"]
  let unflagged := gapping raise 1 (flagged := false)
  for (name, tbl) in [("unflagged gap", unflagged),
      ("its false a block before", splitGapping raise 1 .before),
      ("its false passed by a jump", splitGapping raise 1 .jump),
      ("its false carried around a loop", splitGapping raise 1 .loop), ("no gap", table)] do
    match Lower.Pipeline.toCore tbl m with
    | .error e => IO.println s!"{name}: refused: {e}"
    | .ok (stages, c) =>
      IO.ofExcept (ToyCore.premises c)
      let run := match Convert.Exec.run c (nm ["gcd", "gcd"]) [boxed 12, boxed 8] with
        | .ok r => toString (seenCore r)
        | .error e => e
      IO.println s!"{name}: lowered approximate: {stages.lowered.approximate}; \
        converted approximate: {c.approximate}; {run}"

/--
info: assume: refused, its invariant applying .core.assumeLowering
call: refused by the lowering, its invariant applying .res.intModMayRaise
choose: refused, its invariant applying .core.choose
free: refused, its invariant applying .core.forallIntFree
twin: converted
-/
#guard_msgs in
#eval show IO Unit from do
  for (name, fill) in [("assume", some Fill.assume), ("call", some .call), ("choose", some .choose),
      ("free", some .free), ("twin", none)] do
    let m ← IO.ofExcept ((← Module.read Res.env lostHead "t.dyn").mapError toString)
    match Lower.Pipeline.toCore (filledGap fill) m with
    | .error (.chain { reason := .invariants (.notSpecInLostHead ⟨.num (.str .base "head") 0⟩ op), .. }) =>
      IO.println s!"{name}: refused, its invariant applying {op.escaped}"
    | .error (.chain { reason := .lower (.invariantWrites op), .. }) =>
      IO.println s!"{name}: refused by the lowering, its invariant applying {op.escaped}"
    | .error e => IO.println s!"{name}: refused for another reason: {e}"
    | .ok (_, c) =>
      IO.ofExcept (ToyCore.premises c)
      IO.println s!"{name}: converted"

end Strata.Dyn.StagesTest
