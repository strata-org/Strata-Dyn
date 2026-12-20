/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Env.WF
public import StrataDyn.Env
public import StrataDyn.WF
-- `Env.ofArray?` is private: the checks below evaluate it directly.
import all StrataDyn.Env
import StrataDyn.DSL
-- Also imported as `meta`: the `#guard`s run the checker and the lookups as compiled code.
meta import StrataDyn.Env
meta import StrataDyn.Env.WF
meta import StrataDyn.Base

set_option autoImplicit false

/-!
# Result marks

An instruction's result may be marked `open` (fixed per model, left open by its rule on some
inputs) or `havoc` (chosen afresh at each execution).  The tests:

* the mark each DSL keyword gives, `none` without one, and the effect and the `verification`
  mark beside it;
* `Env.markOf`, for each kind of name, and the lemmas that give a mark without a lookup;
* the shapes a mark allows, in the raw checker and against `InsnDecl.Raw.WF`;
* the DSL's refusals of a malformed mark, and of a havoc that is a verification instruction.
-/

namespace Strata.Dyn.ResultMarkTest

/-- One instruction per mark, and unmarked ones. -/
public environment Marks extends Base where
  namespace marks
  open base
  /-- `a / b`, open at a zero divisor. -/
  pure open insn div (a b : Int) : Int
  /-- An integer, chosen afresh. -/
  reads havoc insn pick : Int
  /-- A value of any type, chosen afresh. -/
  reads havoc insn any [a] : a
  /-- `x`, by its rule alone. -/
  pure insn plain (x : Int) : Int
  /-- A read of the state, unmarked. -/
  reads insn peek : Int
  /-- A terminal instruction. -/
  pure terminal insn stop
  /-- A verification instruction with an open result: the mark comes before `verification`. -/
  pure open verification insn note (x : Int) : Unit
  /-- A datatype, whose constructor and case instruction are unmarked. -/
  data Two where
    | two (x : Int)
  end marks

private abbrev E := Marks.env

/-- The name `marks.s`. -/
private def mn (s : String) : Name := .str (.str .base "marks") s

/-! ## The marks the DSL declares -/

#guard (Marks.div.sig (e := E)).mark == .open
#guard (Marks.pick.sig (e := E)).mark == .havoc
#guard (Marks.any.sig (e := E)).mark == .havoc
#guard (Marks.plain.sig (e := E)).mark == .none
#guard (Marks.peek.sig (e := E)).mark == .none
#guard (Marks.stop.sig (e := E)).mark == .none

-- A mark and `verification` are read together, and `verification` alone gives no mark.
#guard [(Marks.note.sig (e := E)).mark, (Base.declareValue.sig (e := E)).mark] == [.open, .none]
#guard [(Marks.note.sig (e := E)).verification, (Marks.note.sig (e := E)).whenRun,
    (Base.declareValue.sig (e := E)).verification] == [true, false, true]

-- The effect is the keyword's, the mark aside.
#guard [(Marks.div.sig (e := E)).effect, (Marks.pick.sig (e := E)).effect,
    (Marks.any.sig (e := E)).effect] == [.pure, .reads, .reads]

/-! ## `Env.markOf` -/

-- The environment declares each instruction with its signature's mark; a constructor, a case
-- instruction, a base instruction, a type and an undeclared name have none.
#guard ["div", "pick", "any", "plain", "peek", "stop"].map (E.markOf <| mn ·) ==
  [.open, .havoc, .havoc, .none, .none, .none]
#guard [mn "two", .str (mn "Two") "case", Base.refNew.name, mn "Two", mn "missing"].map
    E.markOf == [.none, .none, .none, .none, .none]

-- A reference gives the mark of its signature, which reduces on the literal: no lookup.
example : E.markOf (Marks.pick.ref (e := E)).name = .havoc := InsnRef.mark_eq _
example : E.markOf (Marks.div.ref (e := E)).name = .open := InsnRef.mark_eq _
example : E.markOf (Marks.Two.two.ref (e := E)).name = .none := InsnRef.mark_eq _

-- The environments are only reasoned about.
noncomputable section

/-- `pick : base.Int`, marked `havoc`. -/
private def pickSig : InsnSig base :=
  { ann := (), argTypes := #[], returnType := some Base.Int, effect := .reads, mark := .havoc }

/-- `peek : base.Int`, unmarked. -/
private def peekSig : InsnSig base :=
  { ann := (), argTypes := #[], returnType := some Base.Int, effect := .reads }

private def batch : Array (Name × InsnSig base) := #[(mn "pick", pickSig), (mn "peek", peekSig)]

/-- The batch's two names are fresh in `base` and distinct. -/
private theorem batchFresh : base.FreshNames (batch.map (·.1)) := by
  simp [batch, mn]

/-- Each operation of a batch has its own mark in the environment the batch extends. -/
example : (base.addInsns batch batchFresh).markOf (mn "pick") = .havoc :=
  Env.markOf_addInsns batch batchFresh 0
example : (base.addInsns batch batchFresh).markOf (mn "peek") = .none :=
  Env.markOf_addInsns batch batchFresh 1

end

/-! ## The shapes a mark allows

An `open` result is `pure`, with a result and no variadic, regions or successors.  A `havoc`
result is `reads`, with a result and no operands, variadic, regions or successors.  `none`
allows every shape. -/

-- Each shape against each mark: effect, operands, variadic, result, regions, successors.
#guard ResultMark.shapeOK .open .pure 2 false true 0 0
#guard ResultMark.shapeOK .havoc .reads 0 false true 0 0
#guard ResultMark.shapeOK .none .writes 3 true false 1 2
#guard !ResultMark.shapeOK .open .reads 2 false true 0 0
#guard !ResultMark.shapeOK .open .pure 2 true true 0 0
#guard !ResultMark.shapeOK .open .pure 2 false false 0 0
#guard !ResultMark.shapeOK .open .pure 2 false true 1 0
#guard !ResultMark.shapeOK .open .pure 2 false true 0 1
#guard !ResultMark.shapeOK .havoc .pure 0 false true 0 0
#guard !ResultMark.shapeOK .havoc .calls 0 false true 0 0
#guard !ResultMark.shapeOK .havoc .reads 1 false true 0 0
#guard !ResultMark.shapeOK .havoc .reads 0 true true 0 0
#guard !ResultMark.shapeOK .havoc .reads 0 false false 0 0
#guard !ResultMark.shapeOK .havoc .reads 0 false true 1 0
#guard !ResultMark.shapeOK .havoc .reads 0 false true 0 1

private def intName : Name := .str .base "Int"
private def intDecl : Decl.Raw Unit := .type { ann := (), name := intName }

/-- `bad (x : Int) : Int`, `reads` and marked `havoc`: a havoc with an operand. -/
private def havocWithArg : InsnDecl.Raw Unit :=
  { ann := (), name := .str .base "bad", argTypes := #[⟨"x", .app intName #[]⟩]
    returnType := some (.app intName #[]), effect := .reads, mark := .havoc }

/-- `bad : Int`, `writes` and marked `open`: an open result that is not `pure`. -/
private def openWrites : InsnDecl.Raw Unit :=
  { ann := (), name := .str .base "bad", argTypes := #[], returnType := some (.app intName #[]),
    mark := .open }

/-- `good : Int`, `reads` and marked `havoc`. -/
private def havocGood : InsnDecl.Raw Unit :=
  { ann := (), name := .str .base "good", argTypes := #[], returnType := some (.app intName #[]),
    effect := .reads, mark := .havoc }

-- The checker accepts the good shape, and rejects each bad one.
#guard (Env.ofArray? #[intDecl, .insn havocGood]).isSome
#guard (Env.ofArray? #[intDecl, .insn havocWithArg]).isNone
#guard (Env.ofArray? #[intDecl, .insn openWrites]).isNone

-- No resolver makes the bad ones well formed.
example (R : Name → Array Kind → Prop) : ¬ havocWithArg.WF R :=
  fun h => absurd (InsnDecl.Raw.wf_markShape h) (by decide)
example (R : Name → Array Kind → Prop) : ¬ openWrites.WF R :=
  fun h => absurd (InsnDecl.Raw.wf_markShape h) (by decide)

/-- `bad : Int`, a `reads` verification instruction marked `havoc`. -/
private def havocClaim : InsnDecl.Raw Unit :=
  { ann := (), name := .str .base "bad", argTypes := #[], returnType := some (.app intName #[]),
    effect := .reads, verification := true, mark := .havoc }

/-- The same, `pure`. -/
private def havocClaimPure : InsnDecl.Raw Unit := { havocClaim with effect := .pure }

-- A havoc is never a verification instruction: as `reads`, the verification check rejects it,
-- and as `pure`, the mark's.
#guard (Env.ofArray? #[intDecl, .insn havocClaim]).isNone
#guard (Env.ofArray? #[intDecl, .insn havocClaimPure]).isNone
example (R : Name → Array Kind → Prop) : ¬ havocClaim.WF R :=
  fun h => absurd (InsnDecl.Raw.wf_verificationOk h) (by decide)
example (R : Name → Array Kind → Prop) : ¬ havocClaimPure.WF R :=
  fun h => absurd (InsnDecl.Raw.wf_markShape h) (by decide)

/-! ## The DSL's refusals -/

/-- error: an `open` instruction is `pure` and has a result, and takes no variadic, regions or
successors -/
#guard_msgs in
public environment ErrOpenReads extends Base where
  namespace x
  open base
  reads open insn f (a : Int) : Int
  end x

/-- error: an `open` instruction is `pure` and has a result, and takes no variadic, regions or
successors -/
#guard_msgs in
public environment ErrOpenTerminal extends Base where
  namespace x
  pure open terminal insn f (a : base.Int)
  end x

/-- error: an `open` instruction is `pure` and has a result, and takes no variadic, regions or
successors -/
#guard_msgs in
public environment ErrOpenRegion extends Base where
  namespace x
  open base
  pure open insn f (&body : Int) : Int
  end x

/-- error: a `havoc` instruction is `reads` and has a result, and takes no operands, variadic,
regions or successors -/
#guard_msgs in
public environment ErrHavocArg extends Base where
  namespace x
  open base
  reads havoc insn f (a : Int) : Int
  end x

/-- error: a `havoc` instruction is `reads` and has a result, and takes no operands, variadic,
regions or successors -/
#guard_msgs in
public environment ErrHavocPure extends Base where
  namespace x
  open base
  pure havoc insn f : Int
  end x

/-- error: a `havoc` instruction is `reads` and has a result, and takes no operands, variadic,
regions or successors -/
#guard_msgs in
public environment ErrHavocVariadic extends Base where
  namespace x
  open base
  reads havoc insn f (*xs : Int) : Int
  end x

/-- error: a verification instruction is `pure`, not terminal, and has no regions or
successors -/
#guard_msgs in
public environment ErrHavocClaimReads extends Base where
  namespace x
  open base
  reads havoc verification insn f : Int
  end x

/-- error: a `havoc` instruction is `reads` and has a result, and takes no operands, variadic,
regions or successors -/
#guard_msgs in
public environment ErrHavocClaimPure extends Base where
  namespace x
  open base
  pure havoc verification insn f : Int
  end x

end Strata.Dyn.ResultMarkTest
