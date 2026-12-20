/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Core.Vocab
public import StrataDyn.Core.Accessors

set_option autoImplicit false

/-! # Values and facts, as the lowering writes them

What the conversion to Core reads off single instructions of the vocabulary
(`StrataDyn/Core/Vocab.lean`): which instructions compute a value, and how a fact stands
beside the assertion it restates.  A fact the lowering checks is an assertion then the
assumption of the same condition; with the check off it is the assumption alone, a *bare* fact.
-/

namespace Strata.Dyn.Lower

/-- Whether `i` computes a value an expression may stand for: it at most reads the state, has no
successors, does not choose its result afresh (its signature's mark is not `havoc`), and does not
make a cell (`base.refNew`, whose effect is `pure` though a run allocates it and Core states
it). -/
public def computesValue {env : Env Unit} [base ≼ env] {α : Type} (i : Instruction env α) : Bool :=
  match i with
  | .const .. => true
  | .apply _ _ r _ _ succs _ =>
    (i.effect == .pure || i.effect == .reads) && succs.isEmpty && i.mark != .havoc &&
      r.name != (Base.refNew.ref (e := env)).name

section
variable {env : Env Unit} [base ≼ env] {α : Type}

/-- Whether the instruction at `k` of `b` restates the assertion just before it: an
assumption of the condition that assertion checks, a fact asserted then assumed.  An expression reads it as the test of the condition, which is needed already. -/
public def restates (b : Block env α) (k : Nat) : Bool :=
  match k with
  | 0 => false
  | prev + 1 => match b.instrs[prev]?, b.instrs[k]? with
    | some (.apply _ _ q _ qargs _ _), some (.apply _ _ _ _ args _ _) =>
      (Core.AssertKind.of? q.name).isSome && qargs == args
    | _, _ => false

/-- Whether the instruction at `k` of `b` is a *bare* fact: an assumption of a fact that
restates no assertion, as a fact is when the lowering does not check it.  An expression reads it as
what it needs, the fact's condition, like an assertion's: its domain. -/
public def bareFact (b : Block env α) (k : Nat) : Bool :=
  match b.instrs[k]? with
  | some (.apply _ _ r ..) => Core.Justification.of? r.name == some .fact && !restates b k
  | _ => false

end

end Strata.Dyn.Lower
