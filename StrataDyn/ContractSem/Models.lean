/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.ContractSem.Agree
public import StrataDyn.ContractSem.Free
public import StrataDyn.ContractSem.Link

set_option autoImplicit false

/-!
# Theories, their models, and verdicts over families of models

An environment whose operations have open or havoc results (`ResultMark`) has no single
interpretation: a model fixes each open result, and a havoc ranges over its whole type.

* **Theories** (`Theory`): an interpretation's carriers, literals, allocator and locations
  (`base`), what the theory declares at each key (`Decl`: a rule, a logical reading, an open
  operation or a havoc), a relation with the machine's values (`Rel`), and the proofs that tie
  them to the environment's marks and to its machine table: each declared key has the machine's
  shape, a rule agrees with the machine's strictly, a logical reading laxly, an open declaration
  with the machine's open rule (`OpenKeyAgree`), and a havoc with the machine's choice.
* **Models** (`Theory.Model`): a value at each open point that agrees with the fixed results; its
  interpretation (`Model.interp`) reads each declared key by its declaration, an open one by the
  model's value and a havoc by the `any` request.  A family is a set of models (`Theory.Family`);
  `Theory.full` is all of them.  `Theory.Agrees` says that every member agrees with the machine.
* **Verdicts**: per obligation (`Verified`, `Refuted`) over a family of systems, and for a whole
  module (`Theory.ModuleVerified`).
-/

namespace Strata.Dyn.ContractSem

open Exec

@[expose] public section

/-! ## Declarations -/

section
variable {I : Ty → Type} {W St : Type}

/-- **An open operation's declaration**: its operands' and result's tags, and its fixed results:
the result where it has one; elsewhere each model chooses it. -/
structure OpenDecl (I : Ty → Type) where
  args : List Ty
  ret : Ty
  fixed : Payload (args.map I) → Option (I ret)

/-- An open operation's shape: its operands and its result. -/
def OpenDecl.shape (d : OpenDecl I) : Shape := { args := d.args, ret := some d.ret }

/-- **What a theory declares at a key**: a rule, which agrees with the machine's gap for gap; a
logical reading, which agrees with the machine's rule where it gives a result and is trusted where
it has none; an open operation; or a havoc of tag `t`. -/
inductive Decl (I : Ty → Type) (W St : Type) where
  | rule (o : Op I W St)
  | logical (o : Op I W St)
  | «open» (d : OpenDecl I)
  | havoc (t : Ty)

/-- A havoc's shape: no operand, and a result of tag `t`. -/
def havocShape (t : Ty) : Shape := { args := [], ret := some t }

/-- A declaration's shape. -/
def Decl.shape : Decl I W St → Shape
  | .rule o | .logical o => o.shape
  | .open d => d.shape
  | .havoc t => havocShape t

/-- Whether a declaration, or none, fits an operation's result mark: a rule or a logical reading
fits an unmarked operation, an open declaration an open one, a havoc a havoc one. -/
def Decl.fits : Option (Decl I W St) → ResultMark → Bool
  | none, _ => true
  | some (.rule _), m | some (.logical _), m => decide (m = .none)
  | some (.open _), m => decide (m = .open)
  | some (.havoc _), m => decide (m = .havoc)

/-- An open operation's rule in a model: the pure wrapper of the model's value `val`. -/
def openOp (d : OpenDecl I) (val : Payload (d.args.map I) → I d.ret) : Op I W St :=
  { shape := d.shape, rule := .machine (.pure (Fn.ofPayload d.args val)) }

/-- A havoc's rule in a model: any value of tag `t` that holds no handle. -/
def havocOp (t : Ty) : Op I W St :=
  { shape := havocShape t, rule := .own (.vis (.inr (.any t)) .ret) }

/-- The operands that a payload of the tags `ts` is. -/
def dynsOf (ts : List Ty) (p : Payload (ts.map I)) : List (Dyn I) := (Args.ofPayload ts p).toList

end

/-! ## Agreement of open operations -/

/-- **The machine's open operation and an open declaration agree** at the key `(i, ts)`, under the
relation `R`: the machine's wrapper there has the declaration's shape and keeps no rule state; from
operands related to a payload, it stops with a gap where the declaration is open, and returns a
value related to the fixed result where it is fixed; each fixed result is the machine's at some
related operands, so that a theory fixes a result only where the machine fixes a related one; and
distinct machine operands are never related to one payload, so that a model, which gives one value
per payload, may give them distinct values. -/
def OpenKeyAgree {M : Model} {Γ : Interp} (R : Rel M Γ) (i : Nat)
    (ts : Array Ty) (d : OpenDecl Γ.I) : Prop :=
  ∃ impl : Impl Exec.Run M.at.interp M.at.W d.shape (M.at.St (i, ts)),
    wrapperAt M i ts = some ⟨d.shape, impl⟩ ∧ (M.at.St (i, ts) → False) ∧
    (∀ vs p, R.dyns vs (dynsOf d.args p) → ∃ t a, implBegin impl vs = some (t, a) ∧
      match d.fixed p with
      | none => ∃ f, t = .stop (.fault f) ∧ FaultEnd.of f = .unsupported
      | some y => ∃ x, t = .ret x ∧ R.val d.ret x y) ∧
    (∀ p y, d.fixed p = some y → ∃ vs x a, R.dyns vs (dynsOf d.args p) ∧
      implBegin impl vs = some (.ret x, a) ∧ R.val d.ret x y) ∧
    ∀ vs vs' p, R.dyns vs (dynsOf d.args p) → R.dyns vs' (dynsOf d.args p) → vs = vs'

/-! ## Theories -/

/-- **An environment as the verdicts read it**, tied to its result marks and to its machine table
`M`.

* `base`: the carriers, literals, allocator, locations and parts; it has no rules (`base_op`), so
  a run read through `base` itself ends unsupported at every application of an operation of the
  machine table; a model's interpretation gives the rules (`Theory.Model.interp`).
* `decl`: what the theory declares at each key; at a key it doesn't declare, every model's
  application ends unsupported.
* `rel`: which machine values, worlds and rule states stand for which of `base`'s.
* The same names, heads and literal tags as the machine's (`index_eq`, `head_eq`, `lits_eq`).
* `marks`: at each operation of the machine table, the declaration fits the operation's mark in
  `env`.
* `shape_eq`: each declared key has the machine operation's shape at its type arguments.
* `rule_agree`, `logical_agree`, `open_agree`, `havoc_agree`: the machine agrees strictly with each
  rule and laxly with each logical reading; and, where their tags hold no handle, with an open
  declaration as `OpenKeyAgree` says and laxly with a havoc's `any` request.
* `heads`: the heads whose values hold no handle, given free arguments (`Ty.freeBy`);
  `parts_free` checks them against `base.parts`.

A theory is meaningful only with its environment's own machine table `M`; nothing in the types ties
`M` to `env`.  The trusted parts of a theory are:

* its `parts`, and so `heads`;
* its location structure and allocator (`base`'s `Loc`, `live`, `same`, `refs`, `locTag`, `fresh`,
  `freshCaps` and `havoc`): a `live` that misses a location, or a `same` that holds between states
  that differ there, makes every `writes` frame hold;
* its logical readings where the machine gaps;
* its relation: at every tag but the unit, Booleans, refs and closures, it may read distinct
  machine values as one, which only the operands of open keys exclude; and every machine value,
  world and rule state that a run meets must have a related one, so that no machine run falls
  outside a verdict and no rule that reads the world agrees vacuously. -/
structure Theory (env : Env Unit) (M : Model) where
  base : Interp
  base_op : ∀ k, base.op k = none
  decl : (key : Nat × Array Ty) → Option (Decl base.I base.W (base.St key))
  rel : Rel M base
  index_eq : ∀ n, base.index n = M.index.find? n
  head_eq : ∀ n, base.head n = M.typeIndex.find? n
  lits_eq : base.unit = M.unit ∧ base.bool = M.bool ∧ base.int = M.int ∧ base.float = M.float ∧
    base.str = M.str
  marks : ∀ i (h : i < M.ops.size) ts, Decl.fits (decl (i, ts)) (env.markOf M.ops[i].1) = true
  shape_eq : ∀ i ts d, decl (i, ts) = some d → shapeAt M i ts = some d.shape
  heads : Nat → Bool
  parts_free : ∀ t x w, Ty.freeBy heads t = true → base.parts t x w → Ty.freeBy heads w.1 = true
  rule_agree : ∀ i ts o, decl (i, ts) = some (.rule o) → RuleKeyAgree .strict rel i ts o
  logical_agree : ∀ i ts o, decl (i, ts) = some (.logical o) →
    RuleKeyAgree .lax rel i ts o
  open_agree : ∀ i ts d, decl (i, ts) = some (.open d) →
    (d.args.all (Ty.freeBy heads) && Ty.freeBy heads d.ret) = true →
    OpenKeyAgree rel i ts d
  havoc_agree : ∀ i ts t, decl (i, ts) = some (.havoc t) → Ty.freeBy heads t = true →
    RuleKeyAgree .lax rel i ts (havocOp t)

namespace Theory

variable {env : Env Unit} {M : Exec.Model} (T : Theory env M)

/-- The tags whose values hold no handle. -/
abbrev free (t : Ty) : Bool := Ty.freeBy T.heads t

/-- Whether an open declaration's tags hold no handle. -/
abbrev openFree (d : OpenDecl T.base.I) : Bool := d.args.all T.free && T.free d.ret

/-- How the machine agrees with the theory at a key: strictly at a rule, laxly elsewhere. -/
def modeAt (key : Nat × Array Ty) : Mode :=
  match T.decl key with
  | some (.rule _) => .strict
  | _ => .lax

/-- **A model of a theory**: one value at each open point, a function of the operands that agrees
with the fixed results.  Everything else is the theory's. -/
structure Model where
  val : ∀ key d, T.decl key = some (.open d) → Payload (d.args.map T.base.I) → T.base.I d.ret
  agrees : ∀ key d h p y, d.fixed p = some y → val key d h p = y

variable {T}

/-- **A model's rule at a key**: the declared rule or logical reading; at an open key whose tags
hold no handle, the pure wrapper of the model's value; at a havoc key whose tag holds no handle,
the `any` request; elsewhere none, so an application there ends unsupported. -/
def Model.op (m : T.Model) (key : Nat × Array Ty) : Option (Op T.base.I T.base.W (T.base.St key)) :=
  match h : T.decl key with
  | none => none
  | some (.rule o) | some (.logical o) => some o
  | some (.open d) => if T.openFree d then some (openOp d (m.val key d h)) else none
  | some (.havoc t) => if T.free t then some (havocOp t) else none

/-- **A model's interpretation**: the theory's, with the model's rules. -/
def Model.interp (m : T.Model) : Interp := { T.base with op := m.op }

variable (T)

/-- A family of models. -/
abbrev Family : Type := T.Model → Prop

/-- Every model. -/
def full : T.Family := fun _ => True

/-- **Every member of the family agrees with the machine**, at every key where it has a rule, in
the mode `modeAt` gives it.  Agreement reads the theory's carriers, parts and locations, which a
model's interpretation shares; the names and heads are the machine's by `index_eq` and
`head_eq`. -/
def Agrees (fam : T.Family) : Prop :=
  ∀ m, fam m → ∀ key o, m.op key = some o → RuleKeyAgree (T.modeAt key) T.rel key.1 key.2 o

end Theory

/-! ## Verdicts -/

section
universe u v w

/-- **No owed obligation `o` fails** from an admitted entry of the system `S`. -/
def Sys.SafeAt (S : Sys.{u, v, w}) (o : S.Obl) : Prop := ∀ e, S.admitted e → S.owed o → ¬ S.fails e o

/-- **The obligation `o` is verified over a family** of systems: the family has a member, and `o`
fails in none of them. -/
def Verified {X : Type _} (fam : X → Prop) (sys : X → Sys.{u, v, w}) (o : ∀ x, (sys x).Obl) :
    Prop :=
  (∃ x, fam x) ∧ ∀ x, fam x → (sys x).SafeAt (o x)

/-- **The obligation `o` is refuted over a family**, which shows that it is not verified there: in
a member of it, `o` is owed and fails from an admitted entry.  In a module's whole program, a check
obligation fails where the run ends failed at its site, or ends unsupported there (`OwnFails`), and
a head invariant fails where it isn't true (`HeadFailsAt`).  So `Refuted` is a counterexample only
at a check that fails on a false property, or at an invariant that is false: a failed check may
also be a well-definedness failure, such as an undefined clause.  It is a counterexample to a legal
call only from an entry where the `requires` holds: the whole program also admits the entries where
the `requires` is undefined or unsupported (`Admitted`), which no legal call reaches. -/
def Refuted {X : Type _} (fam : X → Prop) (sys : X → Sys.{u, v, w}) (o : ∀ x, (sys x).Obl) :
    Prop :=
  ∃ x, fam x ∧ ∃ e, (sys x).admitted e ∧ (sys x).owed (o x) ∧ (sys x).fails e (o x)

end

section
variable {env : Env Unit} [Dyn.base ≼ env] {α : Type}

/-- **The entry's `requires` is decided**: it holds, or the first clause that doesn't hold is
defined and false; not undefined (a failure, a false assumption, a run that doesn't end, runs that
disagree), and not unsupported. -/
def ReqDecided (Γ : Interp) (Mod : Module.Raw env α) (e : Entry Γ Mod) : Prop :=
  match preVerdict Γ (den Γ Mod) e.call e.state with
  | .ok => True
  | .fails i => ∃ k : Clause env α, e.call.fn.contract.requires.toList[i]? = some k ∧
      SpecVal.bool Γ (den Γ Mod k.region ⟨e.call.vals, e.state, e.state, 0⟩ []) = .value false
  | .unsupported _ => False

/-- **Every function's clauses have the modes a well-formed module's have**: `ensures` free
exactly at externs, `requires` never free. -/
def ClauseModes (Mod : Module.Raw env α) : Prop := ∀ f ∈ Mod.funcs, Func.ClauseModesWF f

/-- Every defined function is a root. -/
def allRoots : Name → Prop := fun _ => True

namespace Theory

variable {M : Exec.Model} (T : Theory env M)

/-- **Whether an application is refused**: its operation is a claim, a verification instruction
(`InsnSig.verification`), whose rule does nothing, so that no verdict checks it; or it is open or
havoc, and the tags at its key may hold a handle, or the key has no tags or no operation of the
machine table.  The mark is read from the operation's signature, which is the environment's
(`InsnRef.mark_eq`).  A key has tags whenever `M` is the environment's own table, since such a
table gives every type a head. -/
def refusedApp {isig : InsnSig env} (r : InsnRef env isig) (ta : TypeArgs env isig.scope) : Bool :=
  isig.verification ||
  match isig.mark with
  | .none => false
  | _ =>
    match tagsOf T.base ta, M.index.find? r.name with
    | some ts, some (.impl i) =>
      match shapeAt M i ts.toArray with
      | some s => !(s.args.all T.free && s.ret.all T.free)
      | none => true
    | _, _ => true

/-- Whether a block applies a refused operation, in an instruction or its terminator. -/
def refusedIn (b : Block env α) : Bool :=
  b.instrs.toList.any (fun
    | .apply _ _ r ta _ _ _ => T.refusedApp r ta
    | .const .. => false) ||
  match b.term with
  | .apply _ r ta _ _ _ => T.refusedApp r ta

/-- Whether a block holds a claim (`InsnSig.verification`), in an instruction or its terminator.
-/
def claimIn (b : Block env α) : Bool :=
  b.instrs.toList.any Instruction.isClaim ||
  match b.term with
  | .apply (isig := σ) .. => σ.verification

/-- **Whether the module applies a refused operation**, in any block of any function, defined or
extern, at any depth: bodies, clauses, frames, binder bodies and `old` regions; or holds a claim in
a ghost's initializer or invariant.  The ghosts' regions are read only for claims: the contract
semantics runs none of them, and a ghost constant has no value, so only a claim there, which no
verdict checks, needs a refusal. -/
def refuses (Mod : Module.Raw env α) : Bool :=
  Mod.funcs.toList.any (fun f => f.allBlocks.any T.refusedIn) ||
    Mod.ghosts.toList.any fun g => (Region.blocksList g.regions).any claimIn

variable {T}

/-- A call under a model's interpretation, as a call under the theory's. -/
def Model.baseCall {Mod : Module.Raw env α} (m : T.Model) (c : Invocation m.interp Mod) :
    Invocation T.base Mod :=
  ⟨c.idx, c.lt, c.params, c.ret, c.sig, c.args⟩

/-- A call law of the theory, under a model's interpretation. -/
def Model.law {Mod : Module.Raw env α} (m : T.Model) (law : Law T.base Mod) : Law m.interp Mod :=
  fun c s v s' => law (m.baseCall c) s v s'

variable (T)

/-- **Every function's `requires` is decided** at every sound entry of it, in every member of the
family: the well-definedness of preconditions. -/
def RequiresDecided (Mod : Module.Raw env α) (fam : T.Family) : Prop :=
  ∀ m, fam m → ∀ e : Entry m.interp Mod, e.call.defined = true →
    Sound m.interp Mod e.call e.state → ReqDecided m.interp Mod e

/-- **A module is verified over a family** of the theory's models, under the call law `law` and
the head invariants `H`: no application is refused, the clauses have their modes, every
precondition is decided, the family has a member, and in every member, no owed obligation of the
whole program, every defined function a root, fails.

Its premises: the theory's trusted parts (see `Theory`); the marks of `env`: in each of the
language's implementations, an open operation's result depends only on its operands, and an open
or havoc operation gives a value of its tag and changes no state; the law, which must hold of
every reply an extern gives; that `M` is the environment's own machine table; and `H`, which says
which head invariants are owed and what each is conditional on.  `H` checks an invariant only where
every point that it is conditional on holds an invariant that is true there.  One conditional on
itself is never checked; one conditional on another goes unchecked wherever that other isn't true,
owed or not; and one conditional on a point that holds no invariant is never checked.  The whole
program reads every extern by its contract and never enters a callback from one. -/
def ModuleVerified (Mod : Module.Raw env α) (law : Law T.base Mod) (H : Heads) (fam : T.Family) :
    Prop :=
  T.refuses Mod = false ∧ ClauseModes Mod ∧ T.RequiresDecided Mod fam ∧ (∃ m, fam m) ∧
    ∀ m, fam m → ∀ o, (Whole m.interp Mod (m.law law) H allRoots).owed o →
      (Whole m.interp Mod (m.law law) H allRoots).SafeAt o

end Theory

end

end

end Strata.Dyn.ContractSem
