/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.ContractSem.Step

set_option autoImplicit false

/-!
# A machine rule and a reading of it that agree

An interpretation (`Interp`) reads each operation by a rule of its own.  This file says when that
rule agrees with the machine's: from related operands, the two rules' trees agree step by step.

* **Relations** (`ValRel`): which machine values, worlds and rule states stand for which of the
  interpretation's; `Rel` adds the literals' and the handles' laws for a model's machine table.
* **Agreement of trees** (`TreeAgree`), in one of two modes.  In both, where the machine returns,
  exits, fails, blocks, chooses, asks or updates, the reading does the same with related values,
  or answers a logical request in place (`eq`, `locs`), or answers the machine's choice of a number
  by its `any` request, through a value for each number (`pick`), at a tag where no value holds a
  handle (`AllNoHandle`), the only tags where the step answers it.  Where the machine stops with a
  gap, a `strict` reading stops unsupported too, and a `lax` one may do anything that can't stop
  the run (`LaxSafe`): it never blocks, never runs the operation again, and runs no region's body
  as a frame and calls no closure (`GapOK`).  A reading's answer, world or
  `any` value that no machine answer, world or number stands for leads to a tree that `GapOK`
  allows.
* **Agreement of a rule at a key** (`RuleKeyAgree`): the machine's wrapper at the key has the
  reading's shape, the rules' trees agree from related operands, and from related states when they
  run again; at operands that no machine operands are related to, the reading's tree is one that
  `GapOK` allows.

A `strict` reading is a rule: it gives a value only where the machine gives a related one.  A
`lax` reading gives a value where the machine has none: a logical reading (a quantifier's), an open
operation's value in a model, or a havoc's choice (`ContractSem/Models`).  It agrees with the
machine where the machine gives a result, and is trusted where the machine has none, both for its
value and for any state it changes there.  The relation is a `Rel`, so that agreement means
something: under a relation with no laws, any value would agree with any other.
-/

namespace Strata.Dyn.ContractSem

open Exec

@[expose] public section

/-! ## The machine's wrappers -/

/-- The machine's wrapper of operation `i` of `M` at the type arguments' tags `ts`, with its
shape, at the machine's token; none if `M` has no operation `i` or it takes another number of
type arguments. -/
def wrapperAt (M : Model) (i : Nat) (ts : Array Ty) :
    Option ((s : Shape) × Impl Exec.Run M.at.interp M.at.W s (M.at.St (i, ts))) :=
  match hk : M.ops[i]? with
  | none => none
  | some (_, o) =>
    if h : ts.size = o.typeArgc then
      some ⟨o.shape ⟨ts, h⟩, cast (congrArg (Impl Exec.Run M.at.interp M.at.W (o.shape ⟨ts, h⟩))
        (M.stateOf_eq Exec.Run hk ⟨ts, h⟩).symm) (o.fn Exec.Run ⟨ts, h⟩)⟩
    else none

/-- The shape of operation `i` of `M` at the type arguments' tags `ts`: `wrapperAt`'s, without the
wrapper. -/
def shapeAt (M : Model) (i : Nat) (ts : Array Ty) : Option Shape :=
  match M.ops[i]? with
  | none => none
  | some (_, o) => if h : ts.size = o.typeArgc then some (o.shape ⟨ts, h⟩) else none

section
variable {I : Ty → Type} {W S : Type}

/-- The tree of a pure wrapper's result, at the machine's token: return it, or exit along the
case it chose. -/
def pureTreeM : (s : Shape) → s.Pure I → s.Tree Exec.Run I W S
  | ⟨_, _, some _, _, _⟩, v => .ret v
  | ⟨_, _, none, _, _⟩, e => .stop (.jump (.exit e))

/-- A machine wrapper on the operands `vs`: its tree, and its tree on a state, as `Op.begin`
gives a reading's. -/
def implBegin {s : Shape} (impl : Impl Exec.Run I W s S) (vs : List (Dyn I)) :
    Option (s.Tree Exec.Run I W S × (S → s.Tree Exec.Run I W S)) :=
  let noAgain : S → s.Tree Exec.Run I W S :=
    fun _ => semanticFailure "a rule that does not loop ran again"
  match impl with
  | .pure f => do pure (pureTreeM s (← Shape.app? s f vs), noAgain)
  | .sem f => do pure (← Shape.app? s f vs, noAgain)
  | .loop f again => do
    let g ← Shape.app? s again vs
    pure (← Shape.app? s f vs, g)

end

/-! ## Relations -/

/-- **Which machine values, worlds and rule states stand for which of `Γ`'s**: machine values of
carriers `I`, worlds `W` and rule states `St` by key. -/
structure ValRel (I : Ty → Type) (W : Type) (St : Nat × Array Ty → Type) (Γ : Interp) where
  val : (t : Ty) → I t → Γ.I t → Prop
  world : W → Γ.W → Prop
  st : (k : Nat × Array Ty) → St k → Γ.St k → Prop

namespace ValRel

variable {I : Ty → Type} {W : Type} {St : Nat × Array Ty → Type} {Γ : Interp}
  (R : ValRel I W St Γ)

/-- Two tagged values of one tag, related at it. -/
def dyn (v : Dyn I) (v' : Dyn Γ.I) : Prop := ∃ h : v.1 = v'.1, R.val v'.1 (h ▸ v.2) v'.2

/-- Two lists of operands, related one by one. -/
def dyns : List (Dyn I) → List (Dyn Γ.I) → Prop
  | [], [] => True
  | v :: vs, v' :: vs' => R.dyn v v' ∧ dyns vs vs'
  | _, _ => False

/-- Two successors' exits: the same successor, with related payloads. -/
def exit : {ps : List (List Ty)} → Exit I ps → Exit Γ.I ps → Prop
  | _, .here p, .here p' => R.dyns p.toList p'.toList
  | _, .there e, .there e' => exit e e'
  | _, _, _ => False

/-- Two exits of rules: along the same successor with related payloads, or back into the
operation with states `rst` relates. -/
def out {ps : List (List Ty)} {S S' : Type} (rst : S → S' → Prop) :
    Out I ps S → Out Γ.I ps S' → Prop
  | .exit e, .exit e' => R.exit e e'
  | .again s, .again s' => rst s s'
  | _, _ => False

/-- Two results of an operation with result tag `ret`. -/
def res : (ret : Option Ty) → Res I ret → Res Γ.I ret → Prop
  | some r, x, y => R.val r x y
  | none, x, _ => nomatch x

variable {rs : List (List Ty × Ty)}

/-- Two requests of the machine's: the same request, with related values. -/
def req : MReq I rs → MReq Γ.I rs → Prop
  | .region slot args, .region slot' args' => slot = slot' ∧ R.dyns args.toList args'.toList
  | .call sig idx cap args, .call sig' idx' cap' args' =>
    sig = sig' ∧ idx = idx' ∧ cap = cap' ∧
      R.dyns (Args.ofPayload sig.1 args).toList (Args.ofPayload sig'.1 args').toList
  | .new t v, .new t' v' => R.dyn ⟨t, v⟩ ⟨t', v'⟩
  | .get t l, .get t' l' => t = t' ∧ l = l'
  | .set t l v, .set t' l' v' => l = l' ∧ R.dyn ⟨t, v⟩ ⟨t', v'⟩
  | .modify t l f, .modify t' l' f' =>
    t = t' ∧ l = l' ∧ ∀ x y, R.dyn ⟨t, x⟩ ⟨t', y⟩ → R.dyn ⟨t, f x⟩ ⟨t', f' y⟩
  | .bind t v sig idx cap, .bind t' v' sig' idx' cap' =>
    R.dyn ⟨t, v⟩ ⟨t', v'⟩ ∧ sig = sig' ∧ idx = idx' ∧ cap = cap'
  | _, _ => False

/-- Two answers to two requests: related values, refs at one location, closures of one function
and one captures cell. -/
def ans : (q : MReq I rs) → (q' : MReq Γ.I rs) → q.Out Exec.Run → q'.Out Exec.Run → Prop
  | .region slot _, .region slot' _, a, a' => R.dyn ⟨(rs.get slot).2, a⟩ ⟨(rs.get slot').2, a'⟩
  | .call sig .., .call sig' .., a, a' => R.dyn ⟨sig.2, a⟩ ⟨sig'.2, a'⟩
  | .new .., .new .., a, a' => a.loc = a'.loc
  | .get t _, .get t' _, a, a' => R.dyn ⟨t, a⟩ ⟨t', a'⟩
  | .set .., .set .., _, _ | .modify .., .modify .., _, _ => True
  | .bind .., .bind .., a, a' => a.idx = a'.idx ∧ a.captured = a'.captured
  | _, _, _, _ => False

end ValRel

/-- **A relation of a model's machine values with `Γ`'s**, with the laws of the literals and the
handles: each machine value is related to at most one of `Γ`'s; the units, Booleans and integers
are related exactly when they are the same literal; a float literal and a string literal that `Γ`
holds are related to `Γ`'s; refs are related when they name one location, and closures when they
name one function and one captures cell. -/
structure Rel (M : Model) (Γ : Interp) extends ValRel M.at.interp M.at.W M.at.St Γ where
  val_fun : ∀ t x y y', val t x y → val t x y' → y = y'
  unit : toValRel.dyn ⟨M.unit, M.at.unitVal⟩ ⟨Γ.unit, Γ.unitVal⟩
  bool : ∀ b, toValRel.dyn ⟨M.bool, M.at.ofBool b⟩ ⟨Γ.bool, Γ.ofBool b⟩
  bool_inv : ∀ x y, toValRel.dyn ⟨M.bool, x⟩ ⟨Γ.bool, y⟩ →
    ∃ b, x = M.at.ofBool b ∧ y = Γ.ofBool b
  int : ∀ n, toValRel.dyn ⟨M.int, M.at.ofInt n⟩ ⟨Γ.int, Γ.ofInt n⟩
  int_inv : ∀ x y, toValRel.dyn ⟨M.int, x⟩ ⟨Γ.int, y⟩ → ∃ n, x = M.at.ofInt n ∧ y = Γ.ofInt n
  float : ∀ x, toValRel.dyn ⟨M.float, M.at.ofFloat x⟩ ⟨Γ.float, Γ.ofFloat x⟩
  str : ∀ s y, Γ.ofStr s = some y → toValRel.dyn ⟨M.str, M.at.ofStr s⟩ ⟨Γ.str, y⟩
  ref : ∀ t x y, val (Ty.ref t) x y ↔ M.at.locOf x = Ref.loc (σ := Exec.Run) (α := Γ.I t) y
  fn : ∀ ts u x y, val (Ty.fn ts u) x y ↔
    (M.at.fnOf x).idx =
        FnRef.idx (σ := Exec.Run) (as := Ty.decodeList Exec.Run Γ.H ts) (r := Γ.I u) y ∧
      (M.at.fnOf x).captured = FnRef.captured (σ := Exec.Run) (as := Ty.decodeList Exec.Run Γ.H ts)
        (r := Γ.I u) y

/-! ## Agreement of trees -/

/-- How a fault ends a run (`End.ofFault`): failed, blocked or unsupported. -/
inductive FaultEnd where
  | failed
  | blocked
  | unsupported
  deriving DecidableEq

/-- How a fault ends a run, as `End.ofFault` says. -/
def FaultEnd.of : Fault → FaultEnd
  | .failure _ | .badCell _ | .badCall _ => .failed
  | .blocked _ => .blocked
  | .gap _ | .outOfFuel | .missingRules _ | .invalid _ | .noFunction _ => .unsupported

/-- Whether a machine request runs code of the module: a region's body, or a callee. -/
def runsCode {I : Ty → Type} {rs : List (List Ty × Ty)} : MReq I rs → Bool
  | .region .. | .call .. => true
  | _ => false

/-- **A reading's tree that can't stop a run**, on any path: it never blocks (a false assumption
of its own), never runs the operation again, and pushes no frame: it runs no region's body and
calls no closure, either of which could block.  A universal (`quant`) may still read a region's
body, as a value: the run then goes on, or ends failed or unsupported, never blocked.  The tree
may change what later code reads: it may write, allocate or bind cells (`set`, `modify`, `new`,
`bind`), update the world, replace the world by one that the interpretation's havoc allows
(`anyState`), and open or close the entry-state bracket (`atEntry`); a logical reading is trusted
to do so as the operation does. -/
inductive LaxSafe {I : Ty → Type} {W : Type} {rs : List (List Ty × Ty)} {ps : List (List Ty)}
    {S Y : Type} : CTree I W rs ps S Y → Prop where
  | ret (a : Y) : LaxSafe (.ret a)
  | exit (e : Exit I ps) : LaxSafe (.stop (.jump (.exit e)))
  | fault {f : Fault} : FaultEnd.of f ≠ .blocked → LaxSafe (.stop (.fault f))
  | choose {k : Nat → CTree I W rs ps S Y} : (∀ n, LaxSafe (k n)) → LaxSafe (.choose k)
  | logical {q : LReq I rs} {k : q.Out → CTree I W rs ps S Y} :
      (∀ o, LaxSafe (k o)) → LaxSafe (.vis (.inr q) k)
  | machine {q : MReq I rs} {k : q.Out Exec.Run → CTree I W rs ps S Y} :
      runsCode q = false → (∀ o, LaxSafe (k o)) → LaxSafe (.vis (.inl q) k)
  | update {f : W → W × CTree I W rs ps S Y} : (∀ w, LaxSafe (f w).2) → LaxSafe (.update f)

/-- How a reading agrees where the machine stops with a gap: as a rule (`strict`), or as a logical
reading (`lax`). -/
inductive Mode where
  | strict
  | lax
  deriving DecidableEq

/-- What a reading may do where the machine stops with a gap: stop unsupported too (`strict`), or
anything that can't stop the run (`lax`). -/
def GapOK {I : Ty → Type} {W : Type} {rs : List (List Ty × Ty)} {ps : List (List Ty)} {S Y : Type} :
    Mode → CTree I W rs ps S Y → Prop
  | .strict, t => ∃ f, t = .stop (.fault f) ∧ FaultEnd.of f = .unsupported
  | .lax, t => LaxSafe t

section
variable {I : Ty → Type} {W : Type} {St : Nat × Array Ty → Type} {Γ : Interp}
  (md : Mode) (R : ValRel I W St Γ) {rs : List (List Ty × Ty)} {ps : List (List Ty)}
  {S S' X Y : Type} (rst : S → S' → Prop) (rr : X → Y → Prop)

/-- **A machine tree and a reading's tree agree**, in the mode `md`, with results `rr` relates and
states `rst` relates.  See the module's documentation. -/
inductive TreeAgree : Tree I Exec.Run W rs ps S X → CTree Γ.I Γ.W rs ps S' Y → Prop where
  | gap {f : Fault} {c : CTree Γ.I Γ.W rs ps S' Y} :
      FaultEnd.of f = .unsupported → GapOK md c → TreeAgree (.stop (.fault f)) c
  | fail {f f' : Fault} : FaultEnd.of f ≠ .unsupported → FaultEnd.of f' = FaultEnd.of f →
      TreeAgree (.stop (.fault f)) (.stop (.fault f'))
  | ret {a : X} {b : Y} : rr a b → TreeAgree (.ret a) (.ret b)
  | exit {o : Out I ps S} {o' : Out Γ.I ps S'} : R.out rst o o' →
      TreeAgree (.stop (.jump o)) (.stop (.jump o'))
  | choose {k : Nat → Tree I Exec.Run W rs ps S X} {k' : Nat → CTree Γ.I Γ.W rs ps S' Y} :
      (∀ n, TreeAgree (k n) (k' n)) → TreeAgree (.choose k) (.choose k')
  | any {t : Ty} {k : Nat → Tree I Exec.Run W rs ps S X} {k' : Γ.I t → CTree Γ.I Γ.W rs ps S' Y}
      (pick : Nat → Γ.I t) : AllNoHandle Γ t →
      (∀ n, TreeAgree (k n) (k' (pick n))) → (∀ y, (∀ n, pick n ≠ y) → GapOK md (k' y)) →
      TreeAgree (.choose k) (.vis (.inr (.any t)) k')
  | eq {m : Tree I Exec.Run W rs ps S X} {t : Ty} {x y : Γ.I t}
      {k' : Bool → CTree Γ.I Γ.W rs ps S' Y} :
      TreeAgree m (k' (@decide (x = y) (Classical.propDecidable _))) →
      TreeAgree m (.vis (.inr (.eq t x y)) k')
  | locs {m : Tree I Exec.Run W rs ps S X} {t : Ty} {v : Γ.I t} {l : Ty}
      {k' : Γ.I l → CTree Γ.I Γ.W rs ps S' Y} (e : Γ.I l = (Γ.Loc → Prop)) :
      Γ.locTag = some ⟨l, e⟩ → TreeAgree m (k' (cast e.symm (Γ.refs t v))) →
      TreeAgree m (.vis (.inr (.locs t v l)) k')
  | vis {q : MReq I rs} {q' : MReq Γ.I rs} {k : q.Out Exec.Run → Tree I Exec.Run W rs ps S X}
      {k' : q'.Out Exec.Run → CTree Γ.I Γ.W rs ps S' Y} : R.req q q' →
      (∀ a a', R.ans q q' a a' → TreeAgree (k a) (k' a')) →
      (∀ a', (∀ a, ¬ R.ans q q' a a') → GapOK md (k' a')) →
      TreeAgree (.vis q k) (.vis (.inl q') k')
  | update {f : W → W × Tree I Exec.Run W rs ps S X} {f' : Γ.W → Γ.W × CTree Γ.I Γ.W rs ps S' Y} :
      (∀ w w', R.world w w' → R.world (f w).1 (f' w').1) →
      (∀ w w', R.world w w' → TreeAgree (f w).2 (f' w').2) →
      (∀ w', (∀ w, ¬ R.world w w') → GapOK md (f' w').2) →
      TreeAgree (.update f) (.update f')

end

/-! ## Agreement of rules -/

section
variable {I : Ty → Type} {W : Type} {St : Nat × Array Ty → Type} {Γ : Interp}

/-- **A machine wrapper and a reading's rule begin with trees that agree**, from the operands `vs`
and `vs'`: both apply, and their trees agree, and so do their trees on states `R.st key` relates;
or neither applies. -/
def BeginAgree (md : Mode) (R : ValRel I W St Γ) (key : Nat × Array Ty) {s : Shape}
    (m : Option (s.Tree Exec.Run I W (St key) × (St key → s.Tree Exec.Run I W (St key))))
    (c : Option (Shape.CTree Γ.I Γ.W s (Γ.St key) ×
      (Γ.St key → Shape.CTree Γ.I Γ.W s (Γ.St key)))) :
    Prop :=
  match m, c with
  | some (t, a), some (t', a') =>
    TreeAgree md R (R.st key) (R.res s.ret) t t' ∧
      ∀ x x', R.st key x x' → TreeAgree md R (R.st key) (R.res s.ret) (a x) (a' x')
  | none, none => True
  | _, _ => False

/-- **The machine agrees with the rule `o` at the key `(i, ts)`**, in the mode `md`, under the
relation `R` and its laws: the machine's wrapper there has `o`'s shape; from related operands, the
two begin with trees that agree; and at operands that no machine operands are related to, `o`'s
tree is one `GapOK` allows.  In the mode `lax`, `o` is trusted where the machine gaps, so a rule
is checked in the mode `strict`, and the mode `lax` is only for a reading that is meant to give a
value where the machine has none. -/
def RuleKeyAgree (md : Mode) {M : Model} (R : Rel M Γ) (i : Nat) (ts : Array Ty)
    (o : Op Γ.I Γ.W (Γ.St (i, ts))) : Prop :=
  ∃ impl : Impl Exec.Run M.at.interp M.at.W o.shape (M.at.St (i, ts)),
    wrapperAt M i ts = some ⟨o.shape, impl⟩ ∧
    (∀ vs vs', R.dyns vs vs' →
      BeginAgree md R.toValRel (i, ts) (implBegin impl vs) (o.begin vs')) ∧
    ∀ vs', (∀ vs, ¬ R.dyns vs vs') → ∀ t a, o.begin vs' = some (t, a) → GapOK md t

end

end

end Strata.Dyn.ContractSem
