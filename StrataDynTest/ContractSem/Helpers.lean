/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public meta import Lean.Elab.Tactic.ElabTerm
public import StrataDyn.ContractSem
import all StrataDyn.Base
import all StrataDyn.Env

set_option autoImplicit false

/-!
# Helpers for tests of the contract semantics

* `kernel_rfl_forall`, which closes `∀ xs, a = b` by `Eq.refl` under the binders, so that a run
  with symbolic values is evaluated as a closed one is;
* hand-built modules over any environment that extends the base: literal types (`lit`), values,
  labels, applications, blocks and functions;
* calls of no arguments (`inv`), sites (`site`) and no head invariant (`noHeads`).

A test that runs a module in the kernel imports this module with `import all`, so that the kernel
unfolds the helpers.
-/

/-- `dyn_kernel_rfl` for a goal `∀ xs, a = b`: close it by `fun xs => Eq.refl a`, which only the
kernel checks, so that a run with symbolic values is evaluated as a closed one is. -/
syntax (name := kernelRflForall) "kernel_rfl_forall" : tactic

open Lean Elab Meta in
@[tactic kernelRflForall] public meta def evalKernelRflForall : Tactic.Tactic := fun _ =>
  Tactic.closeMainGoalUsing `kernel_rfl_forall fun ty _ => do
    let ty ← instantiateMVars ty
    if ty.hasMVar || ty.hasFVar || ty.hasLevelParam then
      throwError "kernel_rfl_forall: the goal is not closed:{indentExpr ty}"
    let pf ← forallTelescope ty fun xs body => do
      let .app (.app (.app (.const ``Eq us) α) a) _ := body
        | throwError "kernel_rfl_forall: not an equation under binders:{indentExpr body}"
      mkLambdaFVars xs (mkApp2 (mkConst ``Eq.refl us) α a)
    return mkConst (← Meta.mkAuxLemma [] ty pf)

namespace Strata.Dyn.ContractSemTest.Helpers

open Exec ContractSem

-- Not exposed: `lit` builds a type from `TypeExpr`'s private fields, so a test that runs a module
-- in the kernel imports this module with `import all`.
public section

variable {E : Env Unit} [Base.env ≼ E]

/-! ## Modules

The base's type handles reach their raw expressions through `Array.mapM`, which the kernel does not
reduce, so the types are literal ones (`lit`), which stand for the same raw expressions. -/

/-- The closed type `t`, as its raw expression `r`. -/
def lit {k : Kind} (t : TypeExpr E #[] k) (r : TypeExpr.Raw) (h : t.toRaw = r) :
    TypeExpr E #[] k :=
  TypeExpr.mk r ((show t.expr = r from h) ▸ t.wf)

attribute [local simp] Base.Unit Base.Internal.Unit.toRaw_ty Base.Int Base.Internal.Int.toRaw_ty
  Base.Bool Base.Internal.Bool.toRaw_ty Base.Internal.Fn.toRaw_ty TypeList.ofTypes

def tyUnit : TypeExpr E := lit Base.Unit (.app Base.Unit.name #[]) (by simp)
def tyBool : TypeExpr E := lit Base.Bool (.app Base.Bool.name #[]) (by simp)
def tyInt : TypeExpr E := lit Base.Int (.app Base.Int.name #[]) (by simp)
def tyFnInt : TypeExpr E :=
  lit (Base.Fn (TypeList.ofTypes #[]) Base.Int)
    (.app Base.Fn.name #[.list #[], .app Base.Int.name #[]]) (by simp)
def tlNil : TypeList E := lit (TypeList.ofTypes #[]) (.list #[]) (by simp)
def val (i : Nat) (t : TypeExpr E) : ValDecl E := ⟨⟨i⟩, t⟩
def lbl (s : String) : Label := ⟨.str .base s⟩

/-- The application of `r` to the values `args`, with no successor and no region. -/
def app {isig : InsnSig E} (d : ValDecl E) (r : InsnRef E isig) (ta : TypeArgs E isig.scope)
    (args : List Nat) : Instruction E Unit :=
  .apply () d r ta (args.map (⟨·⟩)).toArray #[] #[]

/-- The block `l` on the parameters `ps`: the instructions `is`, then `ret` of the value `x`. -/
def block (l : String) (ps : Array (ValDecl E)) (is : Array (Instruction E Unit)) (x : Nat) :
    Block E Unit :=
  { label := lbl l, params := ps, instrs := is, term := .ret () ⟨x⟩, info := () }

/-- A name for each value that `f` defines, `v.0`, `v.1`, …, by its id, as a well-formed function
needs. -/
def valueNames (f : Func E Unit) : Array Name :=
  (List.range (ValDecl.idBound f.defs)).toArray.map (.num (.str .base "v"))

/-- `name() -> t`, with the contract `c`, defined with the body `b`, or extern, with its
`valueNames`. -/
def fn (name : String) (t : TypeExpr E) (b : Option (Block E Unit)) (c : Contract E Unit := {}) :
    Func E Unit :=
  let f : Func E Unit :=
    { name := .str .base name, params := #[], retType := t, extern := b.isNone,
      blocks := b.toArray, contract := c, names := #[], info := () }
  { f with names := valueNames f }

/-- Whether the checker accepts `m`. -/
def checks (m : Module.Raw E Unit) : Bool :=
  match m.check with
  | .ok _ => true
  | .error _ => false

/-- The first two instructions of a caller of `callee`: `f = @callee; r = callCode(f)`. -/
def callOf (callee : String) : Array (Instruction E Unit) :=
  #[.const () (val 0 tyFnInt) (.func (.str .base callee)),
    .apply () (val 1 tyInt) (Base.callCode.ref (e := E)) ⟨#[.list tlNil, .ty tyInt], rfl⟩ #[⟨0⟩]
      #[] #[]]

end

/-! ## Calls and sites -/

@[expose] public section

variable {E : Env Unit} [Base.env ≼ E]

/-- A call of function `i` of `M`, of no parameters and the result tag `t`. -/
def inv {Γ : ContractSem.Interp} {M : Module.Raw E Unit} (i : Nat) (h : i < M.funcs.size) (t : Ty)
    (hs : Γ.sig (M.funcs[i]'h) = some ([], t)) : Invocation Γ M :=
  ⟨i, h, [], t, hs, .nil⟩

/-- The point `n` of the entry block of `f`. -/
def site (f : String) (n : Nat) : Site := ⟨.str .base f, [], ⟨lbl "entry", n⟩⟩

/-- No head invariant. -/
def noHeads : Heads := ⟨fun _ => False, fun _ => []⟩

end

end Strata.Dyn.ContractSemTest.Helpers
