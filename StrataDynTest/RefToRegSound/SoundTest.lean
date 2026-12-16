/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.RefToRegSound.RefToReg
public import StrataDyn.Examples.While.RefToRegSound
import all StrataDyn.RefToRegSound.Cert

set_option autoImplicit false

/-!
# Ref-to-reg's soundness, on its own example

The promotion certificate is satisfiable for ref-to-reg's own example (`docs/Dyn.md`, §3), linked
by hand, at any run model and any branch rule: a cell set on one arm of a branch and read at the
join becomes a parameter of the join (`promotion_ok`).  It is also satisfiable for functions
that read and write a cell they did not allocate, such as a parameter or a closure's captured
cell: such a cell is kept, beside a local cell that is promoted (`param_cell_ok`), and a function
that only reads its cell parameter is certified against itself, with nothing promoted
(`get_param_ok`).  A promoted cell with a declaration is certified too: the source's declaration
of the cell and its claim are removed, and the target's declaration of the stored value and its
claim are added, as instructions that only bind their results, in one block (`decl_ok`) and
across a branch (`dsrc_dtgt_ok`).  The rules of the base's declarations are such instructions.
The certificate says nothing about the claims: it also accepts a target that drops a declaration
or changes its text (`claim_dropped_ok`, `claim_changed_ok`).  A rule whose tree
writes a cell, or a `refSet`, is never such an instruction, so the certificate adds neither to a
target.  The targets are written by hand, not made by `refToReg`: the theorems hold for any target
that `PromotionOK` relates to the source.  The axioms of the main theorems are pinned.
-/

namespace Strata.Dyn.RefToRegSoundTest

open Strata.Dyn.Exec
open Strata.Dyn.RefToRegSound

variable {M : RunModel} (br : Fn M.interp (Exit M.interp [[], []]) [M.bool])

/-- A jump to block `j` with the arguments `args`. -/
def jumpTo (j : Nat) (args : List Nat) : LTerm M := .case [] [[]] (Exit.here .nil) [] [⟨.block j, args⟩]

/-- A return of `v`. -/
def retOf (v : Nat) : LTerm M := .case [] [[]] (Exit.here .nil) [] [⟨.exit, [v]⟩]

/-- The source, linked: `x := ref a; if c then *x := b; return *x`, with the values `c a b x u r` at
slots `0`–`5`.
```
entry(c, a, b): x = refNew a; branch c ^yes ^join
yes:            u = refSet x b; jump ^join
join:           r = refGet x; ret r
``` -/
def src : LBody M where
  name := .base
  ret := M.int
  slots := 6
  params := [M.bool, M.int, M.int]
  blocks := #[
    ⟨Label.exit, [(0, M.bool), (1, M.int), (2, M.int)], [], [.refNew 3 M.int 1],
      .case [M.bool] [[], []] br [0] [⟨.block 1, []⟩, ⟨.block 2, []⟩]⟩,
    ⟨Label.exit, [], [(2, M.int), (3, Ty.ref M.int)], [.refSet 4 M.int 3 2], jumpTo 2 []⟩,
    ⟨Label.exit, [], [(3, Ty.ref M.int)], [.refGet 5 M.int 3], retOf 5⟩]

/-- The target, as ref-to-reg rewrites it: the `refNew` stays, the write and the read go, and the
join takes the content as the new parameter `6`.
```
entry(c, a, b): x = refNew a; branch c ^yes ^join(a)
yes:            jump ^join(b)
join(a₁):       ret a₁
``` -/
def tgt : LBody M where
  name := .base
  ret := M.int
  slots := 7
  params := [M.bool, M.int, M.int]
  blocks := #[
    ⟨Label.exit, [(0, M.bool), (1, M.int), (2, M.int)], [], [.refNew 3 M.int 1],
      .case [M.bool] [[], []] br [0] [⟨.block 1, []⟩, ⟨.block 2, [1]⟩]⟩,
    ⟨Label.exit, [], [(2, M.int)], [], jumpTo 2 [2]⟩,
    ⟨Label.exit, [(6, M.int)], [], [], retOf 6⟩]

/-- The entry facts: the parameters at the entry; in `yes`, `x` is promoted with content `a`, and
`b` is itself; at the join, the content is the new parameter. -/
def entryFacts : Nat → List Fact
  | 0 => [.eq 0 0, .eq 1 1, .eq 2 2]
  | 1 => [.prom 3, .cell 1 3, .eq 2 2]
  | 2 => [.prom 3, .cell 6 3]
  | _ => []

/-- Membership in a list of facts, by evaluation, or a fact about the bodies' shapes, by
unfolding them. -/
local macro "ok" : tactic => `(tactic| first | decide | simp [paramsOf, src, tgt])

/-- The certificate's modules, with no condition on instructions and no regions. -/
abbrev X : CertEnv M :=
  ⟨⟨#[src br], #[]⟩, ⟨#[tgt br], #[]⟩, fun _ => True, fun _ => True, fun _ _ => []⟩

/-- The source's body is promoted by the target's. -/
theorem src_tgt_ok : BodyOK (X br) (src br) (tgt br) entryFacts := by
  intro j hj
  match j, hj with
  | 0, _ =>
    refine ⟨by ok, .newProm (u := 1) (by ok) (by ok) (.term (.case trivial (.cons (by ok) .nil)
      (.cons ⟨rfl, by ok, by ok, ?_⟩ (.cons ⟨rfl, by ok, by ok, ?_⟩ .nil))))⟩
    · intro φ hφ
      simp only [entryFacts, List.mem_cons, List.mem_nil_iff, or_false] at hφ
      rcases hφ with rfl | rfl | rfl
      · exact ⟨by ok, by ok⟩
      · exact ⟨by ok, 1, Or.inl ⟨by ok, rfl⟩, by ok⟩
      · exact ⟨.inl 2, .inl 2, Or.inl ⟨by ok, rfl⟩, Or.inl ⟨by ok, rfl⟩, by ok⟩
    · intro φ hφ
      simp only [entryFacts, List.mem_cons, List.mem_nil_iff, or_false] at hφ
      rcases hφ with rfl | rfl
      · exact ⟨by ok, by ok⟩
      · exact ⟨by ok, 1, Or.inr ⟨0, by ok, rfl, Or.inl ⟨by ok, rfl⟩⟩, by ok⟩
  | 1, _ =>
    refine ⟨by ok, .setProm (u := 2) (by ok) (by ok) (by ok)
      (.term (.case trivial .nil (.cons ⟨rfl, by ok, by ok, ?_⟩ .nil)))⟩
    intro φ hφ
    simp only [entryFacts, List.mem_cons, List.mem_nil_iff, or_false] at hφ
    rcases hφ with rfl | rfl
    · exact ⟨by ok, by ok⟩
    · exact ⟨by ok, 2, Or.inr ⟨0, by ok, rfl, Or.inl ⟨by ok, rfl⟩⟩, by ok⟩
  | 2, _ =>
    exact ⟨by ok, .getProm (u := 6) (by ok)
      (.term (.case trivial .nil (.cons ⟨rfl, .cons (by ok) .nil⟩ .nil)))⟩
  | n + 3, hj => exact absurd hj (by ok)

/-- The one-function modules are certified. -/
theorem promotion_ok : PromotionOK (M := M) ⟨#[src br], #[]⟩ ⟨#[tgt br], #[]⟩ := by
  refine ⟨fun _ _ => [], rfl, rfl, fun i hi => ?_, fun k hk => absurd hk (by ok)⟩
  match i, hi with
  | 0, _ =>
    refine ⟨by ok, entryFacts, src_tgt_ok br, ⟨rfl, by ok, by ok, ?_⟩, rfl, rfl, rfl⟩
    intro φ hφ
    simp only [entryFacts, List.mem_cons, List.mem_nil_iff, or_false] at hφ
    rcases hφ with rfl | rfl | rfl
    · exact ⟨0, by ok, by ok, rfl⟩
    · exact ⟨1, by ok, by ok, rfl⟩
    · exact ⟨2, by ok, by ok, rfl⟩
  | n + 1, hi => exact absurd hi (by ok)

/-- A terminator with no payload exits validly, whatever its exit. -/
theorem exitOK_empty (A : Accounts M) (S : Typing) : ∀ e : Exit M.interp [[], []], A.ExitOK S e
  | .here .nil => trivial
  | .there (.here .nil) => trivial

/-- So, for any accounts under which both modules validate, every start of the source's function
on arguments that hold no ref has a target start whose run, under every oracle, improves on the
source's run under the same oracle. -/
example (A : Accounts M) (hwf : WF (M := M) ⟨#[src br], #[]⟩)
    (hwf₁ : WF (M := M) ⟨#[tgt br], #[]⟩) (args : List (Dyn M.interp)) (snap : Snapshot M)
    (hsnap : SnapOK A snap) (hargs : ∀ d ∈ args, A.DynOK (typOff snap.heap []) d) {B : Ty}
    {c : Core M} {h : CoreOK _ B c} (hs : startCore hwf 0 args snap = .ok ⟨B, c, h⟩) :
    ∃ B₁ c₁ h₁, startCore hwf₁ 0 args snap = .ok ⟨B₁, c₁, h₁⟩ ∧
      ∀ {O : Type} [DecidableEq O] (obs : M.W → O),
        Exec.OracleRefines hwf hwf₁ obs Result.Wrong ⟨⟨c, .exec, 0, ()⟩, h⟩
          ⟨⟨c₁, .exec, 0, ()⟩, h₁⟩ := by
  obtain ⟨ER, hok⟩ := promotion_ok br
  have hblocks : ∀ g ∈ (⟨#[src br], #[]⟩ : LModule M).funcs, g.All A.InsnOK A.TermOK := by
    intro g hg b hb
    simp only [List.mem_toArray, List.mem_singleton] at hg
    subst hg
    simp only [src, List.mem_toArray, List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact ⟨fun i hi => by simp only [List.mem_singleton] at hi; subst hi; trivial,
        fun S x _ => exitOK_empty A S _⟩
    · exact ⟨fun i hi => by simp only [List.mem_singleton] at hi; subst hi; trivial,
        fun _ => trivial⟩
    · exact ⟨fun i hi => by simp only [List.mem_singleton] at hi; subst hi; trivial,
        fun _ => trivial⟩
  exact promote_sound A _ hwf hwf₁ (hok.withRules A.InsnOK A.TermOK hblocks
    (fun g hg => by simp at hg)) (fun _ h => h) (fun _ h => h) 0 args snap hsnap hargs hs

/-! ## Cells the function did not allocate -/

public section

/-- The source, linked: a function of a cell `x` and an int `a` that writes `a` into `x`, reads
it back, and passes it through a new cell `y`, with the values `x a y u r w s` at slots `0`–`6`.
```
f(x, a): y = refNew a; u = refSet x a; r = refGet x; w = refSet y r; s = refGet y; ret s
``` -/
def paramSrc : LBody M where
  name := .base
  ret := M.int
  slots := 7
  params := [Ty.ref M.int, M.int]
  blocks := #[
    ⟨Label.exit, [(0, Ty.ref M.int), (1, M.int)], [],
      [.refNew 2 M.int 1, .refSet 3 M.int 0 1, .refGet 4 M.int 0, .refSet 5 M.int 2 4,
        .refGet 6 M.int 2], retOf 6⟩]

/-- The target: the parameter `x` is kept, so its write and its read stay; the new cell `y` is
promoted, so its write and its read go, and `r` stands for its content.
```
f(x, a): y = refNew a; u = refSet x a; r = refGet x; ret r
``` -/
def paramTgt : LBody M where
  name := .base
  ret := M.int
  slots := 7
  params := [Ty.ref M.int, M.int]
  blocks := #[
    ⟨Label.exit, [(0, Ty.ref M.int), (1, M.int)], [],
      [.refNew 2 M.int 1, .refSet 3 M.int 0 1, .refGet 4 M.int 0], retOf 4⟩]

/-- A function that reads the cell it is given, as a closure reads a captured cell, with the
values `x r` at slots `0` and `1`.
```
g(x): r = refGet x; ret r
``` -/
def getParam : LBody M where
  name := .base
  ret := M.int
  slots := 2
  params := [Ty.ref M.int]
  blocks := #[⟨Label.exit, [(0, Ty.ref M.int)], [], [.refGet 1 M.int 0], retOf 1⟩]

/-- Membership in a list of facts, by evaluation, or a fact about these bodies' shapes, by
unfolding them. -/
local macro "ok'" : tactic =>
  `(tactic| first | decide | simp [paramsOf, paramSrc, paramTgt, getParam])

/-- The function that writes and reads its cell parameter, with its local cell promoted, is
certified: the kept accesses of `x` need only that the target's `x` is the source's. -/
theorem param_cell_ok : PromotionOK (M := M) ⟨#[paramSrc], #[]⟩ ⟨#[paramTgt], #[]⟩ := by
  refine ⟨fun _ _ => [], rfl, rfl, fun i hi => ?_, fun k hk => absurd hk (by ok')⟩
  match i, hi with
  | 0, _ =>
    refine ⟨by ok', fun _ => [.eq 0 0, .eq 1 1], fun j hj => ?_, ⟨rfl, by ok', by ok', ?_⟩, rfl,
      rfl, rfl⟩
    · match j, hj with
      | 0, _ =>
        exact ⟨by ok', .newProm (u := 1) (by ok') (by ok') <| .setKept (by ok') (by ok') <|
          .getKept (by ok') <| .setProm (u := 4) (by ok') (by ok') (by ok') <|
          .getProm (u := 4) (by ok') <|
          .term (.case trivial .nil (.cons ⟨rfl, .cons (by ok') .nil⟩ .nil))⟩
      | n + 1, hj => exact absurd hj (by ok')
    · intro φ hφ
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hφ
      rcases hφ with rfl | rfl
      · exact ⟨0, by ok', by ok', rfl⟩
      · exact ⟨1, by ok', by ok', rfl⟩
  | n + 1, hi => exact absurd hi (by ok')

/-- The function that reads its cell parameter is certified against itself, with nothing
promoted. -/
theorem get_param_ok : PromotionOK (M := M) ⟨#[getParam], #[]⟩ ⟨#[getParam], #[]⟩ := by
  refine ⟨fun _ _ => [], rfl, rfl, fun i hi => ?_, fun k hk => absurd hk (by ok')⟩
  match i, hi with
  | 0, _ =>
    refine ⟨by ok', fun _ => [.eq 0 0], fun j hj => ?_, ⟨rfl, by ok', by ok', ?_⟩, rfl, rfl, rfl⟩
    · match j, hj with
      | 0, _ =>
        exact ⟨by ok', .getKept (by ok')
          (.term (.case trivial .nil (.cons ⟨rfl, .cons (by ok') .nil⟩ .nil)))⟩
      | n + 1, hj => exact absurd hj (by ok')
    · intro φ hφ
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hφ
      rcases hφ with rfl
      exact ⟨0, by ok', by ok', rfl⟩
  | n + 1, hi => exact absurd hi (by ok')

/-- So, for any accounts under which both modules validate, every start of the function that
writes and reads its cell parameter, on arguments valid in the snapshot's heap, has a target
start whose run, under every oracle, improves on the source's run up to a bad cell. -/
example (A : Accounts M) (hwf : WF (M := M) ⟨#[paramSrc], #[]⟩)
    (hwf₁ : WF (M := M) ⟨#[paramTgt], #[]⟩) (args : List (Dyn M.interp)) (snap : Snapshot M)
    (hsnap : SnapOK A snap) (hargs : ∀ d ∈ args, A.DynOK (typOff snap.heap []) d) {B : Ty}
    {c : Core M} {h : CoreOK _ B c} (hs : startCore hwf 0 args snap = .ok ⟨B, c, h⟩) :
    ∃ B₁ c₁ h₁, startCore hwf₁ 0 args snap = .ok ⟨B₁, c₁, h₁⟩ ∧
      ∀ {O : Type} [DecidableEq O] (obs : M.W → O),
        Exec.OracleRefines hwf hwf₁ obs Wrong ⟨⟨c, .exec, 0, ()⟩, h⟩ ⟨⟨c₁, .exec, 0, ()⟩, h₁⟩ := by
  obtain ⟨ER, hok⟩ := param_cell_ok (M := M)
  have hblocks : ∀ g ∈ (⟨#[paramSrc], #[]⟩ : LModule M).funcs, g.All A.InsnOK A.TermOK := by
    intro g hg b hb
    simp only [List.mem_toArray, List.mem_singleton] at hg
    subst hg
    simp only [paramSrc, List.mem_toArray, List.mem_singleton] at hb
    subst hb
    refine ⟨fun i hi => ?_, fun _ => trivial⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> trivial
  exact promote_sound_cell A _ hwf hwf₁ (hok.withRules A.InsnOK A.TermOK hblocks
    (fun g hg => by simp at hg)) (fun _ h => h) (fun _ h => h) 0 args snap hsnap hargs hs

end

/-! ## A declared cell -/

public section

/-- A declaration of the operands `args`, of tags `ts`: a rule with no successors and no regions,
whose tree returns the unit value at once, with its result at slot `d`. -/
def declare (d : Nat) (args : List Nat) (ts : List Ty) : LInsn M :=
  .sem .base d [] M.unit [] ⟨(0, #[]), ts, args, Fn.const (fun _ => .ret M.unitVal) ts⟩
    (Fn.const (.ret M.unitVal) ts) [] []

/-- A curried function that ignores its operands has its one result on every operand list. -/
theorem fnAll_const {R : Type} {P : R → Prop} {x : R} (hx : P x) :
    ∀ ts : List Ty, Effects.FnAll (I := M.interp) P ts (Fn.const x ts)
  | [] => hx
  | _ :: ts => fun _ => fnAll_const hx ts

/-- A declaration is quiet. -/
theorem declare_quiet (d : Nat) (args : List Nat) (ts : List Ty) :
    QuietInsn (declare (M := M) d args ts) :=
  ⟨fnAll_const ⟨_, rfl⟩ ts, rfl, rfl⟩

/-- The source, linked: a function of an int `a` that declares a new cell `x` with the claim `c`,
writes `a` into it and reads it back, with the values `a x c k u r` at slots `0`–`5`.
```
f(a): x = refNew a; c = const "int"; k = declareCell(x, c); u = refSet x a; r = refGet x; ret r
``` -/
def declSrc : LBody M where
  name := .base
  ret := M.int
  slots := 6
  params := [M.int]
  blocks := #[
    ⟨Label.exit, [(0, M.int)], [],
      [.refNew 1 M.int 0, .const 2 ⟨M.str, M.ofStr "int"⟩, declare 3 [1, 2] [Ty.ref M.int, M.str],
        .refSet 4 M.int 1 0, .refGet 5 M.int 1], retOf 5⟩]

/-- The target: the cell `x` is promoted, so its declaration and the claim go, and the write is
replaced by a new claim `c₁` and a declaration of the stored value, with the values `c₁ k₁` at
slots `6` and `7`.
```
f(a): x = refNew a; c₁ = const "int"; k₁ = declareValue(a, c₁); ret a
``` -/
def declTgt : LBody M where
  name := .base
  ret := M.int
  slots := 8
  params := [M.int]
  blocks := #[
    ⟨Label.exit, [(0, M.int)], [],
      [.refNew 1 M.int 0, .const 6 ⟨M.str, M.ofStr "int"⟩, declare 7 [0, 6] [M.int, M.str]],
      retOf 0⟩]

/-- Membership in a list of facts, by evaluation once the instructions' results are numbers, or a
fact about these bodies' shapes, by unfolding them. -/
local macro "okd" : tactic =>
  `(tactic| first | decide | (simp only [declare, LInsn.dst]; decide) |
    simp [paramsOf, declSrc, declTgt])

/-- The function that declares its cell is certified: the cell's declaration and its claim are
removed from the source, and a claim and a declaration of the stored value are added to the
target, each with no fact about its result. -/
theorem decl_ok : PromotionOK (M := M) ⟨#[declSrc], #[]⟩ ⟨#[declTgt], #[]⟩ := by
  refine ⟨fun _ _ => [], rfl, rfl, fun i hi => ?_, fun k hk => absurd hk (by okd)⟩
  match i, hi with
  | 0, _ =>
    refine ⟨by okd, fun _ => [.eq 0 0], fun j hj => ?_, ⟨rfl, by okd, by okd, ?_⟩, rfl, rfl, rfl⟩
    · match j, hj with
      | 0, _ =>
        exact ⟨by okd, .newProm (u := 0) (by okd) (by okd) <| .srcQuiet trivial <|
          .srcQuiet (declare_quiet _ _ _) <| .tgtQuiet trivial <|
          .tgtQuiet (declare_quiet _ _ _) <| .setProm (u := 0) (by okd) (by okd) (by okd) <|
          .getProm (u := 0) (by okd) <|
          .term (.case trivial .nil (.cons ⟨rfl, .cons (by okd) .nil⟩ .nil))⟩
      | n + 1, hj => exact absurd hj (by okd)
    · intro φ hφ
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hφ
      rcases hφ with rfl
      exact ⟨0, by okd, by okd, rfl⟩
  | n + 1, hi => exact absurd hi (by okd)

/-- The source of `src` with a declaration of its cell: the cell `x`, which the branch's arm writes,
is declared with the claim `k`, with the values `c a b x k d u r` at slots `0`–`7`.
```
entry(c, a, b): x = refNew a; k = const "int"; d = declareCell(x, k); branch c ^yes ^join
yes:            u = refSet x b; jump ^join
join:           r = refGet x; ret r
``` -/
def dsrc : LBody M where
  name := .base
  ret := M.int
  slots := 8
  params := [M.bool, M.int, M.int]
  blocks := #[
    ⟨Label.exit, [(0, M.bool), (1, M.int), (2, M.int)], [],
      [.refNew 3 M.int 1, .const 4 ⟨M.str, M.ofStr "int"⟩, declare 5 [3, 4] [Ty.ref M.int, M.str]],
      .case [M.bool] [[], []] br [0] [⟨.block 1, []⟩, ⟨.block 2, []⟩]⟩,
    ⟨Label.exit, [], [(2, M.int), (3, Ty.ref M.int)], [.refSet 6 M.int 3 2], jumpTo 2 []⟩,
    ⟨Label.exit, [], [(3, Ty.ref M.int)], [.refGet 7 M.int 3], retOf 7⟩]

/-- The target: the declaration and its claim go from the entry, and the arm that wrote `b`
declares it instead, with the values `k₁ d₁` at slots `8` and `9` and the join's new parameter
at `10`.
```
entry(c, a, b): x = refNew a; branch c ^yes ^join(a)
yes:            k₁ = const "int"; d₁ = declareValue(b, k₁); jump ^join(b)
join(a₁):       ret a₁
``` -/
def dtgt : LBody M where
  name := .base
  ret := M.int
  slots := 11
  params := [M.bool, M.int, M.int]
  blocks := #[
    ⟨Label.exit, [(0, M.bool), (1, M.int), (2, M.int)], [], [.refNew 3 M.int 1],
      .case [M.bool] [[], []] br [0] [⟨.block 1, []⟩, ⟨.block 2, [1]⟩]⟩,
    ⟨Label.exit, [], [(2, M.int)],
      [.const 8 ⟨M.str, M.ofStr "int"⟩, declare 9 [2, 8] [M.int, M.str]], jumpTo 2 [2]⟩,
    ⟨Label.exit, [(10, M.int)], [], [], retOf 10⟩]

/-- The entry facts of `dsrc` and `dtgt`, those of `entryFacts` with the join's new parameter at
`10`. -/
def dFacts : Nat → List Fact
  | 0 => [.eq 0 0, .eq 1 1, .eq 2 2]
  | 1 => [.prom 3, .cell 1 3, .eq 2 2]
  | 2 => [.prom 3, .cell 10 3]
  | _ => []

/-- Membership in a list of facts, by evaluation, or a fact about `dsrc` and `dtgt`'s shapes. -/
local macro "okx" : tactic =>
  `(tactic| first | decide | (simp only [declare, LInsn.dst]; decide) | simp [paramsOf, dsrc, dtgt])

/-- The certificate's modules for `dsrc` and `dtgt`. -/
abbrev DX : CertEnv M :=
  ⟨⟨#[dsrc br], #[]⟩, ⟨#[dtgt br], #[]⟩, fun _ => True, fun _ => True, fun _ _ => []⟩

/-- The declared cell across blocks is certified: the entry drops the source's declaration and
its claim, and the arm that writes the cell adds a claim and a declaration of the stored value,
before the removed write. -/
theorem dsrc_dtgt_ok : BodyOK (DX br) (dsrc br) (dtgt br) dFacts := by
  intro j hj
  match j, hj with
  | 0, _ =>
    refine ⟨by okx, .newProm (u := 1) (by okx) (by okx) <| .srcQuiet trivial <|
      .srcQuiet (declare_quiet _ _ _) <| .term (.case trivial (.cons (by okx) .nil)
      (.cons ⟨rfl, by okx, by okx, ?_⟩ (.cons ⟨rfl, by okx, by okx, ?_⟩ .nil)))⟩
    · intro φ hφ
      simp only [dFacts, List.mem_cons, List.mem_nil_iff, or_false] at hφ
      rcases hφ with rfl | rfl | rfl
      · exact ⟨by okx, by okx⟩
      · exact ⟨by okx, 1, Or.inl ⟨by okx, rfl⟩, by okx⟩
      · exact ⟨.inl 2, .inl 2, Or.inl ⟨by okx, rfl⟩, Or.inl ⟨by okx, rfl⟩, by okx⟩
    · intro φ hφ
      simp only [dFacts, List.mem_cons, List.mem_nil_iff, or_false] at hφ
      rcases hφ with rfl | rfl
      · exact ⟨by okx, by okx⟩
      · exact ⟨by okx, 1, Or.inr ⟨0, by okx, rfl, Or.inl ⟨by okx, rfl⟩⟩, by okx⟩
  | 1, _ =>
    refine ⟨by okx, .tgtQuiet trivial <| .tgtQuiet (declare_quiet _ _ _) <|
      .setProm (u := 2) (by okx) (by okx) (by okx)
      (.term (.case trivial .nil (.cons ⟨rfl, by okx, by okx, ?_⟩ .nil)))⟩
    intro φ hφ
    simp only [dFacts, List.mem_cons, List.mem_nil_iff, or_false] at hφ
    rcases hφ with rfl | rfl
    · exact ⟨by okx, by okx⟩
    · exact ⟨by okx, 2, Or.inr ⟨0, by okx, rfl, Or.inl ⟨by okx, rfl⟩⟩, by okx⟩
  | 2, _ =>
    exact ⟨by okx, .getProm (u := 10) (by okx)
      (.term (.case trivial .nil (.cons ⟨rfl, .cons (by okx) .nil⟩ .nil)))⟩
  | n + 3, hj => exact absurd hj (by okx)

/-- A declaration's rule respects every typing: its tree returns the unit value, which holds no
ref. -/
theorem declare_ok (A : Accounts M) (d : Nat) (args : List Nat) (ts : List Ty) :
    A.InsnOK (declare (M := M) d args ts) := by
  have hu : ∀ S, A.TreeOK (rs := []) (ps := []) (A.StOK (0, #[])) S (some M.unit)
      (.ret M.unitVal) := fun S => by
    rw [Accounts.treeOK_ret]
    show S.AllValid (A.acct M.unit M.unitVal)
    rw [A.unit]
    exact Typing.allValid_nil _
  exact ⟨fun S => A.fnOK_const (hu S) ts, fun S => A.fnOK_const (fun _ _ => hu S) ts⟩

/-- So, for any accounts under which both modules validate, every start of the function that
declares its cell, on arguments valid in the snapshot's heap, has a target start whose run, under
every oracle, improves on the source's run up to a bad cell. -/
example (A : Accounts M) (hwf : WF (M := M) ⟨#[declSrc], #[]⟩)
    (hwf₁ : WF (M := M) ⟨#[declTgt], #[]⟩) (args : List (Dyn M.interp)) (snap : Snapshot M)
    (hsnap : SnapOK A snap) (hargs : ∀ d ∈ args, A.DynOK (typOff snap.heap []) d) {B : Ty}
    {c : Core M} {h : CoreOK _ B c} (hs : startCore hwf 0 args snap = .ok ⟨B, c, h⟩) :
    ∃ B₁ c₁ h₁, startCore hwf₁ 0 args snap = .ok ⟨B₁, c₁, h₁⟩ ∧
      ∀ {O : Type} [DecidableEq O] (obs : M.W → O),
        Exec.OracleRefines hwf hwf₁ obs Wrong ⟨⟨c, .exec, 0, ()⟩, h⟩ ⟨⟨c₁, .exec, 0, ()⟩, h₁⟩ := by
  obtain ⟨ER, hok⟩ := decl_ok (M := M)
  have hblocks : ∀ g ∈ (⟨#[declSrc], #[]⟩ : LModule M).funcs, g.All A.InsnOK A.TermOK := by
    intro g hg b hb
    simp only [List.mem_toArray, List.mem_singleton] at hg
    subst hg
    simp only [declSrc, List.mem_toArray, List.mem_singleton] at hb
    subst hb
    refine ⟨fun i hi => ?_, fun _ => trivial⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · trivial
    · exact A.str _
    · exact declare_ok A _ _ _
    · trivial
    · trivial
  exact promote_sound_cell A _ hwf hwf₁ (hok.withRules A.InsnOK A.TermOK hblocks
    (fun g hg => by simp at hg)) (fun _ h => h) (fun _ h => h) 0 args snap hsnap hargs hs

/-- The rules of the base's declarations, in a real environment, are quiet: their trees return at
once on every operand list. -/
example (σ : Type) [Store σ] (t : Ty) :
    Effects.FnAll (fun r => ∃ x, r = .ret x) _ (WhileSem.rule.base.declareCell σ t) :=
  fun _ _ => ⟨_, rfl⟩

example (σ : Type) [Store σ] (t : Ty) :
    Effects.FnAll (fun r => ∃ x, r = .ret x) _ (WhileSem.rule.base.declareValue σ t) :=
  fun _ _ => ⟨_, rfl⟩

/-! The certificate says nothing about the claims: it also relates `declSrc` to a target that
drops the declaration, and to one that declares another text.  That the pass keeps every claim
is a statement of its own (`StrataDyn/RefToRegProps.lean`). -/

/-- A target with no declaration of the stored value. -/
def claimDropped : LBody M where
  name := .base
  ret := M.int
  slots := 8
  params := [M.int]
  blocks := #[⟨Label.exit, [(0, M.int)], [], [.refNew 1 M.int 0], retOf 0⟩]

/-- A target that declares the stored value with another claim, `"str"`. -/
def claimChanged : LBody M where
  name := .base
  ret := M.int
  slots := 8
  params := [M.int]
  blocks := #[
    ⟨Label.exit, [(0, M.int)], [],
      [.refNew 1 M.int 0, .const 6 ⟨M.str, M.ofStr "str"⟩, declare 7 [0, 6] [M.int, M.str]],
      retOf 0⟩]

/-- Membership in a list of facts, by evaluation, or a fact about these targets' shapes. -/
local macro "okc" : tactic =>
  `(tactic| first | decide | (simp only [declare, LInsn.dst]; decide) |
    simp [paramsOf, declSrc, claimDropped, claimChanged])

/-- The certificate accepts a target that drops the declaration. -/
theorem claim_dropped_ok : PromotionOK (M := M) ⟨#[declSrc], #[]⟩ ⟨#[claimDropped], #[]⟩ := by
  refine ⟨fun _ _ => [], rfl, rfl, fun i hi => ?_, fun k hk => absurd hk (by okc)⟩
  match i, hi with
  | 0, _ =>
    refine ⟨by okc, fun _ => [.eq 0 0], fun j hj => ?_, ⟨rfl, by okc, by okc, ?_⟩, rfl, rfl, rfl⟩
    · match j, hj with
      | 0, _ =>
        exact ⟨by okc, .newProm (u := 0) (by okc) (by okc) <| .srcQuiet trivial <|
          .srcQuiet (declare_quiet _ _ _) <| .setProm (u := 0) (by okc) (by okc) (by okc) <|
          .getProm (u := 0) (by okc) <|
          .term (.case trivial .nil (.cons ⟨rfl, .cons (by okc) .nil⟩ .nil))⟩
      | n + 1, hj => exact absurd hj (by okc)
    · intro φ hφ
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hφ
      rcases hφ with rfl
      exact ⟨0, by okc, by okc, rfl⟩
  | n + 1, hi => exact absurd hi (by okc)

/-- The certificate accepts a target that declares another claim. -/
theorem claim_changed_ok : PromotionOK (M := M) ⟨#[declSrc], #[]⟩ ⟨#[claimChanged], #[]⟩ := by
  refine ⟨fun _ _ => [], rfl, rfl, fun i hi => ?_, fun k hk => absurd hk (by okc)⟩
  match i, hi with
  | 0, _ =>
    refine ⟨by okc, fun _ => [.eq 0 0], fun j hj => ?_, ⟨rfl, by okc, by okc, ?_⟩, rfl, rfl, rfl⟩
    · match j, hj with
      | 0, _ =>
        exact ⟨by okc, .newProm (u := 0) (by okc) (by okc) <| .srcQuiet trivial <|
          .srcQuiet (declare_quiet _ _ _) <| .tgtQuiet trivial <|
          .tgtQuiet (declare_quiet _ _ _) <| .setProm (u := 0) (by okc) (by okc) (by okc) <|
          .getProm (u := 0) (by okc) <|
          .term (.case trivial .nil (.cons ⟨rfl, .cons (by okc) .nil⟩ .nil))⟩
      | n + 1, hj => exact absurd hj (by okc)
    · intro φ hφ
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hφ
      rcases hφ with rfl
      exact ⟨0, by okc, by okc, rfl⟩
  | n + 1, hi => exact absurd hi (by okc)

/-- A rule with no operands whose tree writes the int `1` into the cell at location `0`. -/
def writes (d : Nat) : LInsn M :=
  .sem .base d [] M.unit []
    ⟨(0, #[]), [], [], fun _ => .vis (.set M.int 0 (M.ofInt 1)) fun _ => .ret M.unitVal⟩
    (.vis (.set M.int 0 (M.ofInt 1)) fun _ => .ret M.unitVal) [] []

/-- A rule whose tree writes a cell is not quiet. -/
theorem writes_not_quiet (d : Nat) : ¬ QuietInsn (writes (M := M) d) := by
  intro hq
  obtain ⟨⟨_, h⟩, -⟩ := hq
  cases h

/-- So the certificate adds no rule that writes a cell to the target: no case relates such a
target-only instruction to the source. -/
example (X : CertEnv M) (E : Nat → List Fact) (g g₁ : LBody M) (F : List Fact) (t t₁ : LTerm M)
    (d : Nat) (is₁ : List (LInsn M)) : ¬ CodeOK X E g g₁ F [] t (writes d :: is₁) t₁ := by
  intro h
  cases h with
  | tgtQuiet hq _ => exact writes_not_quiet d hq

/-- Nor does it add a write of a cell by the machine to the target. -/
example (X : CertEnv M) (E : Nat → List Fact) (g g₁ : LBody M) (F : List Fact) (t t₁ : LTerm M)
    (d c v : Nat) (ty : Ty) (is₁ : List (LInsn M)) :
    ¬ CodeOK X E g g₁ F [] t (.refSet d ty c v :: is₁) t₁ := by
  intro h
  cases h with
  | tgtQuiet hq _ => exact hq

end


/--
info: 'Strata.Dyn.RefToRegSoundTest.param_cell_ok' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms param_cell_ok

/--
info: 'Strata.Dyn.RefToRegSoundTest.get_param_ok' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms get_param_ok

/--
info: 'Strata.Dyn.RefToRegSoundTest.decl_ok' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms decl_ok

/--
info: 'Strata.Dyn.RefToRegSound.refToReg_sound_cell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms refToReg_sound_cell

/--
info: 'Strata.Dyn.RefToRegSound.refToReg_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms refToReg_sound

/--
info: 'Strata.Dyn.RefToRegSound.refToReg_sound_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms refToReg_sound_eq

/--
info: 'Strata.Dyn.RefToRegSound.refToReg_sound_runs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms refToReg_sound_runs

/--
info: 'Strata.Dyn.WhileCert.refToReg_sound_while' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms WhileCert.refToReg_sound_while

/--
info: 'Strata.Dyn.RefToRegSound.promote_sound_cell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms promote_sound_cell

/--
info: 'Strata.Dyn.RefToRegSound.promote_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms promote_sound

/--
info: 'Strata.Dyn.RefToRegSound.step_good' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms step_good

end Strata.Dyn.RefToRegSoundTest
