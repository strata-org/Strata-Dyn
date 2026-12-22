/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.WF
public import StrataDyn.Build
public import StrataDyn.DDM
public import StrataDyn.DDMRead
public import StrataDyn.LoopRecordAttr
public import StrataDyn.NameTextProps
public import StrataDynTest.DSLTest
-- For the bodies of `ToDDM.nameText` and `ToDDM.nameOfText`.
import all StrataDyn.DDM
import StrataDyn.Env.WF
import StrataDyn.DSL
-- The builder, the checker, the printer and the reader run as compiled code below.
meta import StrataDyn.Build
meta import StrataDyn.DDM
meta import StrataDyn.DDMRead
meta import StrataDyn.LoopRecordAttr
meta import StrataDyn.WF
meta import StrataDyn.Env.WF
meta import StrataDynTest.DSLTest

set_option autoImplicit false

/-!
# Names read back as printed

A name's text quotes each string segment that would not read back as it is: one with a `.`, a
`«` or a line break in it, or of digits only, and the one-segment name `_`, which is how the root
prints.  First the texts, then names read back from their texts, then modules printed and read
back, compared by the names they mention: when two names print alike, the module read back
prints the same text as the original, so only a comparison of names sees the difference.
-/

namespace Strata.Dyn.NameTextTest

open Strata.Dyn.DSLTest

/-- `s`, a name of one segment. -/
private def nm (s : String) : Name := .str .base s

/-- The segments `ss`, root first. -/
private def nms (ss : List String) : Name := ss.foldl Name.str .base

/-! ## Texts -/

-- Ordinary names print as their segments, dotted.
#guard ToDDM.nameText (nms ["m", "f"]) == "m.f"
#guard ToDDM.nameText (.num (nm "entry") 0) == "entry.0"
#guard ToDDM.nameText (.num (nm "_") 0) == "_.0"
#guard ToDDM.nameText (nms ["m", "<module>"]) == "m.<module>"
#guard ToDDM.nameText (nms ["m", "_"]) == "m._"
#guard ToDDM.nameText (nms ["a", "", "b"]) == "a..b"
#guard ToDDM.nameText (nm "") == ""
#guard ToDDM.nameText (nms ["a»b", "c\\d", "x«y"]) == "a»b.c\\d.«x«y»"
#guard ToDDM.nameText .base == "_"

-- A segment with a `.`, a `«` or a line break, or of digits only, is quoted, and so is the one
-- segment `_`.
#guard ToDDM.nameText (nm "x.y") == "«x.y»"
#guard ToDDM.nameText (nms ["m", "x.y"]) == "m.«x.y»"
#guard ToDDM.nameText (nm "0") == "«0»"
#guard ToDDM.nameText (.num .base 0) == "0"
#guard ToDDM.nameText (nm "007") == "«007»"
#guard ToDDM.nameText (nm "_") == "«_»"
#guard ToDDM.nameText (nm "«a") == "««a»"
-- Inside the quotes, `\`, `»` and a line break are written `\\`, `\»` and `\n`.
#guard ToDDM.nameText (nm "a\nb») \\c.d") == "«a\\nb\\») \\\\c.d»"

/-! ## Names read back from their texts -/

/-- Names of every kind of segment, at each position. -/
private def samples : List Name :=
  let odd := ["x.y", "0", "007", "_", "«", "«a", "a\nb", "a\r\nb", "x»", "\\", "a.\\n»", "", "."]
  let plain := ["f", "_", "<module>", "café", "a b", "a»b", "x\\y"]
  [.base, .num .base 0, .num .base 100000000000] ++
    (odd ++ plain).flatMap fun s =>
      [nm s, nms ["m", s], nms [s, "m"], .num (nm s) 3, .num (nms ["m", s]) 0,
        .str (.num .base 1) s, nms ["a", s, "b"], nms [s, s]]

-- The printer and the reader use `Name.text` and `Name.ofText`, and `Name.ofOpText` for
-- operations, so the theorems about these hold for them: every name reads back as printed, and
-- no name's text holds a line break.
example (n : Name) : ToDDM.nameOfText (ToDDM.nameText n) = n := Name.ofText_text n
example (n : Name) : '\n' ∉ (ToDDM.nameText n).toList := Name.newline_not_mem_text n
example (n : Name) : ToDDM.opOfText (Name.opText n) = n := Name.ofOpText_opText n

/-- info: 'Strata.Dyn.Name.ofText_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Name.ofText_text

/-- info: 'Strata.Dyn.Name.newline_not_mem_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Name.newline_not_mem_text

-- The compiled code runs the library's own implementations of the string functions, so the
-- round trip is checked on samples as well.
#guard samples.all fun n => ToDDM.nameOfText (ToDDM.nameText n) == n

-- Text the printer doesn't write reads one way too: quotes may cover part of a segment, and an
-- unclosed quote runs to the end of the text.
#guard ToDDM.nameOfText "a«.»b.c" == nms ["a.b", "c"]
#guard ToDDM.nameOfText "«a" == nm "a"
#guard ToDDM.nameOfText "m.«1»" == nms ["m", "1"]
#guard ToDDM.nameOfText "m.1" == .num (nm "m") 1
#guard ToDDM.nameOfText "_" == .base

/-! ## Modules printed and read back

`Dotted` declares operations and types in pairs whose names printed alike before quoting: the
operation `t."x.y"`, of one segment after `t`, and `t.x.y`, of two; the type `t."a.b"` and
`t.a.b`. -/

/-- Pairs of names that print alike unless quoted. -/
public environment Dotted extends Base where
  namespace t
  open base
  /-- The type `t."a.b"`. -/
  type «a.b»
  /-- An operation of one segment after `t`: `t."x.y"`. -/
  insn «x.y» : Int
  /-- A value of the type `t."a.b"`. -/
  insn mkOne : «a.b»
  end t
  namespace t.a
  /-- The type `t.a.b`. -/
  type b
  end t.a
  namespace t.x
  open base
  /-- An operation of two segments after `t`: `t.x.y`. -/
  insn y : Int
  end t.x
  namespace t
  /-- A value of the type `t.a.b`. -/
  insn mkTwo : a.b
  end t
  open base
  /-- A terminator of the one segment `jump`, as the base's `jump` prints. -/
  pure terminal insn jump (^k)
  /-- An operation of the one segment `branch`, as the base's `branch` prints. -/
  insn branch : Int
  /-- A terminator of the one segment `unreachable`, as the base's `unreachable` prints. -/
  writes terminal insn unreachable

open Strata.Dyn.Build (freshVal emitConst emitFunc emitApply emitGhost finishBlock build FailedFunc
  region)
open Strata.Dyn.Build.Raw (freshLabel startBlock startFreshBlock goto)

private abbrev E := Dotted.env

/-- What `build` gives: a checked function, or the `FailedFunc`. -/
private abbrev Built := Except (FailedFunc E Unit Unit) {fn : Func E Unit // fn.WF}

/-- The names of the types in `t`. -/
private def typeNames {env : Env Unit} {scope : Array Kind} (t : TypeExpr env scope) : List Name :=
  t.fold (fun _ _ => []) (fun n as => n :: as.toList.flatten) (fun es => es.toList.flatten)

/-- The names that block `b` mentions: its label, the operations it applies, and the functions
and ghosts it refers to. -/
private def blockNames {env : Env Unit} {α : Type} (b : Block env α) : List Name :=
  b.label.name :: (b.instrs.toList.filterMap fun
    | .apply _ _ r .. => some r.name
    | .const _ _ (.func f) => some f
    | .const _ _ (.ghost g) => some g
    | .const .. => none) ++ [match b.term with | .apply _ r .. => r.name]

/-- Every name that module `m` mentions, as keys in order: the module's, its ghosts' and functions',
their values' and the types of their values, the labels, the operations applied and the functions
and ghosts referred to.  Two modules mention the same names exactly when these are equal. -/
private def mentions {env : Env Unit} [base ≼ env] {α : Type} (m : Module.Raw env α) : List Nat :=
  let ghostNames (g : Ghost env α) : List Name := g.name :: g.names.toList ++ typeNames g.type
  let fnNames (f : Func env α) : List Name :=
    f.name :: f.names.toList ++ typeNames f.retType ++
      (f.params.toList ++ f.defs).flatMap (typeNames ·.type)
  (m.name :: m.ghosts.toList.flatMap ghostNames ++ m.funcs.toList.flatMap fnNames ++
    m.allBlocks.flatMap blockNames).map Name.key

/-- The module `name` of the functions `fs`, checked, or what `Module.ofChecked` names. -/
private def moduleOf {α : Type} (name : Name) (fs : Array (Except (FailedFunc E α Unit)
    {fn : Func E α // fn.WF})) (info : α) : Except String (Module E α) := do
  let fs ← fs.mapM fun | .ok f => pure f | .error _ => throw "a function was not built"
  (Module.ofChecked name fs info).mapError fun bad => s!"not well formed: {bad.map ToDDM.nameText}"

/-- Whether module `m`, built, printed in full and read back, mentions the same names, or the
diagnostics. -/
private def readsBack (m : Except String (Module E Unit)) : IO Unit := do
  match m with
  | .error e => IO.println e
  | .ok m =>
    match ← Module.read E (m.format .full) "t.dyn" with
    | .error e => IO.println e
    | .ok r => IO.println s!"the same names: {mentions m.raw == mentions r.raw}"

/-! ### Operations and types

`m.P` applies `t."x.y"`, then `t.x.y`.  Before quoting, its text read back as a module that
applies `t.x.y` twice, with no error. -/

private def applies : Built :=
  build (nms ["m", "P"]) Base.Int () do
    let _ ← startFreshBlock #[] "entry"
    let a ← emitApply (nm "a") Base.Int Dotted.«x.y».ref #[]
    let _ ← emitApply (nm "b") Base.Int Dotted.y.ref #[]
    finishBlock (.ret () a)

/-- info: the same names: true -/
#guard_msgs in
#eval readsBack (moduleOf (nm "m") #[applies] ())

/-- `m.T` defines a value of the type `t."a.b"`, then one of `t.a.b`. -/
private def typed : Built :=
  build (nms ["m", "T"]) Base.Int () do
    let _ ← startFreshBlock #[] "entry"
    let _ ← emitApply (nm "c") Dotted.«a.b» Dotted.mkOne.ref #[]
    let _ ← emitApply (nm "d") Dotted.b Dotted.mkTwo.ref #[]
    let z ← emitConst (nm "z") (.int 0)
    finishBlock (.ret () z)

/-- info: the same names: true -/
#guard_msgs in
#eval readsBack (moduleOf (nm "m") #[typed] ())

/-! The base's `jump`, `branch` and `unreachable` print without `base.`, so an operation of one of
these names, of one segment, is written in quotes. -/

/-- `m.J` ends a block with the environment's `jump`, the next with the base's, and defines a value
with the environment's `branch`. -/
private def jumps : Built :=
  build (nms ["m", "J"]) Base.Int () do
    let _ ← startFreshBlock #[] "entry"
    let l ← freshLabel "next"
    finishBlock (.apply () Dotted.jump.ref ⟨#[], rfl⟩ #[] #[goto l #[]] #[])
    startBlock l
    let l' ← freshLabel "last"
    finishBlock (.jump () (goto l' #[]))
    startBlock l'
    let a ← emitApply (nm "a") Base.Int Dotted.branch.ref #[]
    finishBlock (.ret () a)

/-- info: module m {
  func @m.J() -> base.Int {
    entry.0():
      |«jump»| ^next.0()
    next.0():
      jump ^last.0()
    last.0():
      %a.0 : base.Int = |«branch»|
      ret(%a.0)
  }
}
the same names: true -/
#guard_msgs in
#eval do
  let m := moduleOf (nm "m") #[jumps] ()
  if let .ok m := m then IO.print (m.format .full)
  readsBack m

/-- `m.U` ends its block with the environment's `unreachable`. -/
private def stops : Built :=
  build (nms ["m", "U"]) Base.Int () do
    let _ ← startFreshBlock #[] "entry"
    finishBlock (.apply () Dotted.unreachable.ref ⟨#[], rfl⟩ #[] #[] #[])

/-- info: the same names: true -/
#guard_msgs in
#eval readsBack (moduleOf (nm "m") #[stops] ())

-- The texts of these operations, and of others.
#guard Name.opText (.str (nm "base") "jump") == "jump"
#guard Name.opText (nm "jump") == "«jump»"
#guard Name.opText (nm "unreachable") == "«unreachable»"
#guard Name.opText (nms ["t", "jump"]) == "t.jump"
#guard Name.opText (.str (nm "base") "refGet") == "base.refGet"
#guard Name.ofOpText "branch" == .str (nm "base") "branch"
#guard Name.ofOpText "«branch»" == nm "branch"

/-- info: 'Strata.Dyn.Name.ofOpText_opText' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Name.ofOpText_opText

/-- info: 'Strata.Dyn.Name.newline_not_mem_opText' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Name.newline_not_mem_opText

-- In hand-written text, a bare `jump` is the base's, even where the environment has its own.
/-- info: [base.jump, base.jump] -/
#guard_msgs in
#eval do
  let text := "module m {\n  func @m.H() -> base.Int {\n    entry.0():\n      jump ^next.0()\n    \
    next.0():\n      %a.0 : base.Int = |«branch»|\n      ret(%a.0)\n  }\n}\n"
  match ← Module.read E text "t.dyn" with
  | .error e => IO.println e
  | .ok m => IO.println (m.raw.allBlocks.map fun (b : Block E Info) => match b.term with
      | .apply _ r .. => ToDDM.nameText r.name)

-- A message names an operation as it is written, and the base's control flow by its full name.
private def readsOp (insn : String) : IO Unit := do
  let text := s!"module m \{\n  func @m.H() -> base.Int \{\n    entry.0():\n      {insn}\n      \
    ret(%a.0)\n  }\n}\n"
  match ← Module.read E text "t.dyn" with
  | .error e => IO.println e
  | .ok _ => IO.println "read"

/--
info: t.dyn:4:6: «jump» ends a block, so it defines no value
t.dyn:4:6: base.branch ends a block, so it defines no value
t.dyn:4:6: unknown operation foo.007
t.dyn:4:6: unknown operation t.«x.z»
-/
#guard_msgs in
#eval do
  readsOp "%a.0 : base.Int = |«jump»|"
  readsOp "%a.0 : base.Int = branch"
  readsOp "%a.0 : base.Int = foo.007"
  readsOp "%a.0 : base.Int = |t.«x.z»|"

/-! ### Ghosts -/

/-- The module `m` of the ghost `m."x.y"` and the ghost `m."0"`, whose initializer reads the cell
of the first. -/
private def ghosts : Except String (Module E Unit) := do
  let a := nms ["m", "x.y"]
  let gs ← #[Build.ghost (env := E) a Base.Int none none (),
      Build.ghost (env := E) (nms ["m", "0"]) (Base.Ref Base.Int)
        (some do finishBlock (.ret () (← emitGhost a Base.Int))) none ()].mapM fun
    | .ok g => pure g
    | .error _ => throw "a ghost was not built"
  (Module.ofChecked (nm "m") #[] () (ghosts := gs)).mapError fun bad =>
    s!"not well formed: {bad.map ToDDM.nameText}"

/-- info: the same names: true -/
#guard_msgs in
#eval readsBack ghosts

/-! ### Names of the module

Each module below is named, and names its function, values and labels, with one kind of
segment that is quoted.  Its function refers to itself, so that its name is also read as an
operand. -/

/-- The module `mod` of one function `fn`, which takes a value named `v`, refers to itself, and
jumps from its entry to the block `lbl`. -/
private def named (mod fn v : Name) (lbl : Label) : Except String (Module E Unit) :=
  moduleOf mod #[build fn Base.Int () do
    let x ← freshVal v Base.Int
    let _ ← startFreshBlock #[x] "entry"
    let _ ← emitFunc fn (Base.Fn (TypeList.ofTypes #[Base.Int]) Base.Int)
    finishBlock (.jump () (goto lbl #[]))
    startBlock lbl
    let c ← emitConst v (.int 1)
    finishBlock (.ret () c)] ()

/-- info: the same names: true -/
#guard_msgs in
#eval readsBack (named (nm "x.y") (nms ["x.y", "f.g"]) (nm "v.w") ⟨nm "l.k"⟩)

/-- info: the same names: true -/
#guard_msgs in
#eval readsBack (named (nm "0") (nms ["0", "1"]) (nm "2") ⟨nm "3"⟩)

-- The numeric segments that the string segments above would read back as.
/-- info: the same names: true -/
#guard_msgs in
#eval readsBack (named (.num .base 0) (.num (.num .base 0) 1) (.num .base 2) ⟨.num .base 3⟩)

/-- info: the same names: true -/
#guard_msgs in
#eval readsBack (named (nm "_") (nms ["_", "f"]) (nm "_") ⟨nm "_"⟩)

-- A line break: the printer indents the line after it, and the text keeps none.
/-- info: the same names: true -/
#guard_msgs in
#eval readsBack (named (nm "a\nb") (nms ["a\nb", "f\r\ng"]) (nm "v\n") ⟨nm "\nl"⟩)

/-- info: the same names: true -/
#guard_msgs in
#eval readsBack (named (nm "«m") (nms ["«m", "f»"]) (nm "v\\w»") ⟨nm "«»"⟩)

/-! ### Attributes and loop records

A function's attribute key, a record's field keys, and the labels of a loop record are names
too.  The record has the field `"x.y"` and the field `x.y`, which read back as two fields, not
as one field twice. -/

/-- The attributes of `m.L`: a loop record whose head is `head`, then `key = {"x.y" = 1, x.y =
2}`. -/
private def attrs (head : Label) (key : Name) : Array Attr :=
  #[(nms ["t", "loops"], .list #[LoopRecord.toAttrValue { head, done := none }]),
    (key, .record #[(nm "x.y", .const (.int 1)), (nms ["x", "y"], .const (.int 2))])]

/-- The module `m` of the function `m.L`, whose loop head is the block `head`, with `attrs head
key`. -/
private def withAttrs (head : Label) (key : Name) : Except String (Module E Info) := do
  let f ← match build (nms ["m", "L"]) Base.Int ({} : Info) do
      let _ ← startFreshBlock #[] "entry"
      finishBlock (.jump {} (goto head #[]))
      startBlock head
      let c ← emitConst (nm "c") (.int 0)
      finishBlock (.ret {} c) with
    | .ok f => pure (Func.setInfo f { attrs := attrs head key })
    | .error _ => throw "not built"
  (Module.ofChecked (nm "m") #[f] {}).mapError fun bad => s!"not well formed: {bad.map ToDDM.nameText}"

/-- The loop records and the attribute keys and field keys of the module read back from the
full text of `withAttrs head key`, or the diagnostics. -/
private def attrsBack (head : Label) (key : Name) : IO Unit := do
  match withAttrs head key with
  | .error e => IO.println e
  | .ok m =>
    match ← Module.read E (m.format .full) "t.dyn" with
    | .error e => IO.println e
    | .ok r =>
      let as := r.raw.funcs.toList.flatMap (·.info.attrs.toList)
      let fields := as.flatMap fun | (_, .record fs) => fs.toList.map (·.1) | _ => []
      IO.println s!"loop record: {LoopRecord.ofAttrs? (nms ["t", "loops"]) as.toArray ==
        some [{ head, done := none }]}, keys: {as.map (·.1) == [nms ["t", "loops"], key]}, \
        fields: {fields == [nm "x.y", nms ["x", "y"]]}"

/-- info: loop record: true, keys: true, fields: true -/
#guard_msgs in
#eval attrsBack ⟨.num (nm "head") 0⟩ (nms ["py", "facts"])

/-- info: loop record: true, keys: true, fields: true -/
#guard_msgs in
#eval attrsBack ⟨.num (nm "x.y") 0⟩ (nms ["py", "x.y"])

/-- info: loop record: true, keys: true, fields: true -/
#guard_msgs in
#eval attrsBack ⟨nm "7"⟩ (nms ["py", "7"])

end Strata.Dyn.NameTextTest
