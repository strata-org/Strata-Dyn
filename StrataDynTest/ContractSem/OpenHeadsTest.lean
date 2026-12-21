/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDynTest.ContractSem.OpenTheory
public import StrataDyn.Lower.Convert.Reach
public import StrataDyn.Exec.Base
import StrataDyn.Env.WF
import StrataDyn.DSL
-- The `#guard`s below run as compiled code.
meta import StrataDyn.Lower.Convert.Reach
meta import StrataDynTest.ContractSem.OpenTheory

set_option autoImplicit false

/-!
# A theory's heads from the lowering's fixed point

A theory names the type heads whose values hold no handle (`Theory.heads`, which `Ty.freeBy`
reads).  `headsOf` computes them from the lowering's own fixed point over the datatypes,
`Convert.reaching`, with a conservative `here`: a type may hold a handle if one of its heads is
neither a datatype nor a primitive listed as free, so `base.Ref`, `base.Fn` and every unlisted
primitive.  A head of a table is free if some Dyn type has it and every Dyn type that has it is a
listed primitive or a datatype outside reaching's set.

* On `OpenTest`, `headsOf` gives `OpenTheory.heads`.
* On `HeadsTest`, reaching's set and `headsOf` are pinned on nested, recursive, mutually recursive
  and shared datatypes, on `base.Sequence` at a free and at a ref argument, on an unlisted
  primitive, and on a chain that takes every round of the fixed point.
-/

namespace Strata.Dyn.ContractSemTest.OpenHeads

open Exec ContractSem

/-! ## From reaching's set to heads -/

@[expose] public section

/-- The Dyn types of `env` in declaration order: its primitive types and its datatypes. -/
def typeNames (env : Env Unit) : List Name :=
  env.entries.toList.flatMap fun
    | .type r => [r.name]
    | .data g => g.members.toList.map (·.decl.name)
    | .insn _ => []

/-- Whether `n` is a datatype of `env`. -/
def isData (env : Env Unit) (n : Name) : Bool := (env.dataOf? n).isSome

/-- Whether `free` lists the primitive `n` as free.  A ref's and a closure's types never are. -/
def listed (free : List Name) (n : Name) : Bool :=
  free.contains n && n != Base.Ref.name && n != Base.Fn.name

/-- Whether a value of type `t` may hold a handle itself or in a type argument: one of `t`'s heads
is neither a datatype of `env` nor a primitive that `free` lists. -/
def handleHere (env : Env Unit) (free : List Name) (t : TypeExpr.Raw) : Bool :=
  (Convert.typeHeads t).any fun h => !isData env h && !listed free h

/-- The datatypes of `env` whose values may hold a handle: reaching's set at `handleHere`. -/
def handles (env : Env Unit) (free : List Name) : Std.HashSet Name :=
  Convert.reaching env (handleHere env free)

/-- Whether the values of the Dyn type `n` hold no handle: `n` is a datatype outside `set`, the
datatypes whose values may hold one, or a primitive that `free` lists. -/
def nameFree (env : Env Unit) (free : List Name) (set : Std.HashSet Name) (n : Name) : Bool :=
  if isData env n then !set.contains n else listed free n

/-- **The heads whose values hold no handle**, in the numbering of `env`'s table `M`: a head that
some Dyn type of `env` has, and each of whose Dyn types is free (`nameFree`).  A head that two Dyn
types share is free only if both are. -/
def headsOf (env : Env Unit) (M : Exec.Model) (free : List Name) : Nat → Bool :=
  let set := handles env free
  let names := typeNames env
  fun h =>
    let at_ := names.filter (M.typeIndex.find? · == some h)
    !at_.isEmpty && at_.all (nameFree env free set)

/-- Whether `s` holds exactly the names `xs`, which are distinct. -/
def isSet (s : Std.HashSet Name) (xs : List Name) : Bool :=
  xs.eraseDups.length == xs.length && s.size == xs.length && xs.all s.contains

end

/-! ## `OpenTest`

The listed primitives are `ot.Pred` and the base's primitives other than `base.Ref` and
`base.Fn`.  A ref's value is a cell and a closure's value is a code pointer with its captured
cells, so neither is free, listed or not.  `base.Unit` and `base.Except` are datatypes outside
reaching's set: `Unit` has no field, and `Except`'s fields are at its parameters, which
`Ty.freeBy` checks at each tag's arguments. -/

/-- `OpenTest`'s primitives whose values hold no handle. -/
def openFree : List Name :=
  [Base.Bool.name, Base.Int.name, Base.Float64.name, Base.String.name, Base.Sequence.name,
    Base.Loc.name, OpenTest.Pred.name]

/-- `headsOf` on `OpenTest`, at its table. -/
def openHeads : Nat → Bool := headsOf OpenTest.env OpenSem.model openFree

-- `reaching` takes no instance argument, so it reads an environment that doesn't extend Core's
-- vocabulary, as `OpenTest` doesn't.
example : Env Unit → (TypeExpr.Raw → Bool) → Std.HashSet Name := @Convert.reaching

-- No datatype of `OpenTest` may hold a handle.
#guard isSet (handles OpenTest.env openFree) []

-- The table has 11 heads; at each of them and at four beyond, `headsOf` is `OpenTheory.heads`,
-- which is free exactly at `2` to `10`.
#guard OpenSem.model.typeNames.size == 11
#guard (List.range 15).all fun h => openHeads h == OpenTheory.heads h
#guard (List.range 15).filter openHeads == [2, 3, 4, 5, 6, 7, 8, 9, 10]

-- Without `ot.Pred` in the list, its head `10` isn't free.
#guard (List.range 15).filter
    (headsOf OpenTest.env OpenSem.model (openFree.erase OpenTest.Pred.name))
  == [2, 3, 4, 5, 6, 7, 8, 9]

-- Listing `base.Ref` and `base.Fn` doesn't make their heads `0` and `1` free.
#guard (List.range 15).filter
    (headsOf OpenTest.env OpenSem.model (Base.Ref.name :: Base.Fn.name :: openFree))
  == [2, 3, 4, 5, 6, 7, 8, 9, 10]

/-! ## Datatypes -/

/-- Datatypes that hold a handle, or hold none, in each way that a field can. -/
public environment HeadsTest extends Base where
  namespace hd
  open base
  /-- A primitive with `base.Int`'s Lean type, so with its head. -/
  type Word
  /-- A primitive that no list names as free. -/
  type Opaque
  data Words where
    | words (w : Word)
  data HoldsOpaque where
    | holdsOpaque (o : Opaque)
  -- Nested: through `Sequence`.
  data Rose where
    | rose (label : Int) (kids : Sequence Rose)
  data RefRose where
    | refRose (label : Ref Int) (kids : Sequence RefRose)
  -- Recursive.
  data IntList where
    | nil
    | cons (head : Int) (tail : IntList)
  data RefList where
    | rnil
    | rcons (head : Ref Int) (tail : RefList)
  -- Mutually recursive.
  mutual
    data Even where
      | zero
      | succE (pred : Odd)
    data Odd where
      | succO (pred : Even)
  end
  mutual
    data REven where
      | rzero
      | rsuccE (pred : ROdd)
    data ROdd where
      | rsuccO (pred : REven) (r : Ref Int)
  end
  -- Shared: `Point` by `Segment` and `Labeled`, `Cell` by `UseA` and `UseB`.
  data Point where
    | point (x y : Int)
  data Segment where
    | segment (a b : Point)
  data Labeled where
    | labeled (p : Point) (name : String)
  data Cell where
    | cell (r : Ref Int)
  data UseA where
    | useA (c : Cell)
  data UseB where
    | useB (c : Cell) (n : Int)
  -- `Sequence` at a free argument and at a ref argument.
  data Ints where
    | ints (xs : Sequence Int)
  data Refs where
    | refs (xs : Sequence (Ref Int))
  -- A chain, declared last to first.
  mutual
    data D3 where
      | d3 (x : D2)
    data D2 where
      | d2 (x : D1)
    data D1 where
      | d1 (r : Ref Int)
  end
  -- A closure in a field.
  data Callback where
    | callback (f : Fn [Int] Int)
  end hd

/-- `hd.Opaque`'s Lean type. -/
public structure OpaqueVal where
  n : Nat

attribute [dyn_type HeadsTest.Word] Int
attribute [dyn_type HeadsTest.Opaque] OpaqueVal

#dyn_types HeadsTest

public section
#dyn_sem_table HeadsSem for HeadsTest
end

/-- `HeadsTest`'s primitives whose values hold no handle: `OpenTest`'s base ones and `hd.Word`,
but not `hd.Opaque`. -/
def headsFree : List Name :=
  [Base.Bool.name, Base.Int.name, Base.Float64.name, Base.String.name, Base.Sequence.name,
    Base.Loc.name, HeadsTest.Word.name]

/-- Whether reaching's set holds each of `ns`. -/
def inSet (ns : List Name) : List Bool := ns.map (handles HeadsTest.env headsFree).contains

/-- `headsOf` on `HeadsTest`, at its table. -/
def hdHeads : Nat → Bool := headsOf HeadsTest.env HeadsSem.model headsFree

/-- `headsOf` at each of `ns`'s heads. -/
def freeAt (ns : List Name) : List (Option Bool) :=
  ns.map fun n => (HeadsSem.model.typeIndex.find? n).map hdHeads

-- Nested: `Rose` recurses through `Sequence` and holds no handle; `RefRose` holds a ref.
#guard inSet [HeadsTest.Rose.name, HeadsTest.RefRose.name] == [false, true]
#guard freeAt [HeadsTest.Rose.name, HeadsTest.RefRose.name] == [some true, some false]

-- Recursive.
#guard inSet [HeadsTest.IntList.name, HeadsTest.RefList.name] == [false, true]
#guard freeAt [HeadsTest.IntList.name, HeadsTest.RefList.name] == [some true, some false]

-- Mutually recursive: `ROdd` holds a ref, and `REven` holds an `ROdd`.
#guard inSet [HeadsTest.Even.name, HeadsTest.Odd.name, HeadsTest.REven.name,
    HeadsTest.ROdd.name]
  == [false, false, true, true]
#guard freeAt [HeadsTest.Even.name, HeadsTest.Odd.name, HeadsTest.REven.name,
    HeadsTest.ROdd.name]
  == [some true, some true, some false, some false]

-- Shared: both users of the free `Point` are free, and both users of `Cell`, which holds a ref,
-- may hold one.
#guard inSet [HeadsTest.Point.name, HeadsTest.Segment.name, HeadsTest.Labeled.name,
    HeadsTest.Cell.name, HeadsTest.UseA.name, HeadsTest.UseB.name]
  == [false, false, false, true, true, true]
#guard freeAt [HeadsTest.Point.name, HeadsTest.Segment.name, HeadsTest.Labeled.name,
    HeadsTest.Cell.name, HeadsTest.UseA.name, HeadsTest.UseB.name]
  == [some true, some true, some true, some false, some false, some false]

-- `Sequence`, listed, at a free argument and at a ref argument: in a datatype's field, and at a
-- tag, where `Ty.freeBy` reads the arguments.
#guard inSet [HeadsTest.Ints.name, HeadsTest.Refs.name] == [false, true]
#guard freeAt [Base.Sequence.name, HeadsTest.Ints.name, HeadsTest.Refs.name]
  == [some true, some true, some false]
#guard [HeadsSem.T.base.Sequence HeadsSem.T.base.Int,
    HeadsSem.T.base.Sequence (HeadsSem.T.base.Ref HeadsSem.T.base.Int),
    HeadsSem.T.base.Sequence HeadsSem.T.hd.Rose,
    HeadsSem.T.base.Sequence HeadsSem.T.hd.Refs,
    HeadsSem.T.base.Sequence (HeadsSem.T.base.Sequence HeadsSem.T.base.Int),
    HeadsSem.T.base.Except HeadsSem.T.base.Int HeadsSem.T.hd.Point,
    HeadsSem.T.base.Except (HeadsSem.T.base.Ref HeadsSem.T.base.Int) HeadsSem.T.base.Int,
    HeadsSem.T.base.Fn (.list [HeadsSem.T.base.Int]) HeadsSem.T.base.Int].map
    (Ty.freeBy hdHeads)
  == [true, false, true, false, true, true, false, false]

-- An unlisted primitive is never free, nor is a datatype or a tag that holds one.
#guard inSet [HeadsTest.HoldsOpaque.name] == [true]
#guard freeAt [HeadsTest.Opaque.name, HeadsTest.HoldsOpaque.name] == [some false, some false]
#guard Ty.freeBy hdHeads (HeadsSem.T.base.Sequence HeadsSem.T.hd.Opaque) == false

-- A closure in a field: `base.Fn`'s head is never free, so neither is `Callback`'s.
#guard inSet [HeadsTest.Callback.name] == [true]
#guard freeAt [Base.Fn.name, HeadsTest.Callback.name] == [some false, some false]

-- A shared head: `hd.Word` has `base.Int`'s head, free while both are listed; with `hd.Word`
-- unlisted, the head isn't free, and `Words` may hold a handle.
#guard HeadsSem.model.typeIndex.find? HeadsTest.Word.name ==
  HeadsSem.model.typeIndex.find? Base.Int.name
#guard inSet [HeadsTest.Words.name] == [false]
#guard freeAt [HeadsTest.Word.name, HeadsTest.Words.name] == [some true, some true]
#guard (handles HeadsTest.env (headsFree.erase HeadsTest.Word.name)).contains
  HeadsTest.Words.name
#guard (HeadsSem.model.typeIndex.find? Base.Int.name).map
    (headsOf HeadsTest.env HeadsSem.model (headsFree.erase HeadsTest.Word.name)) == some false

-- The chain: `D1` holds a ref, `D2` a `D1` and `D3` a `D2`.  Each round of the fixed point looks
-- at `D3`, `D2` and `D1` in this order and adds only one of them, `D1` first, so `D3` is in the
-- set only after three rounds.
#guard inSet [HeadsTest.D3.name, HeadsTest.D2.name, HeadsTest.D1.name] == [true, true, true]
#guard freeAt [HeadsTest.D3.name, HeadsTest.D2.name, HeadsTest.D1.name]
  == [some false, some false, some false]

-- The whole set, and the free heads of the whole table and three beyond it, in the table's
-- numbering: the base's free heads, then those of `Words`, `Rose`, `IntList`, `Even`, `Odd`,
-- `Point`, `Segment`, `Labeled` and `Ints`.
#guard isSet (handles HeadsTest.env headsFree)
  [HeadsTest.HoldsOpaque.name, HeadsTest.RefRose.name, HeadsTest.RefList.name,
    HeadsTest.REven.name, HeadsTest.ROdd.name, HeadsTest.Cell.name, HeadsTest.UseA.name,
    HeadsTest.UseB.name, HeadsTest.Refs.name, HeadsTest.D3.name, HeadsTest.D2.name,
    HeadsTest.D1.name, HeadsTest.Callback.name]
#guard HeadsSem.model.typeNames.size == 33
#guard (List.range 36).filter hdHeads ==
  [2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 15, 17, 18, 21, 22, 23, 27]
#guard ([Base.Unit.name, Base.Bool.name, Base.Int.name, Base.Float64.name, Base.String.name,
    Base.Sequence.name, Base.Except.name, Base.Loc.name, HeadsTest.Words.name,
    HeadsTest.Rose.name, HeadsTest.IntList.name, HeadsTest.Even.name, HeadsTest.Odd.name,
    HeadsTest.Point.name, HeadsTest.Segment.name, HeadsTest.Labeled.name,
    HeadsTest.Ints.name].filterMap
    HeadsSem.model.typeIndex.find?) ==
  [2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 15, 17, 18, 21, 22, 23, 27]

end Strata.Dyn.ContractSemTest.OpenHeads
