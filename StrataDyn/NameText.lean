/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Name

set_option autoImplicit false

/-!
# A name as text

`Name.text` writes a name as the printed IR spells it, and `Name.ofText` reads it back:
`Name.ofText (Name.text n) = n` for every name (`Name.ofText_text`, in `NameTextProps.lean`).
`Name.opText` and `Name.ofOpText` do the same for an operation's name, which the base's control
flow writes without `base.` (`Name.ofOpText_opText`).

* The root is `_`.
* Otherwise the segments, root first, joined by `.`.  A numeric segment is its decimal digits.
* A string segment is written as it is, unless it would read back as something else: when it
  holds a `.`, a `«` or a line break, or is a nonempty run of digits, which reads as a numeric
  segment.  Then it is written between `«` and `»`, with `\`, `»` and a line break written
  `\\`, `\»` and `\n`: `m.«x.y»`, `«0»`.
* The one-segment name `_` is written `«_»`, since `_` alone is the root.

So the text never holds a line break, which the printer would indent
(`Name.newline_not_mem_text`).

The reader takes `«` outside quotes as opening them, so quotes may also cover part of a segment
(`a«.»b` is the one segment `a.b`), and an unclosed quote runs to the end of the text.
-/

namespace Strata.Dyn

public section

@[expose] section

namespace Name

/-! ## Writing -/

/-- Whether the string segment `s` is written between quotes: it holds a `.`, a `«` or a line
break, or it is a nonempty run of digits. -/
def needsQuotes (s : String) : Bool :=
  s.contains (fun c => c == '.' || c == '«' || c == '\n') || (!s.isEmpty && s.all Char.isDigit)

/-- `c` written inside quotes, after `acc`. -/
def quoteChar (acc : String) (c : Char) : String :=
  if c == '\\' then acc ++ "\\\\"
  else if c == '»' then acc ++ "\\»"
  else if c == '\n' then acc ++ "\\n"
  else acc.push c

/-- A string segment's text: `s`, or `s` between quotes when it needs them. -/
def segText (s : String) : String :=
  if needsQuotes s then (s.foldl quoteChar "«").push '»' else s

/-- The text of a name other than the root: its segments, dotted. -/
def segsText : Name → String
  | .base => ""
  | .str .base s => segText s
  | .num .base i => toString i
  | .str n s => s!"{segsText n}.{segText s}"
  | .num n i => s!"{segsText n}.{i}"

/-- A name's text: `_` for the root, `«_»` for the one segment `_`, and its segments, dotted,
otherwise. -/
def text (n : Name) : String :=
  match n with
  | .base => "_"
  | .str .base "_" => "«_»"
  | n => segsText n

/-! ## Reading -/

/-- Where the reader is: outside quotes, after a segment that had quotes or not; inside quotes;
or inside quotes after a `\`. -/
inductive ReadMode where
  | out (quoted : Bool)
  | inQuotes
  | escape

/-- The segment `acc.reverse` after `pre`: a numeric one if it had no quotes and is a nonempty
run of digits, and a string one otherwise. -/
def segOf (pre : Name) (acc : List Char) (quoted : Bool) : Name :=
  if !quoted && !acc.isEmpty && acc.all Char.isDigit then
    .num pre (Nat.ofDigitChars 10 acc.reverse 0)
  else .str pre (String.ofList acc.reverse)

/-- The name that reading the characters `cs` gives, after the segments `pre`, with the current
segment's characters so far in `acc`, reversed, in the given mode. -/
def readChars (pre : Name) (acc : List Char) : ReadMode → List Char → Name
  | .out q, [] => segOf pre acc q
  | .out q, c :: cs =>
    if c == '.' then readChars (segOf pre acc q) [] (.out false) cs
    else if c == '«' then readChars pre acc .inQuotes cs
    else readChars pre (c :: acc) (.out q) cs
  | .inQuotes, [] => segOf pre acc true
  | .inQuotes, c :: cs =>
    if c == '»' then readChars pre acc (.out true) cs
    else if c == '\\' then readChars pre acc .escape cs
    else readChars pre (c :: acc) .inQuotes cs
  | .escape, [] => segOf pre ('\\' :: acc) true
  | .escape, c :: cs => readChars pre ((if c == 'n' then '\n' else c) :: acc) .inQuotes cs

/-- The name that the text `s` spells, as `text` writes it. -/
def ofText (s : String) : Name :=
  if s == "_" then .base else readChars .base [] (.out false) s.toList

/-! ## Operations

The printed form writes the base's control flow without its namespace.  So another operation of
one of these names, of one segment, is written between quotes, and reads back as itself. -/

/-- The base's operations that the printed form writes without `base.`. -/
def shortOps : List String := ["jump", "branch", "unreachable"]

/-- An operation's text: `jump` for the base's `jump`, `«jump»` for the one segment `jump`, and
likewise for the other `shortOps`; any other operation's text is its name's. -/
def opText (n : Name) : String :=
  match n with
  | .str (.str .base "base") s => if shortOps.contains s then s else text n
  | .str .base s => if shortOps.contains s then s!"«{s}»" else text n
  | n => text n

/-- The operation whose text is `s`: the base's `jump` for `jump`, and likewise for the other
`shortOps`; otherwise the name whose text is `s`. -/
def ofOpText (s : String) : Name :=
  if shortOps.contains s then .str (.str .base "base") s else ofText s

end Name

end

end

end Strata.Dyn
