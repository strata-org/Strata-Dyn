/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.NameText

set_option autoImplicit false

/-!
# A name as text: properties

The key theorems:

* `Name.ofText_text`: reading a name's text gives back the name.
* `Name.text_inj`: two different names have two different texts.
* `Name.newline_not_mem_text`: a name's text holds no line break.
* `Name.ofOpText_opText`, `Name.newline_not_mem_opText`: the same for an operation's text.

The proofs follow the reader over the characters of a text (`segsTextChars`).  A segment that is
written as it is reads back as itself (`readChars_plain`), a quoted body reads back up to its
`»` (`readChars_quoted`), and a segment's text followed by the end or a `.` reads back as that
segment (`readChars_seg`, `readChars_num`).  Induction on the name then gives the whole text
(`readChars_segsChars`).
-/

namespace Strata.Dyn

namespace Name

/-! ## The characters of a text -/

/-- The characters of a quoted body: `cs`, with `\`, `»` and a line break written as `\\`, `\»`
and `\n`. -/
def quoteChars : List Char → List Char
  | [] => []
  | c :: cs =>
    if c == '\\' then '\\' :: '\\' :: quoteChars cs
    else if c == '»' then '\\' :: '»' :: quoteChars cs
    else if c == '\n' then '\\' :: 'n' :: quoteChars cs
    else c :: quoteChars cs

/-- The characters of a string segment's text (`segText`): the segment's own characters, or
its quoted body between `«` and `»`. -/
def segTextChars (s : String) : List Char :=
  if needsQuotes s then '«' :: quoteChars s.toList ++ ['»'] else s.toList

/-- The characters of `segsText n`. -/
def segsTextChars : Name → List Char
  | .base => []
  | .str .base s => segTextChars s
  | .num .base i => Nat.toDigits 10 i
  | .str n s => segsTextChars n ++ '.' :: segTextChars s
  | .num n i => segsTextChars n ++ '.' :: Nat.toDigits 10 i

/-- The characters of an escaped `\`. -/
private theorem toList_backslashes : "\\\\".toList = ['\\', '\\'] := by decide
/-- The characters of an escaped `»`. -/
private theorem toList_escapedClose : "\\»".toList = ['\\', '»'] := by decide
/-- The characters of an escaped line break. -/
private theorem toList_escapedNewline : "\\n".toList = ['\\', 'n'] := by decide
/-- The characters of the separator `.`. -/
private theorem toList_dot : ".".toList = ['.'] := by decide

/-- Folding `quoteChar` over `cs` appends the quoted body of `cs`. -/
private theorem toList_foldl_quoteChar :
    ∀ (cs : List Char) (acc : String),
      (cs.foldl quoteChar acc).toList = acc.toList ++ quoteChars cs
  | [], _ => by simp [quoteChars]
  | c :: cs, acc => by
    rw [List.foldl_cons, toList_foldl_quoteChar cs]
    unfold quoteChar
    by_cases h₁ : c = '\\'
    · subst h₁; simp [quoteChars, String.toList_append, toList_backslashes]
    by_cases h₂ : c = '»'
    · subst h₂; simp [quoteChars, String.toList_append, toList_escapedClose]
    by_cases h₃ : c = '\n'
    · subst h₃; simp [quoteChars, String.toList_append, toList_escapedNewline]
    simp [quoteChars, h₁, h₂, h₃]

/-- The characters of `segText s` are `segTextChars s`. -/
private theorem toList_segText (s : String) : (segText s).toList = segTextChars s := by
  unfold segText segTextChars
  split
  · simp [String.foldl_eq_foldl_toList, toList_foldl_quoteChar]
  · rfl

/-- The characters of `segsText n` are `segsTextChars n`. -/
private theorem toList_segsText : ∀ n, (segsText n).toList = segsTextChars n
  | .base => rfl
  | .str .base s => toList_segText s
  | .num .base i => by simp [segsText, segsTextChars, Nat.toString_eq_repr, Nat.toList_repr]
  | .str (.str n t) s | .str (.num n t) s => by
    simp only [segsText, segsTextChars, toString, String.toList_append, toList_segText,
      toList_segsText, toList_dot, List.append_assoc, List.singleton_append]
  | .num (.str n t) i | .num (.num n t) i => by
    simp only [segsText, segsTextChars, toString, String.toList_append, Nat.toList_repr,
      toList_segsText, toList_dot, List.append_assoc, List.singleton_append]

/-- A segment that needs no quotes holds no `.`, `«` or line break, and is not a nonempty run
of digits. -/
private theorem needsQuotes_eq_false {s : String} (h : needsQuotes s = false) :
    (∀ c ∈ s.toList, c ≠ '.' ∧ c ≠ '«' ∧ c ≠ '\n') ∧
      ¬ (s.toList ≠ [] ∧ ∀ c ∈ s.toList, c.isDigit = true) := by
  simp only [needsQuotes, String.contains_bool_eq, Bool.or_eq_false_iff, List.any_eq_false,
    Bool.and_eq_false_iff, Bool.not_eq_false', String.isEmpty_iff] at h
  obtain ⟨h₁, h₂⟩ := h
  refine ⟨fun c hc => ?_, fun ⟨hne, hd⟩ => ?_⟩
  · have hc' := h₁ c hc
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hc'
    exact ⟨hc'.1.1, hc'.1.2, hc'.2⟩
  · rcases h₂ with h₂ | h₂
    · exact hne (by simp [h₂])
    · simp only [String.all_bool_eq, List.all_eq_false] at h₂
      obtain ⟨c, hc, hc'⟩ := h₂
      exact absurd (hd c hc) (by simpa using hc')

/-! ## Reading the characters back -/

/-- What the reader gives after a segment `n`: `n` at the end of the text, or the rest read on
from `n` after a `.`. -/
private def readAfter (n : Name) : List Char → Name
  | [] => n
  | _ :: r => readChars n [] (.out false) r

/-- The text that may follow a segment: the end, or a `.` and more. -/
private def SegEnd : List Char → Prop
  | [] => True
  | c :: _ => c = '.'

/-- Outside quotes, the reader adds each character other than `.` and `«` to the segment. -/
private theorem readChars_plain (pre : Name) (q : Bool) :
    ∀ (cs acc r : List Char), (∀ c ∈ cs, c ≠ '.' ∧ c ≠ '«') →
      readChars pre acc (.out q) (cs ++ r) = readChars pre (cs.reverse ++ acc) (.out q) r
  | [], _, _, _ => rfl
  | c :: cs, acc, r, h => by
    obtain ⟨⟨h₁, h₂⟩, h⟩ := List.forall_mem_cons.mp h
    simp only [List.cons_append, readChars, beq_iff_eq, h₁, h₂, ↓reduceIte, List.reverse_cons,
      List.append_assoc]
    exact readChars_plain pre q cs (c :: acc) r h

/-- Inside quotes, the reader reads the quoted body of `cs` back as `cs`, up to the closing
`»`. -/
private theorem readChars_quoted (pre : Name) :
    ∀ (cs acc r : List Char),
      readChars pre acc .inQuotes (quoteChars cs ++ '»' :: r) =
        readChars pre (cs.reverse ++ acc) (.out true) r
  | [], _, _ => by simp [quoteChars, readChars]
  | c :: cs, acc, r => by
    simp only [quoteChars]
    by_cases h₁ : c = '\\'
    · subst h₁; simp [readChars, readChars_quoted pre cs]
    by_cases h₂ : c = '»'
    · subst h₂; simp [readChars, readChars_quoted pre cs]
    by_cases h₃ : c = '\n'
    · subst h₃; simp [readChars, readChars_quoted pre cs]
    simp [readChars, h₁, h₂, h₃, readChars_quoted pre cs]

/-- At the end of the text or at a `.`, outside quotes, the reader ends the segment. -/
private theorem readChars_end (pre : Name) (acc : List Char) (q : Bool) :
    ∀ r, SegEnd r → readChars pre acc (.out q) r = readAfter (segOf pre acc q) r
  | [], _ => rfl
  | c :: r, (h : c = '.') => by subst h; simp [readChars, readAfter]

/-- A segment read inside quotes is the string segment of its characters. -/
private theorem segOf_quoted (pre : Name) (cs : List Char) :
    segOf pre cs.reverse true = .str pre (String.ofList cs) := by
  simp [segOf]

/-- A number's decimal digits, read without quotes, are its numeric segment. -/
private theorem segOf_toDigits (pre : Name) (i : Nat) :
    segOf pre (Nat.toDigits 10 i).reverse false = .num pre i := by
  have hd : ∀ c ∈ Nat.toDigits 10 i, c.isDigit = true :=
    fun _ h => Nat.isDigit_of_mem_toDigits (by decide) (by decide) h
  have hne : (Nat.toDigits 10 i).isEmpty = false :=
    List.isEmpty_eq_false_iff.mpr Nat.toDigits_ne_nil
  simp only [segOf, Bool.not_false, List.isEmpty_reverse, List.all_reverse, hne,
    List.all_eq_true.mpr hd, Bool.and_self, ↓reduceIte, List.reverse_reverse,
    Nat.ofDigitChars_ten_toDigits]

/-- A segment that needs no quotes, read without them, is its own string segment. -/
private theorem segOf_plain (pre : Name) {s : String} (h : needsQuotes s = false) :
    segOf pre s.toList.reverse false = .str pre s := by
  have h₂ := (needsQuotes_eq_false h).2
  have hnum : (!s.toList.reverse.isEmpty && s.toList.reverse.all Char.isDigit) = false := by
    simp only [List.isEmpty_reverse, List.all_reverse, Bool.and_eq_false_iff, Bool.not_eq_false',
      List.isEmpty_iff, List.all_eq_false]
    by_cases hne : s.toList = []
    · exact .inl hne
    · right
      obtain ⟨c, hc⟩ := Classical.not_forall.mp fun hd => h₂ ⟨hne, hd⟩
      obtain ⟨hc, hc'⟩ := Classical.not_imp.mp hc
      exact ⟨c, hc, by simpa using hc'⟩
  simp only [segOf, Bool.not_false, Bool.true_and, hnum, Bool.false_eq_true, ↓reduceIte,
    List.reverse_reverse, String.ofList_toList]

/-- A string segment's text, followed by the end or a `.`, reads back as that segment. -/
private theorem readChars_seg (pre : Name) (s : String) (r : List Char) (hr : SegEnd r) :
    readChars pre [] (.out false) (segTextChars s ++ r) = readAfter (.str pre s) r := by
  unfold segTextChars
  split
  · simp only [List.cons_append, List.append_assoc, readChars]
    simp [readChars_quoted, readChars_end _ _ _ r hr, segOf_quoted]
  · rename_i h
    have h' : needsQuotes s = false := by simpa using h
    have hplain : ∀ c ∈ s.toList, c ≠ '.' ∧ c ≠ '«' :=
      fun c hc => ⟨((needsQuotes_eq_false h').1 c hc).1, ((needsQuotes_eq_false h').1 c hc).2.1⟩
    rw [readChars_plain pre false _ [] r hplain, List.append_nil, readChars_end _ _ _ r hr,
      segOf_plain pre h']

/-- A numeric segment's digits, followed by the end or a `.`, read back as that segment. -/
private theorem readChars_num (pre : Name) (i : Nat) (r : List Char) (hr : SegEnd r) :
    readChars pre [] (.out false) (Nat.toDigits 10 i ++ r) = readAfter (.num pre i) r := by
  have h : ∀ c ∈ Nat.toDigits 10 i, c ≠ '.' ∧ c ≠ '«' := fun c hc => by
    have hd := Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
    constructor <;> rintro rfl <;> exact absurd hd (by decide)
  rw [readChars_plain pre false _ [] r h, List.append_nil, readChars_end _ _ _ r hr,
    segOf_toDigits]

/-- The characters of a name other than the root, followed by the end or a `.`, read back as
that name. -/
private theorem readChars_segsChars : ∀ n : Name, n ≠ .base → ∀ r, SegEnd r →
    readChars .base [] (.out false) (segsTextChars n ++ r) = readAfter n r
  | .base, h, _, _ => absurd rfl h
  | .str .base s, _, r, hr => readChars_seg .base s r hr
  | .num .base i, _, r, hr => readChars_num .base i r hr
  | .str (.str n t) s, _, r, hr | .str (.num n t) s, _, r, hr => by
    simp only [segsTextChars, List.append_assoc, List.cons_append]
    rw [readChars_segsChars _ (by simp) ('.' :: (segTextChars s ++ r)) rfl]
    exact readChars_seg _ s r hr
  | .num (.str n t) i, _, r, hr | .num (.num n t) i, _, r, hr => by
    simp only [segsTextChars, List.append_assoc, List.cons_append]
    rw [readChars_segsChars _ (by simp) ('.' :: (Nat.toDigits 10 i ++ r)) rfl]
    exact readChars_num _ i r hr

/-- The text of a name other than the root and the one segment `_` is its segments' text. -/
private theorem text_eq_segsText {n : Name} (h₁ : n ≠ .base) (h₂ : n ≠ .str .base "_") :
    text n = segsText n := by
  unfold text
  split <;> simp_all

/-! ## The round trip -/

/-- Reading a name's text gives back the name. -/
public theorem ofText_text (n : Name) : ofText (text n) = n := by
  by_cases h₁ : n = .base
  · subst h₁; rfl
  by_cases h₂ : n = .str .base "_"
  · subst h₂; decide
  have key := readChars_segsChars n h₁ [] trivial
  rw [List.append_nil] at key
  rw [text_eq_segsText h₁ h₂]
  unfold ofText
  split
  · rename_i h
    have h_ : segsTextChars n = ['_'] := by rw [← toList_segsText, beq_iff_eq.mp h]; rfl
    rw [h_] at key
    exact absurd key.symm (by simpa [readChars, segOf, readAfter] using h₂)
  · rw [toList_segsText, key]; rfl

/-- Two names with the same text are the same name. -/
public theorem text_inj {a b : Name} (h : text a = text b) : a = b := by
  rw [← ofText_text a, h, ofText_text]

/-! ## No line breaks -/

/-- A quoted body holds no line break. -/
private theorem newline_not_mem_quoteChars : ∀ cs, '\n' ∉ quoteChars cs
  | [] => by simp [quoteChars]
  | c :: cs => by
    have ih := newline_not_mem_quoteChars cs
    simp only [quoteChars]
    by_cases h₁ : c = '\\'
    · subst h₁; simp [ih]
    by_cases h₂ : c = '»'
    · subst h₂; simp [ih]
    by_cases h₃ : c = '\n'
    · subst h₃; simp [ih]
    simp [h₁, h₂, h₃, ih, Ne.symm h₃]

/-- A segment's text holds no line break. -/
private theorem newline_not_mem_segChars (s : String) : '\n' ∉ segTextChars s := by
  unfold segTextChars
  split
  · simp [newline_not_mem_quoteChars]
  · rename_i h
    exact fun hm => ((needsQuotes_eq_false (by simpa using h)).1 '\n' hm).2.2 rfl

/-- A number's decimal digits hold no line break. -/
private theorem newline_not_mem_toDigits (i : Nat) : '\n' ∉ Nat.toDigits 10 i :=
  fun hm => absurd (Nat.isDigit_of_mem_toDigits (by decide) (by decide) hm) (by decide)

/-- The characters of a name's segments hold no line break. -/
private theorem newline_not_mem_segsChars : ∀ n, '\n' ∉ segsTextChars n
  | .base => by simp [segsTextChars]
  | .str .base s => newline_not_mem_segChars s
  | .num .base i => newline_not_mem_toDigits i
  | .str (.str n t) s | .str (.num n t) s => by
    simp only [segsTextChars, List.mem_append, List.mem_cons, not_or]
    exact ⟨newline_not_mem_segsChars _, by decide, newline_not_mem_segChars s⟩
  | .num (.str n t) i | .num (.num n t) i => by
    simp only [segsTextChars, List.mem_append, List.mem_cons, not_or]
    exact ⟨newline_not_mem_segsChars _, by decide, newline_not_mem_toDigits i⟩

/-- A name's text holds no line break, so a printer that indents after each line break never
changes it. -/
public theorem newline_not_mem_text (n : Name) : '\n' ∉ (text n).toList := by
  by_cases h₁ : n = .base
  · subst h₁; decide
  by_cases h₂ : n = .str .base "_"
  · subst h₂; decide
  rw [text_eq_segsText h₁ h₂, toList_segsText]
  exact newline_not_mem_segsChars n

/-! ## Operations -/

/-- A string in `shortOps` is `jump`, `branch` or `unreachable`. -/
private theorem shortOps_cases {s : String} (h : shortOps.contains s = true) :
    s = "jump" ∨ s = "branch" ∨ s = "unreachable" := by
  simp only [shortOps, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
    beq_iff_eq] at h
  exact h

/-- Each of `shortOps` is the text of its one-segment name. -/
private theorem ofText_shortOp {s : String} (h : shortOps.contains s = true) :
    ofText s = .str .base s := by
  rcases shortOps_cases h with rfl | rfl | rfl <;> decide

/-- A name that is not one segment of `shortOps` reads back from its text as an operation. -/
private theorem ofOpText_text {n : Name}
    (h : ∀ s, shortOps.contains s = true → n ≠ .str .base s) : ofOpText (text n) = n := by
  unfold ofOpText
  split
  · rename_i hs
    exact absurd ((ofText_text n).symm.trans (ofText_shortOp hs)) (h _ hs)
  · exact ofText_text n

/-- Reading an operation's text gives back the operation: the base's control flow, written
without its namespace, and every other operation, of the same names or not. -/
public theorem ofOpText_opText (n : Name) : ofOpText (opText n) = n := by
  unfold opText
  split
  · rename_i s
    split
    · rename_i hs
      unfold ofOpText
      simp only [hs, ↓reduceIte]
    · exact ofOpText_text fun _ _ h => by cases h
  · rename_i s
    split
    · rename_i hs
      rcases shortOps_cases hs with rfl | rfl | rfl <;> decide
    · rename_i hs
      exact ofOpText_text fun s' hs' h => by cases h; exact hs hs'
  · rename_i _ hne
    exact ofOpText_text fun s _ h => hne s h

/-- An operation's text holds no line break. -/
public theorem newline_not_mem_opText (n : Name) : '\n' ∉ (opText n).toList := by
  unfold opText
  split
  · rename_i s
    split
    · rename_i hs
      rcases shortOps_cases hs with rfl | rfl | rfl <;> decide
    · exact newline_not_mem_text _
  · rename_i s
    split
    · rename_i hs
      rcases shortOps_cases hs with rfl | rfl | rfl <;> decide
    · exact newline_not_mem_text _
  · exact newline_not_mem_text _

end Name

end Strata.Dyn
