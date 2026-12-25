import Lean

/-!
# What one letter is

On paper, a name is one letter, and `nk` is a product. An index belongs to the letter before it: in `a_nk`, there are `a_n` and `k`. Everything
that has to know this asks here: products, the letters that a set or a sentence introduces, and what is set as a variable on the page.
-/

namespace Distill.Core

private def isIndexed (c : Char) : Bool := c.isDigit || Lean.isSubScriptAlnum c || c == '\''

/-- The letters in a word, each with its index: `a_n` and `k` in `a_nk`, `a_12` and `b'` in `a_12b'`. As in TeX, the index after `_` is
one letter, or a number. Nothing if the word is not made of letters. -/
def lettersOf (word : String) : Option (Array String) := go word.toList #[]
where
  go : List Char → Array String → Option (Array String)
    | [], letters => some letters
    | '_' :: c :: rest, letters => do
      guard (!letters.isEmpty && (c.isAlphanum || Lean.isLetterLike c))
      go rest (letters.modify (letters.size - 1) fun letter => (letter.push '_').push c)
    | c :: rest, letters =>
      if c.isAlpha || Lean.isLetterLike c then go rest (letters.push c.toString)
      else if isIndexed c && !letters.isEmpty then go rest (letters.modify (letters.size - 1) (·.push c))
      else none

/-- Whether this can only be the name of one thing: `x`, `x₁`, `a'` or `a_n`. Everything longer can be a product, or a word. -/
def isOneLetter (word : String) : Bool := (word.length == 1 && !(word.front.isDigit || word.front == '_')) || (lettersOf word).any (·.size == 1)

end Distill.Core
