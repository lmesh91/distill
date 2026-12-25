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

/-- The letter before the index and the index, in what can only be the name of one thing: `a` and `n` for `a_n` and `aₙ`, `a` and `12` for `a₁₂`. -/
def indexOf? (letter : String) : Option (String × String) := do
  guard ((lettersOf letter).any (·.size == 1))
  let chars := letter.toList
  let base := chars.takeWhile fun c => c != '_' && !Lean.isSubScriptAlnum c
  let index := (chars.drop base.length).filter (· != '_') |>.map fun c =>
    (("₀₁₂₃₄₅₆₇₈₉ₐₑₕᵢⱼₖₗₘₙₒₚᵣₛₜᵤᵥₓ".toList.zip "0123456789aehijklmnoprstuvx".toList).lookup c).getD c
  guard (!index.isEmpty)
  return (String.ofList base, String.ofList index)

/-- What everybody reads as one word, and never as a product of letters. -/
def wordsOfMathematics : List String := ["sin", "cos", "tan", "cot", "sec", "csc", "exp", "log", "det", "dim", "ker", "gcd", "lcm", "max", "min", "sup", "inf",
  "lim", "mod", "deg", "rank", "arg", "abs", "sgn", "sqrt", "sinh", "cosh", "tanh", "card", "span", "sum", "prod", "div", "even", "odd"]

/-- Whether this can only be the name of one thing: `x`, `x₁`, `a'` or `a_n`. Everything longer can be a product, or a word. -/
def isOneLetter (word : String) : Bool := (word.length == 1 && !(word.front.isDigit || word.front == '_')) || (lettersOf word).any (·.size == 1)

end Distill.Core
