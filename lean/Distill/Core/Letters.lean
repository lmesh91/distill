import Lean

/-!
# What one letter is

On paper, a name is one letter, and `nk` is a product. An index belongs to the letter before it: in `a_nk`, there are `a_n` and `k`. Everything
that has to know this asks here: products, the letters that a set or a sentence introduces, and what is set as a variable on the page.
-/

namespace Distill.Core

register_option distill.given : String := { defValue := "", descr := "(internal) the names of the objects that this statement is about: 'Let n ∈ ℕ'" }
register_option distill.knownBefore : Nat := { defValue := 0, descr := "(internal) one more than the number of things that are known where this formula is read" }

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

/-- The letter before the index and the index, as it is written, in what can only be the name of one thing: `a` and `n` for `a_n` and `aₙ`,
`a` and `12` for `a₁₂`, `a` and `n_k` for `a_n_k`. -/
def indexOf? (letter : String) : Option (String × String) := do
  guard ((lettersOf letter).any (·.size == 1))
  splitIndex? letter
where
  /-- The same for any name that starts with one letter: in `a_ij`, the index is `ij`. `my_box` is a word. -/
  splitIndex? (name : String) : Option (String × String) := do
    let chars := name.toList
    let base := chars.takeWhile fun c => c != '_' && !Lean.isSubScriptAlnum c
    let index := (chars.drop base.length).dropWhile (· == '_') |>.map fun c =>
      (("₀₁₂₃₄₅₆₇₈₉ₐₑₕᵢⱼₖₗₘₙₒₚᵣₛₜᵤᵥₓ".toList.zip "0123456789aehijklmnoprstuvx".toList).lookup c).getD c
    guard ((base.filter (· != '\'')).length == 1 && !index.isEmpty)
    return (String.ofList base, String.ofList index)

/-- What everybody reads as one word, and never as a product of letters. -/
def wordsOfMathematics : List String := ["sin", "cos", "tan", "cot", "sec", "csc", "exp", "log", "det", "dim", "ker", "gcd", "lcm", "max", "min", "sup", "inf",
  "lim", "mod", "deg", "rank", "arg", "floor", "ceil", "sign", "erf", "ord", "vol", "proj", "diam", "dist", "grad", "curl", "coth", "arcsin", "arccos", "arctan", "conv", "abs", "sgn", "sqrt", "sinh", "cosh", "tanh", "card", "span", "sum", "prod", "div", "even", "odd"]

/-- The letters in the index of a name: `i` and `j` for `a_ij`, `n` and `k` for `a_n_k`. If one of them runs through some numbers and the name stays the
same, it does not say what it says on paper. `x_max` has no such letter. -/
def lettersInIndex (name : String) : List String :=
  match indexOf?.splitIndex? name with
  | some (_, index) => if wordsOfMathematics.contains index then [] else (index.toList.filter fun c => c.isAlpha || Lean.isLetterLike c).map (·.toString)
  | none => []

/-- Two letters that are a product, as in "Then ln = 6", unless they stand before what they are applied to: `ln(x)`. -/
def functionsOfTwoLetters : List String := ["ln", "lg", "lb", "tr", "im", "Im", "re", "Re", "id", "pr", "cl", "Fr", "sh", "ch", "th", "tg"]

/-- Whether this can only be the name of one thing: `x`, `x₁`, `a'` or `a_n`. Everything longer can be a product, or a word. -/
def isOneLetter (word : String) : Bool := (word.length == 1 && !(word.front.isDigit || word.front == '_')) || (lettersOf word).any (·.size == 1)

end Distill.Core
