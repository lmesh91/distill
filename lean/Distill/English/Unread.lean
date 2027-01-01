import Lean

/-!
# What is said about a sentence that cannot be read

Distill reads a controlled English: many ways to say something, but not all. So what it says about a sentence that it does
not read is as much a part of the language as the ones that it reads. It says how far the sentence was read, and how it can
be said instead. The words of Lean's parser, such as "unexpected identifier; expected distill_var_list", are for nobody who
writes a proof.

Every such message is made here, by `explainUnread`: for a sentence in a proof, where the ones after it are still read, and
with `explained` for the sentences of a statement or a definition.

A way of writing that Distill leaves out on purpose has a line in `advice`, with what to write instead.
-/

namespace Distill.English

open Lean Parser

/-- Find the byte position of the first sentence-ending `.` (followed by whitespace or EOF)
at bracket-depth 0 inside `[startPos, endPos)`, ignoring field projections like `h.1`. -/
partial def findSentenceDotPos (input : String) (startPos endPos : String.Pos.Raw) : String.Pos.Raw :=
  let rec go (pos : String.Pos.Raw) (depth : Nat) (inStr esc : Bool) : String.Pos.Raw :=
    if pos < endPos then
      let ch := String.Pos.Raw.get input pos
      let nextPos := String.Pos.Raw.next input pos
      if inStr then
        if esc then go nextPos depth true false
        else if ch == '\\' then go nextPos depth true true
        else if ch == '"' then go nextPos depth false false
        else go nextPos depth true false
      else if ch == '"' then go nextPos depth true false
      else if ch == '(' || ch == '{' || ch == '[' || ch == '⟨' then
        go nextPos (depth + 1) false false
      else if ch == ')' || ch == '}' || ch == ']' || ch == '⟩' then
        go nextPos (depth - 1) false false
      else if depth == 0 && ch == '.' then
        let nextIsWs := nextPos ≥ endPos ||
          let nc := String.Pos.Raw.get input nextPos
          nc == ' ' || nc == '\n' || nc == '\r' || nc == '\t'
        if nextIsWs then pos else go nextPos depth false false
      else go nextPos depth false false
    else endPos
  go startPos 0 false false

/-- A sentence that cannot be read -/
structure Unread where
  /-- Its words. The first `read.length` of them were read. -/
  read : List String
  rest : List String
  /-- What could have come next, as the parser calls it -/
  expected : List String := []
  /-- The sentence has no full stop: a line such as `proof` comes after it, or nothing. -/
  isOpen : Bool := false
  /-- What can be written here, if it is no sentence of a proof -/
  examples : List String := []

namespace Unread

def words (u : Unread) : List String := u.read ++ u.rest

private def lowered (words : List String) : List String := words.map fun w => (w.takeWhile (!",:.;?".toList.contains ·)).toString.toLower

private def startsWith (u : Unread) (phrase : String) : Bool := (phrase.splitOn " ").isPrefixOf (lowered u.words)

private def restStartsWith (u : Unread) (phrase : String) : Bool := (phrase.splitOn " ").isPrefixOf (lowered u.rest)

private def isQuestion (u : Unread) : Bool :=
  ["prove or disprove", "true or false", "is it true", "determine whether", "decide whether"].any u.startsWith ||
    u.words.getLast?.any (·.endsWith "?")

/-- `\subseteq`, `$x$`. `A \ B` is a difference. -/
private def isLatex (u : Unread) : Bool :=
  u.rest.head?.any fun w => w.contains '$' || (w.splitOn "\\").tail.any (·.front.isAlpha)

private def beingAdvice : String := "Say that something is so: \"This contradicts that n is even\", and not \"n being even\""

/-- What Distill leaves out on purpose, and what to write instead. The first line that fits is said. -/
private def advice : List ((Unread → Bool) × String) := [
  (isQuestion, "A theorem says something that is true, and does not ask. Write what you prove, such as \"Then n is even.\""),
  (isLatex, "Write the sign and not its LaTeX command: ⊆ and not \\subseteq, x and not $x$. In the editor, \\subseteq and a space gives ⊆"),
  (fun u => u.words.contains "being", beingAdvice),
  (fun u => u.words.any fun w => ["...", "…", "⋯", "..", "\\cdots", "\\ldots", "\\dots"].contains w, "Distill does not read sums and lists with dots yet"),
  (fun u => ["This is", "It is"].contains (" ".intercalate u.read), "Say what is meant: \"n^2 is odd\", and not \"This is odd\""),
  (fun u => u.isOpen && u.rest.isEmpty, "A sentence ends with a full stop"),
  (fun u => ["where", "with", "such that", "so that"].any u.restStartsWith, "Say it in a sentence of its own, such as \"Suppose that a < b.\""),
  (fun u => ["for all", "for every", "for each", "for any", "whenever", "if"].any u.restStartsWith,
    "Say this first, such as \"For every n ∈ ℕ, n ≥ 0.\" or \"If n > 0, then n ≠ 0.\""),
  (fun u => ["which", "who", "whose", "that"].any u.restStartsWith, "Say it in a sentence of its own"),
  (fun u => u.expected.contains "a proposition", "Something that is true or false has to be here, such as \"x ∈ A\" or \"n is even\"")
]

end Unread

/-- Sentences that can be written, by how they begin -/
private def examplesOfSentences : List String := [
  "Let x ∈ A.", "Suppose that P.", "Assume that P.", "Since P, Q.", "Because P, Q.", "Therefore, P.", "Thus, P.", "Hence, P.",
  "Then P.", "We show that P.", "We have that P by the definition of subset.", "By extensionality, A = B.", "By the definition of subset, P.",
  "It suffices to show that P.", "Suppose, for contradiction, that P.", "This is a contradiction.", "Choose x such that P.", "Take x = a.",
  "Observe that P.", "Applying the theorem gives P.", "If P, then Q.", "For every x ∈ A, P.", "There exists x ∈ A such that P."]

/-- Sentences that begin as this one does, perhaps with a letter wrong, or else the most common ones -/
private def similarSentences (first : String) : List String :=
  let wordOf (s : String) : String := (s.takeWhile (·.isAlpha)).toString.toLower
  let first := wordOf first
  let close := examplesOfSentences.filter fun e =>
    let w := wordOf e
    !first.isEmpty && (w == first || (first.length > 3 && (EditDistance.levenshtein w first 1).isSome))
  if close.isEmpty then ["Since P, Q.", "Therefore, P.", "We show that P."] else close.take 3

/-- Up to `n` words of a sentence, as they are written -/
private def firstOf (n : Nat) (words : List String) : String :=
  " ".intercalate (words.take n) ++ if words.length > n then " …" else ""

private def lastOf (n : Nat) (words : List String) : String :=
  (if words.length > n then "… " else "") ++ " ".intercalate (words.drop (words.length - n))

/-- What to say about a sentence that cannot be read -/
def Unread.explain (u : Unread) : String := Id.run do
  let place := match u.read, u.rest with
    | read, [] => s!"something is missing after '{lastOf 4 read}'"
    | [], rest => s!"'{firstOf 5 rest}' cannot be read here"
    | read, rest => s!"'{firstOf 5 rest}' cannot be read here, after '{lastOf 4 read}'"
  let rule? := advice.find? (·.1 u)
  let examples := s!"Sentences that can be read: {" | ".intercalate ((if u.examples.isEmpty then similarSentences (u.words.headD "") else u.examples).map fun s => s!"`{s}`")}"
  return s!"{place}. {match rule? with | some (_, say) => if [".", ".\""].any (fun e => say.endsWith e) then s!"{say} " else s!"{say}. " | none => ""}{examples}"

/-- Words that `import Distill.Course` brings. `Tests/Course.lean` compares them with what is there. -/
def courseWords : List String := ["perfect", "square", "Cartesian", "antisymmetric", "bijection", "bijective", "complement", "congruent", "disjoint", "empty", "even", "image", "injection", "nonempty", "parity",
  "odd", "power", "preimage", "prime", "product", "range", "reflexive", "surjection", "symmetric", "transitive"]

/-- Whether the name at `p` is that of a LaTeX command, as in `A \subseteq B`. What is after the sign of a difference is a letter. -/
def isLatexCommand (p : String.Pos.Raw) (input : String) : Bool :=
  p.byteIdx > 0 && (p.prev input).get input == '\\' && ((p.next input).get input).isAlpha

/-- What is said about a name that stands for nothing, wherever that is found out. `place` is where it is written. -/
def saysNothingOf [Monad m] [MonadFileMap m] (name : Name) (place : Syntax) (canBeWord : Bool := false) : m String := do
  if isLatexCommand (place.getPos?.getD 0) (← getFileMap).source then return s!"Write the sign that \\{name} stands for. In the editor, \\{name} and a space gives it"
  if ["the", "of", "an", "this", "that", "it", "both", "each", "same", "other"].contains name.toString then
    return s!"'{name}' is a word here, and no object. Say what is meant with its name, such as \"x ∈ A ∪ B\" and not \"x is in the union\""
  return s!"nothing above says what '{name}' is" ++ if canBeWord then ". If it is a word, this sentence cannot be read" else ""

/-- What Lean says when it does not know what kind of object something is. An author knows none of these words. -/
def isAboutUnknownKind (message : String) : Bool :=
  ["?m", "metavariable", "autoImplicit", "don't know how to synthesize", "AppBuilder", "Function expected at", "type expected, got", "free variable", "typeclass", "internal exception"].any
    fun s => (message.splitOn s).length > 1

private def saidToAuthor [Monad m] [MonadFileMap m] [MonadLiftT BaseIO m] (message : MessageData) (place : Syntax) : m MessageData := do
  let text ← (message.toString : BaseIO String)
  let source := (← getFileMap).source
  let written := place.getRange?.elim "" fun r => String.Pos.Raw.extract source r.start r.stop
  if (written.splitOn " being ").length > 1 then return m!"{Unread.beingAdvice}"
  if let some x := (text.dropPrefix? "Unknown identifier `").bind (·.dropSuffix? "`") then return ← saysNothingOf x.toName place
  if isAboutUnknownKind text then
    return "this does not fit together, or it is not clear what kind of objects it is about. Introduce them in a sentence before, such as \"Let n be an integer.\" or \"Let X be a set.\""
  if ["failed to synthesize", "ype mismatch"].any fun s => (text.splitOn s).length > 1 then
    return "this cannot be said about these objects, or nothing above says what kind of objects they are"
  return message

/-- What Lean has said about a sentence, for its author. All that is said about a statement or a step in English goes through here. -/
def messagesForAuthor [Monad m] [MonadFileMap m] [MonadLiftT BaseIO m] (log : MessageLog) : m MessageLog := do
  let map ← getFileMap
  let mut said := {}
  let isVague (m : Message) : BaseIO Bool := return m.severity == .error && isAboutUnknownKind (← m.data.toString)
  -- If nobody knows what a "field" is, then Lean does not know what its elements are, either. That is said once.
  let hasReason ← log.toList.anyM fun m => return m.severity == .error && !(← (isVague m : BaseIO Bool))
  for m in log.toList do
    if hasReason then if ← (isVague m : BaseIO Bool) then continue
    let place := Syntax.atom (.synthetic (map.ofPosition m.pos) (map.ofPosition (m.endPos.getD m.pos))) ""
    said := said.add <| ← if m.severity == .error then do pure { m with data := ← saidToAuthor m.data place } else pure m
  return said

private def isSpace (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r'

/-- What to say about the sentence `[start, stop)`, which was read up to `failed`. `stop` is its full stop, if it has one. -/
def explainUnread (input : String) (start failed stop : String.Pos.Raw) (expected : List String := []) (isOpen : Bool := false)
    (examples : List String := []) : String :=
  let wordsIn (p q : String.Pos.Raw) := ((String.Pos.Raw.extract input p q).split isSpace).toStringList.filter (!·.isEmpty)
  let failed := if failed > stop then stop else if failed < start then start else failed
  { read := wordsIn start failed, rest := wordsIn failed stop, expected, isOpen, examples : Unread }.explain

/-- Whether the word `proof` is at `p` -/
private def beginsWithProof (input : String) (p limit : String.Pos.Raw) : Bool :=
  let next := (String.Pos.Raw.extract input p limit).take 6 |>.toString
  next.startsWith "proof" && !(next.toList.getD 5 ' ').isAlphanum

/-- Where the statement ends that `start` is in: at a line that begins without indentation, or with `proof`, or at an empty line -/
private partial def endOfText (input : String) (start limit : String.Pos.Raw) : String.Pos.Raw := Id.run do
  let mut p := start
  while p < limit do
    if p.get input == '\n' then
      let mut q := p.next input
      while q < limit && (q.get input == ' ' || q.get input == '\t') do q := q.next input
      let hasNoIndent := q == p.next input
      if q ≥ limit || hasNoIndent || q.get input == '\n' || beginsWithProof input q limit then return p
      p := q
    else p := p.next input
  return limit

/-- Whether this is what Lean's parser says by itself. What Distill says about a sentence stays. -/
private def isOfLean (e : Parser.Error) : Bool :=
  !e.unexpectedTk.isMissing || e.unexpected.isEmpty || e.unexpected.startsWith "unexpected "

/-- `p` reads sentences. If it cannot, the message is `explainUnread`, whatever Lean's parser would say. -/
def explained (p : Parser) (examples : List String := []) : Parser := { p with
  fn := fun c s =>
    let start := s.pos
    let s := p.fn c s
    match s.errorMsg with
    | none => s
    | some e =>
      if !isOfLean e then { s with errorMsg := some { e with expected := [] } } else Id.run do
        let input := c.inputString
        let failed := s.pos
        -- The sentence with the mistake
        let mut from' := start
        let mut dot := findSentenceDotPos input from' c.endPos
        while dot < failed do
          from' := dot.next input
          while from' < failed && isSpace (from'.get input) do from' := from'.next input
          if from' ≥ failed then break
          dot := findSentenceDotPos input from' c.endPos
        let stop := endOfText input from' c.endPos
        let isOpen := dot ≥ stop
        let stop := if isOpen then stop else dot
        if from' ≥ stop || beginsWithProof input from' c.endPos then
          let message := "a sentence is missing here: what is said to be true, such as \"Then n is even.\", and `proof` after it"
          return { s with errorMsg := some { unexpected := message } }
        let message := explainUnread input from' failed stop e.expected isOpen examples
        -- What is missing is missing at the end of the line, and not where the next one begins.
        return { s with pos := if isOpen && failed ≥ stop then stop else failed, errorMsg := some { unexpected := message } } }

open PrettyPrinter in
@[combinator_formatter explained] def explained.formatter (p : Formatter) (_ : List String) : Formatter := p
open PrettyPrinter in
@[combinator_parenthesizer explained] def explained.parenthesizer (p : Parenthesizer) (_ : List String) : Parenthesizer := p

end Distill.English
