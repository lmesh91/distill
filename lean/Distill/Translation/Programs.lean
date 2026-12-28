import Lean.Data.Json

/-!
# Whether a text has programs

Lean runs code of a file while it checks it, through a few words such as `#eval` and `run_cmd`, and through some attributes. A program can do whatever the
person can do who checks the file, and it can print or change every answer. So `distill verify` does not run a file that has one, unless it is told to.

The app asks the same of what is pasted (`desktop/shell/programs.ts`), with the same words, which are in `programs.json`. This does not read the text as Lean
does: a word in a comment counts, too, and what is written in an unusual way. A mistake in that direction costs a question.
The app also asks about new words, as in `distill adjective Even "even"`. Homework has these, and they do what the attributes `distill_adjective` and so on do.
-/

namespace Distill

open Lean

private structure ProgramWords where
  showing : Array String
  describing : Array String
  describingOptions : Array String
  describingOptionPrefixes : Array String
  running : Array String
  runningPrefixes : Array String
  deriving FromJson, Inhabited

private def programWords : ProgramWords :=
  match Json.parse (include_str "../../programs.json") >>= fromJson? with
  | .ok words => words
  -- Then every word counts.
  | .error _ => { (default : ProgramWords) with runningPrefixes := #[""] }

private def isWordStart (c : Char) : Bool := c.isAlpha || c == '_' || isLetterLike c
private def isWordPart (c : Char) : Bool := isWordStart c || c.isDigit || c == '!' || c == '?' || c == '\'' || ('₀' ≤ c && c ≤ '₉')

/-- What comes after space. -/
private partial def skipSpace : List Char → List Char
  | c :: rest => if c.isWhitespace then skipSpace rest else c :: rest
  | [] => []

private def wordAt (text : List Char) : String × List Char :=
  let word := text.takeWhile isWordPart
  (String.ofList word, text.drop word.length)

/-- Whether the list of attributes that `text` begins with is a plain one, with nothing in it but attributes that describe. What they are given can be words,
numbers, arrows, texts without a backslash, and these in brackets. Nothing else is here, since Lean has many ways to write where something ends, and libraries
add more: `'"'`, `r"\"`, `s! "{"]"}"`. -/
private def onlyDescribes (text : List Char) : Bool := Id.run do
  let mut open' : List Char := []
  let mut isStart := true
  let mut left := text
  /- Whether a text can come next, and whether it can in this attribute -/
  let mut isApart := false
  let mut canHaveText := true
  for _ in text do
    let c :: rest := left | return false
    if isStart && !c.isWhitespace && !"←-".contains c then
      let (word, after) := wordAt left
      left := after
      if word == "local" || word == "scoped" then continue
      canHaveText := !word.endsWith "!"
      let name := if canHaveText then word else (word.dropEnd 1).toString
      unless programWords.describing.contains name do return false
      isStart := false
      isApart := false
      continue
    left := rest
    if c.isWhitespace then isApart := true
    else if c == '"' then
      let inside := rest.takeWhile (· != '"')
      if !isApart || !canHaveText || inside.contains '\\' || inside.length == rest.length then return false
      left := rest.drop (inside.length + 1)
      isApart := false
    else if isWordStart c then
      let (word, after) := wordAt (c :: rest)
      if word.contains '!' || word.contains '?' then return false
      left := after
      isApart := false
    else if c.isDigit then
      left := rest.dropWhile (·.isDigit)
      isApart := false
    else if c == '[' || c == '(' then
      if c == '(' && (wordAt (skipSpace rest)).1 == "attr" then return false
      open' := c :: open'
      isApart := c == '('
    else if c == ']' || c == ')' then
      if open'.isEmpty then return c == ']'
      unless open'.head? == some (if c == ']' then '[' else '(') do return false
      open' := open'.tail
      isApart := false
    else if c == ',' && open'.isEmpty then isStart := true
    else if ".:=←→↓↑↔".contains c || (c == '-' && rest.head? != some '-') then isApart := false
    else return false
  return false

/-- The first word in `text` that could run a program, with its line -/
def programIn? (text : String) : Option (Nat × String) := Id.run do
  let words := programWords
  let mut line := 1
  let mut left := text.toList
  for _ in text.toList do
    let c :: rest := left | return none
    let found (what : String) := some (line, what)
    left := rest
    if c == '\n' then line := line + 1
    else if c == '\\' then
      -- A string can hide what is in it.
      let isHex (n : Nat) (cs : List Char) := cs.length ≥ n && (cs.take n).all fun c => c.isDigit || "abcdefABCDEF".contains c
      let hides := match rest with
        | 'x' :: more => isHex 2 more
        | 'u' :: more => isHex 4 more
        | c :: _ => c == '\n' || c == '\r'
        | [] => false
      if hides then return found "\\"
    else if c == '#' then
      let (word, _) := wordAt (skipSpace rest)
      if word.front?.any (·.isLower) && !words.showing.contains word then return found s!"#{word}"
    else if c == '@' && (skipSpace rest).head? == some '[' then
      unless onlyDescribes ((skipSpace rest).drop 1) do return found "@[…]"
    else if isWordStart c then
      let (word, after) := wordAt (c :: rest)
      left := after
      let next := skipSpace after
      let isComment := match next with | '/' :: '-' :: _ | '-' :: '-' :: _ => true | _ => false
      if words.running.contains word || words.runningPrefixes.any (word.startsWith ·) then return found word
      if word == "set_option" then
        let option := String.ofList (next.takeWhile fun c => isWordPart c || c == '.')
        unless words.describingOptions.contains option || words.describingOptionPrefixes.any (option.startsWith ·) do return found word
      if word == "attribute" && isComment then return found word
      if word == "attribute" && next.head? == some '[' && !onlyDescribes (next.drop 1) then return found word
  return none

end Distill
