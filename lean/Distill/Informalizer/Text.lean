import Lean.Data.Json

/-!
# The text the pipeline writes

English is not a string but a `Text`: a tree whose leaves say what they are (words, a LaTeX
formula, Lean code) and whose `.atom` nodes annotate spans with interactive metadata (definitions,
theorems, tactics, hypotheses, variables). Whoever shows it decides how: the web app typesets the
formulas and renders interactive hover cards for atoms, a LaTeX document would write them out, and
`Text.toMarkup` flattens the tree to a string for tests and debugging.
-/

namespace Distill.Informalizer

open Lean

/-- The semantic role of an interactive atom in rendered English/LaTeX. -/
inductive AtomKind where
  | definition
  | theorem
  | tactic
  | hypothesis
  | variable
  deriving Inhabited, Repr, BEq

instance : ToJson AtomKind where
  toJson
    | .definition => "definition"
    | .theorem => "theorem"
    | .tactic => "tactic"
    | .hypothesis => "hypothesis"
    | .variable => "variable"

instance : FromJson AtomKind where
  fromJson? j := do
    match ← j.getStr? with
    | "definition" => pure .definition
    | "theorem" => pure .theorem
    | "tactic" => pure .tactic
    | "hypothesis" => pure .hypothesis
    | "variable" => pure .variable
    | other => throw s!"unknown atom kind: {other}"

/-- Metadata attached to an interactive span in rendered English/LaTeX. -/
structure AtomInfo where
  kind : AtomKind
  /-- Short title for the hover header, e.g. `"subset"`, `"Distill.Set.ext"`, `"intro"`. -/
  title : String
  /-- Canonical Lean constant or identifier name when available. -/
  leanName? : Option String := none
  /-- English meaning or theorem statement in markup (`$...$` / `` `...` ``). -/
  summary? : Option String := none
  /-- Lean type signature or tactic snippet. -/
  leanSignature? : Option String := none
  /-- Lean module where the declaration is defined, e.g. `"Distill.Definitions.Sets"`. -/
  module? : Option String := none
  /-- One-based line number in the defining module if known. -/
  sourceLine? : Option Nat := none
  /-- Docstring from the Lean environment if available. -/
  doc? : Option String := none
  deriving Inhabited, Repr, BEq, FromJson, ToJson

inductive Text where
  /-- Words and punctuation. -/
  | plain (s : String)
  /-- A LaTeX formula, without delimiters. -/
  | math (tex : String)
  /-- Lean source, on one line. -/
  | code (lean : String)
  /-- The parts one after the other, with nothing in between. -/
  | seq (parts : Array Text)
  /-- An interactive span carrying hover/navigation metadata around `body`. -/
  | atom (info : AtomInfo) (body : Text)
  deriving Inhabited, Repr, BEq

namespace Text

instance : Coe String Text := ⟨.plain⟩

instance : Append Text where
  append
    | .seq a, .seq b => .seq (a ++ b)
    | .seq a, b => .seq (a.push b)
    | a, .seq b => .seq (#[a] ++ b)
    | a, b => .seq #[a, b]

def empty : Text := .seq #[]

/-- The leaves in reading order, with neighbouring words merged and empty leaves dropped.
Atom wrappers are unwrapped so plain-text consumers see the underlying leaves. -/
def leaves.go (t : Text) (acc : Array Text) : Array Text :=
  match t with
  | .seq parts => parts.attach.foldl (fun acc ⟨p, _⟩ => leaves.go p acc) acc
  | .atom _ body => leaves.go body acc
  | .plain "" => acc
  | .plain s =>
    match acc.back? with
    | some (.plain s') => acc.pop.push (.plain (s' ++ s))
    | _ => acc.push (.plain s)
  | t => acc.push t

def leaves (t : Text) : Array Text :=
  leaves.go t #[]

/-- Normalized tree segments for rich serialization: flattens `.seq`, merges adjacent `.plain`
nodes, drops empty leaves, and preserves `.atom` wrappers recursively. -/
partial def normalizeNodes (t : Text) : Array Text :=
  go t #[]
where
  go (t : Text) (acc : Array Text) : Array Text :=
    match t with
    | .seq parts => parts.foldl (fun acc p => go p acc) acc
    | .plain "" => acc
    | .plain s =>
      match acc.back? with
      | some (.plain s') => acc.pop.push (.plain (s' ++ s))
      | _ => acc.push t
    | .atom info body =>
      let inner := normalizeNodes body
      if inner.isEmpty then acc else acc.push (.atom info (.seq inner))
    | t => acc.push t

def isEmpty (t : Text) : Bool := t.leaves.isEmpty

/-- Whether the text begins with the words `s`. -/
def startsWith (t : Text) (s : String) : Bool :=
  match t.leaves.toList with
  | .plain p :: _ => p.startsWith s
  | _ => false

/-- The text with its first letter in upper case. Text that begins with a formula or with code is
unchanged. -/
partial def capitalize (t : Text) : Text :=
  (go t).getD t
where
  /-- `none` if `t` is empty, so that the first letter is to be looked for after it. -/
  go : Text → Option Text
    | .plain "" => none
    | .plain s => some (.plain s.capitalize)
    | .seq parts => do
      let i ← parts.findIdx? (!·.isEmpty)
      return .seq (parts.set! i (← go parts[i]!))
    | .atom info body => return .atom info (← go body)
    | t => some t

/-- The parts with `separator` between them. -/
def intercalate (separator : Text) (parts : List Text) : Text :=
  match parts with
  | [] => empty
  | first :: rest => rest.foldl (fun acc p => acc ++ separator ++ p) first

/-- "a", "a and b", "a, b and c". -/
def joinAnd : List Text → Text
  | [] => empty
  | [a] => a
  | [a, b] => a ++ " and " ++ b
  | a :: rest => a ++ ", " ++ joinAnd rest

/-- `s` between backticks. The fence is longer than any run of backticks in `s`, as in
Markdown. -/
private def fenced (s : String) : String :=
  let (longest, _) := s.foldl (init := (0, 0)) fun (longest, run) c =>
    if c == '`' then (max longest (run + 1), run + 1) else (longest, 0)
  let fence := "".pushn '`' (longest + 1)
  let pad := if s.startsWith "`" || s.endsWith "`" then " " else ""
  s!"{fence}{pad}{s}{pad}{fence}"

/-- The text as one string, with formulas as `$…$` and code as `` `…` ``. For tests, logs and
anything else that wants to read the text rather than lay it out. -/
def toMarkup (t : Text) : String :=
  String.join <| t.leaves.toList.map fun
    | .plain s => s
    | .math tex => s!"${tex}$"
    | .code lean => fenced lean
    | .seq _ | .atom .. => ""

private partial def nodeToJson : Text → Json
  | .plain s => json% { kind: "text", text: $s }
  | .math tex => json% { kind: "math", text: $tex }
  | .code lean => json% { kind: "code", text: $lean }
  | .atom info body =>
    let children := (normalizeNodes body).map nodeToJson
    json% { kind: "atom", atom: $info, children: $children }
  | .seq _ => .null

private partial def nodeFromJson? (j : Json) : Except String Text := do
  match ← j.getObjValAs? String "kind" with
  | "text" => pure (.plain (← j.getObjValAs? String "text"))
  | "math" => pure (.math (← j.getObjValAs? String "text"))
  | "code" => pure (.code (← j.getObjValAs? String "text"))
  | "atom" =>
    let info ← j.getObjValAs? AtomInfo "atom"
    let children ← (← (← j.getObjVal? "children").getArr?).mapM nodeFromJson?
    pure (.atom info (.seq children))
  | kind => throw s!"unknown kind of text: {kind}"

/-- A list of rich nodes: `{"kind": "text" | "math" | "code", "text": …}` or
`{"kind": "atom", "atom": {…}, "children": […]}`. -/
instance : ToJson Text where
  toJson t := .arr <| (normalizeNodes t).map nodeToJson

instance : FromJson Text where
  fromJson? j := do
    let parts ← (← j.getArr?).mapM nodeFromJson?
    return .seq parts

end Text

end Distill.Informalizer
