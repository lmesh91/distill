import Distill.English.Recall
import Lean
import Distill.Core.SomeNumber
import Distill.Core.Concepts
import Distill.Core.Document
import Distill.English.Syntax
import Distill.English.PropElab
import Distill.English.FunctionPhrase
import Distill.English.Kept
import Distill.English.Suggest
import Distill.English.TwoMeanings

/-!
# Distill English Declaration Commands

Elaborates English declarations (`distill theorem/lemma/example/def/structure/inductive`)
directly into genuine Lean 4 declarations, sharing `PropElab.lean` with `Tactics.lean`.
-/

namespace Distill.English

open Lean Meta Elab Command Distill.Core

/-- Extract the space-joined title phrase from a null-node of `distill_title_word` children. -/
def extractTitlePhrase (stx : Syntax) : String :=
  let words := stx.getArgs.toList
    |>.map (fun w => (w.reprint.getD "").trimAscii.toString)
    |>.filter (!·.isEmpty)
  String.intercalate " " words

/-- Convert an English title (`subset property of intersection`) into a valid Lean identifier. A
hyphen separates words too: `one-to-one functions` is `one_to_one_functions`. -/
def titleToDeclName (title : String) (preserveSingleCase : Bool := false) : Name :=
  let words := (title.trimAscii.toString.replace "-" " ").splitOn " " |>.filter (!·.isEmpty)
  match words with
  | [single] =>
    if (single.splitOn ".").length > 1 then
      (single.splitOn ".").foldl (init := Name.anonymous) fun acc seg =>
        if seg.isEmpty then acc else Name.str acc seg
    else if preserveSingleCase then
      let chars := single.toList.filter fun c => c.isAlphanum || c == '_' || c == '\''
      let clean := String.ofList chars
      Name.mkSimple (if clean.isEmpty then "distill_decl" else clean)
    else
      let chars := single.toLower.toList.filter fun c => c.isAlphanum || c == '_'
      let clean := String.ofList chars
      Name.mkSimple (if clean.isEmpty then "distill_thm" else clean ++ primes)
  | _ =>
    let parts := words
      |>.map (fun w => String.ofList (w.toLower.toList.filter fun c => c.isAlphanum || c == '_'))
      |>.filter (!·.isEmpty)
    let slug := String.intercalate "_" parts
    Name.mkSimple (if slug.isEmpty then "distill_thm" else slug ++ primes)
where
  /-- `foo'` is another name than `foo`. An apostrophe inside a title, as in "Cantor's theorem", is not. -/
  primes : String := String.ofList (title.trimAscii.toString.toList.reverse.takeWhile (· == '\''))

/-- `titleToDeclName`, avoiding names that Lean would not read back: `open`, `2nd_theorem`. -/
def declNameOfTitle (title : String) (preserveSingleCase : Bool := false) :
    CommandElabM Name := do
  let name := titleToDeclName title preserveSingleCase
  let .str .anonymous s := name | return name
  if (Parser.getTokenTable (← getEnv)).find? s |>.isSome then return Name.mkSimple s!"{s}_"
  return if s.front.isDigit then Name.mkSimple s!"thm_{s}" else name

/-- Elaborate a statement-position `distill_prop` into a Lean `term`. With `unsaid`, "if n is even, …" is about every `n`;
otherwise a name that nothing introduces is an object of the theorem. -/
def stmtPropToTerm (p : Syntax) (unsaid : NewLetters := .claimed) : CommandElabM (TSyntax `term) :=
  liftTermElabM (distillPropToTerm p unsaid)

/-- Extract a short alphanumeric tag (≤ 2 chars for atomic identifiers, ≤ 4 chars for binary
relations) from a proposition syntax node to derive readable hypothesis names (e.g. `C ⊆ A` →
`hCA`, `x ∈ A` → `hxA`). -/
private partial def shortSyntaxTag? : Syntax → Option String
  | .ident _ _ val _ =>
    let s := val.eraseMacroScopes.toString
    if !s.isEmpty && s.length <= 2 && s.toList.all Char.isAlphanum then some s else none
  | .node _ _ #[a] => shortSyntaxTag? a
  | .node _ _ #[.atom _ "(", inner, .atom _ ")"] => shortSyntaxTag? inner
  | .node _ _ #[lhs, .atom _ _, rhs] =>
    match shortSyntaxTag? lhs, shortSyntaxTag? rhs with
    | some a, some b => if (a ++ b).length <= 4 then some (a ++ b) else none
    | _, _ => none
  | _ => none

/-- Derive a descriptive base hypothesis name from a `Suppose ...` fact syntax node. -/
private partial def deriveHypBaseFromSyntax : Syntax → String
  | .node _ _ #[a] => deriveHypBaseFromSyntax a
  | .node _ _ #[.atom _ "(", inner, .atom _ ")"] => deriveHypBaseFromSyntax inner
  | .node _ _ #[lhs, .atom _ _, rhs] =>
    match shortSyntaxTag? lhs, shortSyntaxTag? rhs with
    | some a, some b => s!"h{a}{b}"
    | some a, none => s!"h{a}"
    | _, _ => "h"
  | .node _ _ #[.atom _ "¬", inner] =>
    (shortSyntaxTag? inner).map (s!"hn{·}") |>.getD "h"
  | stx =>
    (shortSyntaxTag? stx).map (s!"h{·}") |>.getD "h"

/-- Pick a hypothesis name not already present in `used`, appending a numeric suffix on clash. -/
private def freshHypName (base : String) (used : Array Name) : Name := Id.run do
  let n0 := Name.mkSimple base
  if base != "h" && !used.contains n0 then return n0
  let mut idx := 1
  while used.contains (Name.mkSimple s!"{base}{idx}") do
    idx := idx + 1
  return Name.mkSimple s!"{base}{idx}"

/-- The object `x` in the context of the lines after the one that introduces it. -/
private def objectBinder (d : Described) (x : Ident) :
    CommandElabM (TSyntax `Lean.Parser.Term.bracketedBinder) := do
  if d.structure?.isSome then `(bracketedBinder| ($x : Type _))
  else match d.type? with
    | some type => `(bracketedBinder| ($x : $type))
    | none => `(bracketedBinder| {$x : _})

/-- "element of G" is about a type or a set, and only the objects before it say which. They also say which letters are new in an implication that is
assumed: see `isAboutEvery`. -/
private def needsObjects (env : Environment) (p : Syntax) (unsaid : NewLetters) : Bool :=
  let isAssumed (s : Syntax) := (Claim.of s matches .implies .. | .iff ..) && (unsaid == .assumed || s != p && s != mainReading p)
  (p.find? fun s => isAssumed s || (s.isOfKind dcNoun &&
    (let senses := (conceptsOf env s).map (·.sense); senses.contains .type && senses.any (· != .type))) ||
    -- So is "x ∈ G"
    s.isOfKind `«term_∈_»).isSome

/-- `stmtPropToTerm` after what `binders` introduce. -/
private def propAfter (binders : Array (TSyntax `Lean.Parser.Term.bracketedBinder)) (p : Syntax)
    (unsaid : NewLetters := .claimed) :
    CommandElabM (TSyntax `term) := do
  if !needsObjects (← getEnv) p unsaid then return ← stmtPropToTerm p unsaid
  runTermElabM fun _ => Term.withAutoBoundImplicit <| Term.elabBinders binders fun _ => distillPropToTerm p unsaid

/-- The objects that a line introduces by name. -/
private def objectsOfLine (line : Syntax) : Array Syntax :=
  if line.isOfKind ``dsLetBe then
    (extractVarList line[1] ++ line[5].getArgs.flatMap fun next => next.getArgs.flatMap extractVarList).map (·.raw)
  else if line.isOfKind ``dsLet then (namesOf (mainPhrase line[1])).map fun x => (mkIdent x).raw else #[]

/-- "Let R be the relation on ℤ with x R y if and only if 3 ∣ x - y" says what kind of object `R` is, and when it holds, for any
two things. -/
private def relationLines (known : Array Name) (line : Syntax) : CommandElabM (Array Syntax) := do
  let parts := line.getArgs
  let [R, x, R', y] := ((parts.eraseIdxIfInBounds 6).filter (·.isIdent)).toList | throwErrorAt line "say when two things are related, as in 'x R y if and only if …'"
  if R.getId != R'.getId then throwErrorAt R' "this has to say when two things are related by {R}, as in 'x {R} y if and only if …'"
  if x.getId == y.getId then throwErrorAt y "this only says when something is related to itself. Use two variables"
  for z in [x, y] do
    if known.contains z.getId || z.getId == R.getId then
      throwErrorAt z "'{z}' stands for something already, so this does not say when any two things are related. Use a new variable"
  let condition := parts[parts.size - 2]!
  if let some again := condition.find? fun s => s.isIdent && s.getId == R.getId then throwErrorAt again "this uses {R} to define it"
  let type := line[6]
  let object := mkNode ``dnpDescribed
    #[mkNullNode, mkNullNode, mkNullNode #[R], mkNullNode #[mkAtom ":", ← `($(⟨type⟩) → $(⟨type⟩) → Prop)], mkNullNode, mkNullNode]
  let related ← `($(⟨R'⟩) $(⟨x⟩) $(⟨y⟩))
  let condition ← stmtPropToTerm condition (unsaid := .fixed)
  return #[(mkNode ``dsLet #[mkAtom "Let ", object, mkAtom "."]).raw,
    (mkNode ``dsSuppose #[mkAtom "Suppose ", mkNullNode, ← `(∀ $(⟨x⟩):ident $(⟨y⟩):ident, $related ↔ $condition), mkAtom "."]).raw]

/-- See `recordUse`. -/
structure NameOfDefined where
  deriving TypeName

/-- This word was used, but not in what Lean reads: it names what is defined, or says that `X` is a set where Lean has a type. See `English/Understood.lean`. -/
def recordUse (x : Syntax) : CommandElabM Unit :=
  pushInfoLeaf (.ofCustomInfo { stx := x, value := Dynamic.mk NameOfDefined.mk })

/-- See `simplerLines`. -/
private partial def partsOfLine (known : Array Name) (line : Syntax) : CommandElabM (Array Syntax) := do
  if line.isOfKind ``dsLetSeveral || line.isOfKind ``dsSupposeSeveral then
    -- One sentence that says several things, each of which could be a sentence
    let first ← if line.isOfKind ``dsLetSeveral then letPart line[1] else pure #[(mkNode ``dsSuppose #[line[0], line[1], line[2], mkAtom "."]).raw]
    let mut lines := first
    for more in line[line.getNumArgs - 2].getArgs do
      let said := more[1]
      lines := lines ++ (← if said.isOfKind ``lmLet then letPart said[1] else
        if said.isOfKind ``lmObjects then
          match factAbout? (known ++ (lines.flatMap objectsOfLine).map (·.getId)) said[0] with
          | some fact => pure #[(mkNode ``dsSuppose #[mkAtom "Suppose ", mkNullNode, ← fact, mkAtom "."]).raw]
          | none => letPart said[0]
        else
        pure #[(mkNode ``dsSuppose #[mkAtom "Suppose ", said[1], said[2], mkAtom "."]).raw])
    return ← lines.flatMapM (partsOfLine known)
  if line.isOfKind ``dsThenBelow then return #[(mkNode ``dsThen #[line[0], line[2], line[3]]).raw]
  if line.isOfKind ``lpBe then checkCount line[2] (extractVarList line[0]).size
  if line.isOfKind ``dsLetBe then
    checkCount line[3] (extractVarList line[1]).size
    for next in line[5].getArgs do
      if let some i := next.getArgs.findIdx? fun s => !(extractVarList s).isEmpty then
        checkCount (mkNullNode (next.getArgs.extract (i + 1) (next.getNumArgs - 1))) (extractVarList next[i]).size
  if line.isOfKind ``dsLetWithKind then return ← letEach #[line[1]] line[3] line[4]
  if line.isOfKind ``dsLetEach then
    return ← letEach (#[line[1]] ++ line[2].getArgs.map (·.getArgs.back!)) line[4] line[5]
  if line.isOfKind ``dsRelation then return ← relationLines known line
  if line.isOfKind ``dsDefineRelation then
    let parts := line.getArgs
    let same := #[parts[0]!, parts[3]!, mkNullNode, mkNullNode, parts[2]!, parts[4]!] ++ parts.extract 5 parts.size
    return ← relationLines known (mkNode ``dsRelation same)
  if !line.isOfKind ``dsFunction then return #[line]
  -- "Let f : ℤ → ℤ be given by f(n) = 2 * n" says what kind of object `f` is, and what its values are.
  let f ← readFunctionPhrase line[0] known.contains
  let object := mkNode ``dnpDescribed
    #[mkNullNode, mkNullNode, mkNullNode #[f.name], mkNullNode #[mkAtom ":", f.type], mkNullNode, mkNullNode]
  let values ← f.arguments.foldrM (init := f.equation) fun x body => `(∀ $x:ident, $body)
  return #[(mkNode ``dsLet #[mkAtom "Let ", object, mkAtom "."]).raw,
    (mkNode ``dsSuppose #[mkAtom "Suppose ", mkNullNode, values, mkAtom "."]).raw]
where
  /-- "Let n ∈ ℤ and n > 0" introduces one object, and the second part is a fact about it. -/
  factAbout? (known : Array Name) (part : Syntax) : Option (CommandElabM Term) := do
    if part.isOfKind ``lpValue then
      guard (known.contains part[0].getId)
      return `($(⟨part[0]⟩):ident = $(⟨part[2]⟩))
    guard (part.isOfKind ``lpObjects)
    let d ← part.find? (·.isOfKind dnpDescribed)
    let { names := before, relation? := some fact, isTyped := false, condition? := none, .. } := ObjectPhrase.of d | none
    guard (isInSymbols d && before.isEmpty)
    let names := namesInRelation d
    guard (!names.isEmpty && names.all (known.contains ·.getId))
    return pure ⟨fact⟩
  letEach (objects : Array Syntax) (article kind : Syntax) : CommandElabM (Array Syntax) :=
    return (← withKind objects article kind).map fun object => (mkNode ``dsLet #[mkAtom "Let ", object, mkAtom "."]).raw
  letPart (part : Syntax) : CommandElabM (Array Syntax) := do
    let part : Syntax := if part.isOfKind ``lpIs then (mkNode ``lpValue #[part[0], mkAtomFrom part[1] " = ", mainReading part[2]]).raw else part
    if part.isOfKind ``lpBe then
      discard <| partsOfLine known part
      return #[(mkNode ``dsLetBe #[mkAtom "Let ", part[0], part[1], part[2], part[3], mkNullNode, mkAtom "."]).raw]
    if part.isOfKind ``lpWithKind then return ← letEach #[part[0]] part[2] part[3]
    if part.isOfKind ``lpObjects then return #[(mkNode ``dsLet #[mkAtom "Let ", part[0], mkAtom "."]).raw]
    unless part.isOfKind ``lpValue do throwErrorAt part "expected something like 'x be an integer', 'x ∈ A' or 'x = 2'"
    -- "Let A = {1, 2, 3}": `A` is any object that is equal to that. What kind of object it is follows from that.
    let x : Ident := ⟨part[0]⟩
    if (part[2].find? fun s => s.isIdent && s.getId == x.getId).isSome then throwErrorAt part[2] "this uses {x} to say what {x} is"
    let object := mkNode ``dnpDescribed #[mkNullNode, mkNullNode, mkNullNode #[x], mkNullNode, mkNullNode, mkNullNode]
    return #[(mkNode ``dsLet #[mkAtom "Let ", object, mkAtom "."]).raw,
      (mkNode ``dsSuppose #[mkAtom "Suppose ", mkNullNode, ← `($x:ident = $(⟨part[2]⟩)), mkAtom "."]).raw]

/-- "Let A and B be subsets of a set X" is "Let X be a set. Let A and B be subsets of X", and so for "Suppose that R is a relation on a set A". -/
private def withObjectsInSlots (line : Syntax) : Array Syntax :=
  let isAboutKinds := [``dsLetBe, ``dsLet].any line.isOfKind || (line.isOfKind ``dsSuppose && areAboutKinds line[2][0])
  -- "Then for every subset A of a set X, P."
  if [``dsThen, ``dsClaim].any line.isOfKind then #[line.setArgs (line.getArgs.map withObjectsOfClaim)] else
  if !isAboutKinds then #[line] else
    let (before, line) := introducedInSlots line
    before.map (fun d => (mkNode ``dsLet #[mkAtom "Let ", d, mkAtom "."]).raw) |>.push line

/-- The lines that a line stands for. There are more ways to begin a sentence than things to say: after this, a line
introduces objects (`dsLetBe`, `dsLet`), supposes facts (`dsSuppose`) or concludes (`dsThen`, `dsClaim`). -/
private def simplerLines (known : Array Name) (line : Syntax) : CommandElabM (Array Syntax) :=
  return (← partsOfLine known line).flatMap withObjectsInSlots

/-- "Let a and b be odd integers. Then their sum is even": put the two objects of a line before in place of
"their". -/
private def withTheirObjects (lines : Array Syntax) : CommandElabM (Array Syntax) := do
  let mut pair? : Option (Syntax × Syntax) := none
  let mut out := #[]
  for line in lines do
    let isTheirs (s : Syntax) := s.isIdent && (s.getId == theirFirst || s.getId == theirSecond)
    let mut line := line
    if let some it := line.find? isTheirs then
      let some (a, b) := pair? | throwErrorAt it "it is not clear which two objects this is about. Say their names"
      line ← line.replaceM fun s => return if isTheirs s then some (if s.getId == theirFirst then a else b) else none
    let names := objectsOfLine line
    if let #[a, b] := names then pair? := some (a, b)
    else if !names.isEmpty then pair? := none
    out := out.push line
  return out

/-- What a theorem with these variables and this claim says. -/
private def typeOfBinders (binders : Array (TSyntax `Lean.Parser.Term.bracketedBinder)) (claim : Term) : CommandElabM Expr :=
  runTermElabM fun _ => do
    let outside ← getLCtx
    Term.withoutErrToSorry <| Term.withAutoBoundImplicit <| Term.elabBinders binders fun _ => do
      let claim ← Term.elabType claim
      Term.synthesizeSyntheticMVarsNoPostponing
      -- With the objects that it uses without introducing them.
      let xs := (← getLCtx).getFVars.filter fun x => !outside.contains x.fvarId!
      let type ← instantiateMVars (← mkForallFVars xs (← instantiateMVars claim) (usedOnly := false))
      instantiateMVars (← Term.levelMVarToParam type)

/-- "f and g are injective" is as many assumptions as objects, as in "f is injective and g is injective".
"A and B are disjoint" is one. -/
private def oneForEach (binders : Array (TSyntax `Lean.Parser.Term.bracketedBinder)) (fact : Syntax) :
    CommandElabM (Array Syntax) := do
  let said := mainReading fact
  unless said.isOfKind ``dpSays do return #[fact]
  let objects := listItems said[0]
  if objects.size < 2 then return #[fact]
  let each := objects.map fun x => said.setArg 0 (mkNullNode #[x])
  runTermElabM fun _ => Term.withAutoBoundImplicit <| Term.elabBinders binders fun _ =>
    Term.withoutModifyingElabMetaStateWithInfo do
      let read (stx : Syntax) : TermElabM Expr := do
        let e ← Term.withoutErrToSorry <| Term.elabType (← distillPropToTerm stx)
        Term.synthesizeSyntheticMVarsNoPostponing
        instantiateMVars e
      try
        let all ← read fact
        let parts ← each.mapM read
        return if ← isDefEq all (mkAndN parts.toList) then each else #[fact]
      catch _ => return #[fact]

/-! ## The form of a statement

What a theorem says has some assumptions and one conclusion, and what a definition is about has only assumptions. These
types cannot say anything else, so whatever an author writes that does not fit is an error, and nothing is left out. -/

/-- A line that says what a statement is about: it introduces objects or supposes facts. -/
private structure SettingLine where
  line : Syntax

private partial def describedIn (stx : Syntax) : Array Syntax :=
  (if stx.isOfKind dnpDescribed then #[stx] else #[]) ++ stx.getArgs.flatMap describedIn

/-- Sort lines into what is given and what is concluded. -/
private def formOfLines (lines : Array Syntax) : CommandElabM (Array SettingLine × Option Syntax) := do
  -- `ℝ` is in no file without a library. Without this, the author hears that nobody knows what `x` is in "x ∈ ℝ".
  let introduced := lines.flatMap fun line => (if line.isOfKind ``dsLetBe then extractVarList line[1] else #[]) ++
    (describedIn line).flatMap fun d => (namesOf d).map mkIdent
  let ofFile ← runTermElabM fun _ => return (← getLCtx).decls.toArray.filterMap (·.map (·.userName))
  for line in lines do for x in line.topDown do if x.isIdent && [`ℝ, `ℂ].contains x.getId then
    if !introduced.any (·.getId == x.getId) && !ofFile.contains x.getId && (← resolveGlobalName x.getId).isEmpty then
      throwErrorAt x (noSuchNumbers x.getId)
  let mut setting : Array SettingLine := #[]
  let mut conclusion? : Option Syntax := none
  -- With the line that the author wrote.
  let mut simpler : Array (Syntax × Syntax) := #[]
  let mut known : Array Name := #[]
  for line in lines do
    let parts ← simplerLines known line
    known := known ++ (parts.flatMap objectsOfLine).map (·.getId)
    simpler := simpler ++ parts.map (line, ·)
  let isConclusion (line : Syntax) := line.isOfKind ``dsThen || line.isOfKind ``dsClaim
  let isGiven (line : Syntax) := [``dsLetBe, ``dsLet, ``dsSuppose].any line.isOfKind
  for (written, line) in simpler, inWords in ← withTheirObjects (simpler.map (·.2)) do
    if isConclusion line then
      if let some first := conclusion? then
        let word (stx : Syntax) := (((stx.reprint.getD "").trimAscii.toString.splitOn " ").headD "")
        for line in #[(simpler.find? (isConclusion ·.2)).elim first (·.1), written] do
          if let some meant := ["Suppose", "Assume", "Let", "Then"].find? fun w =>
              word line != w && !["when", "set", "the", "thus", "than", "there"].contains (word line).toLower && !known.contains (.mkSimple (word line)) && (EditDistance.levenshtein (word line).toLower w.toLower 2).isSome && (word line).length > 2 then
            throwErrorAt line "'{word line}' is no word that a sentence here can begin with. Did you mean '{meant}'?"
        throwErrorAt written "a statement has one conclusion. Join two with 'and', or start the first \
          with 'Suppose that' if it is an assumption"
      conclusion? := some inWords
    else if !isGiven line then throwErrorAt written "unsupported statement line in `distill` declaration"
    else if conclusion?.isSome then
      -- "Then x is positive. Suppose that x is positive." says nothing, if the assumption is taken with the others. A
      -- reader takes what comes after the conclusion for something else, so the author has to say what is meant.
      let i := (simpler.findIdx? (isConclusion ·.2)).getD 0
      let rest := (simpler.extract i).foldl (init := #[]) fun (out : Array (Syntax × Syntax)) part =>
        if out.any (·.1 == part.1) then out else out.push part
      let text (lines : Array Syntax) := "\n  ".intercalate <|
        lines.toList.map fun line => (line.reprint.getD "").trimAscii.toString
      let (claims, supposed) := rest.partition (isConclusion ·.2)
      liftCoreM <| offerReading (mkNullNode (rest.map (·.1))) (text ((supposed ++ claims).map (·.1)))
        "Put the assumptions before the conclusion"
      throwErrorAt written "This comes after the conclusion, so it is not clear whether the theorem assumes it. \
        Put it before the conclusion if it does"
    else setting := setting.push { line := inWords }
  return (setting, conclusion?)

/-- Whether `x` can be the name of an object that is just there, such as `x`, `x₁` or `a_n`. Everything longer may be a word. -/
def isLetter (x : Name) : Bool := isOneLetter x.toString

/-- Whether another line names something that this one does. "Suppose that ¬Q implies ¬P. Then P implies Q" is
about the same `P` and `Q`, and by itself "if n is even, then n + 1 is odd" is about every `n`. -/
private def sharesNames (binders : Array (TSyntax `Lean.Parser.Term.bracketedBinder)) (lines : Array Syntax)
    (line claim : Syntax) : CommandElabM Bool := do
  let namesIn (stx : Syntax) : Array Name := Id.run do
    let mut names := #[]
    for part in stx.topDown do if part.isIdent then names := names.push part.getId
    return names
  -- "Suppose that for every x ∈ A, x ∈ B. If x ∉ B, then x ∉ A": the first sentence says nothing about the `x` of the second.
  let others := (lines.filter (· != line)).flatMap freeNames
  if !(namesIn claim).any others.contains then return false
  -- Words such as "even" are names, too, but they are known.
  let unknown ← runTermElabM fun _ => Term.withAutoBoundImplicit <| Term.elabBinders binders fun _ => unknownNames claim
  return unknown.any others.contains

/-- The words and names in `stx`, one after another -/
private partial def tokensOf (stx : Syntax) : Array String := match stx with
  | .atom _ s => #[s.trimAscii.toString]
  | .ident _ _ x _ => #[x.eraseMacroScopes.toString]
  | .node _ _ args => args.flatMap tokensOf
  | .missing => #[]

/-- The names of sets that functions go from or to, or that relations are on.

In "Let A be a set of integers. Let x ∈ A.", a set is a collection of things that are there without it. In "Let X and Y be sets. Let f be a function
from X to Y.", it is all that there is, and for Lean a type. An author uses one word for both. So a statement is read the first way, and only if that
makes no sense, with these sets as types. Then `x ∈ X` and `A ⊆ X` keep their meaning. What is said of the set itself does not, such as whether it is the same as another one,
since types with as many elements can be the same: `isAboutTypes`. With `X ∩ Y`, the second way makes no sense either. -/
private def setsWithFunctions (lines : Array Syntax) : Array Name := Id.run do
  let mut found : Array String := #[]
  for line in lines do
    let tokens := tokensOf line
    for i in [0:tokens.size] do
      let at' (k : Nat) := tokens[i + k]?.getD ""
      if at' 0 == "from" && ["to", "into", "onto"].contains (at' 2) then found := found ++ #[at' 1, at' 3]
      if ["relation", "relations", "operation", "operations"].contains (at' 0) then
        if at' 1 == "on" then found := found.push (at' 2) else if at' 2 == "on" then found := found.push (at' 3)
      -- `f : X → Y`, and not `x ∈ A → x ∈ B`
      let isInType := i > 0 && [":", "→", "->"].contains tokens[i - 1]!
      if isInType && (at' 1 == "→" || at' 1 == "->") then found := found ++ #[at' 0, at' 2]
  return found.map (·.toName)

/-- Whether `e` is about types as if they were objects. `X = Y`, `X ∈ {Y}` and `{X} ⊆ {Y}` all have to say somewhere that the things they are about are
types, so `Type` is an argument there. In `X → Y` and `x : X`, it is none. -/
def isAboutTypes (e : Expr) : Bool :=
  (e.find? fun | .app _ (.sort u) => !u.isZero | _ => false).isSome

/-- "If P, then for every set A, A ⊆ A": a set is a set of elements of some type, and nothing says which. `type` takes one type `α` for all of them, as in
`∀ α, P → ∀ A : Set α, A ⊆ A`. That is what the sentence says if nothing is about `α` before "for every set A": then `α` can as well be introduced
there, and inside, all sets are sets of the same things, as in every statement. It is not what "if for all sets A, P" says, or "there is a set A". What is
about `α` is not looked at, so a definition or a structure cannot hide anything. -/
def isForEveryType (type : Expr) : Bool :=
  match type with
  | .forallE x t b _ => if x.eraseMacroScopes == `α && t.isSort then isIn (b.instantiate1 α) else isForEveryType b
  | _ => false
where
  α : Expr := .const `α []
  isAbout (e : Expr) : Bool := (e.find? (· == α)).isSome
  /-- Whether everything in `e` that is about `α` is inside of a "for every" that is about it. -/
  isIn : Expr → Bool
    | .mdata _ e => isIn e
    -- `∀ A : Set α, …`, and not `A = ∅ → …`
    | .forallE _ t b _ => if isAbout t then t == α || t.isAppOf `Distill.Set else isIn b
    | .app (.app (.const ``And _) p) q => isIn p && isIn q
    | .app (.app (.const ``Or _) p) q => !(isAbout p && isAbout q) && isIn p && isIn q
    | e => !isAbout e

/-- The names after `∀` and `∃`, and whether they are written without a type. -/
private partial def introducedNames (stx : Syntax) : Array (Name × Bool) :=
  let inside := stx.getArgs.flatMap introducedNames
  let named (names type : Syntax) := names.getArgs.filterMap fun b =>
    let x? := if b.isIdent then some b.getId.eraseMacroScopes
      else if b.isOfKind ``Lean.binderIdent && b[0].isIdent then some b[0].getId.eraseMacroScopes else none
    -- Nothing, or `: _`
    x?.map (·, type.getNumArgs == 0 || type.getArgs.back?.any (·.isOfKind ``Lean.Parser.Term.hole))
  if stx.isOfKind ``Lean.Parser.Term.forall then named stx[1] stx[2] ++ inside
  else if stx.isOfKind ``Lean.Parser.Term.explicitBinder then named stx[1] stx[2] ++ inside
  else if stx.isOfKind ``Lean.unbracketedExplicitBinders then named stx[0] stx[1] ++ inside
  else inside

/-- The names in a formula, but not in what it says about every object or about some object. -/
private partial def namesOutside (stx : Syntax) : Array Name :=
  if stx.isIdent then #[stx.getId.eraseMacroScopes]
  else if stx[0] matches .atom _ "∀" | .atom _ "∃" then #[]
  else stx.getArgs.flatMap namesOutside

/-- What is given, as binders, and the conclusion as a term, if there is one. -/
private def lowerForm (setting : Array SettingLine) (conclusion? : Option Syntax) (explicitBinders : Bool := false)
    (before : Array (TSyntax `Lean.Parser.Term.bracketedBinder) := #[]) (asTypes : Array Name := #[]) (areSetsOfOneType : Bool := false) :
    CommandElabM (Array (TSyntax `Lean.Parser.Term.bracketedBinder) × Option (TSyntax `term)) := do
  let mut introductions : Array (Syntax × Option Described) := #[]
  let lines := setting.map (·.line)
  -- "Let R be a relation" needs the type that it is about, already where the next object is read.
  let ownLetter := (ownLetters.find? (!(← getAround).introduced.contains ·)).getD `α
  let env ← getEnv
  let own ← if (lines.any fun line => !(openNouns env line).isEmpty) then pure #[← `(bracketedBinder| {$(mkIdent ownLetter) : Type _})] else pure #[]
  let mut earlier := own ++ before
  -- "Suppose P and Q" is two lines, if one of them says what kind some objects are.
  let lines := lines.flatMap fun line =>
    if !line.isOfKind ``dsSuppose then #[line] else
      let facts := extractFactList (mainReading line[2][0])
      if facts.any (fun f => (saysWhatKind? (mainReading f)).isSome) then facts.map (line.setArg 2 ·) else #[line]
  for line in lines do
    -- "Let G be a group. Suppose that G is a finite type."
    let mut another? : Option Described := none
    let phrases ← if line.isOfKind ``dsLetBe then
        let more ← line[5].getArgs.mapM fun next => do
          let some names := next.getArgs.find? fun s => !(extractVarList s).isEmpty
            | throwErrorAt next "expected the names of some objects"
          return (extractVarList names, next.getArgs.back!)
        pure (#[(extractVarList line[1], line[4])] ++ more)
      else if line.isOfKind ``dsLet then pure #[(#[], line[1])]
      else if line.isOfKind ``dsSuppose then
        -- "Suppose A and B are sets with A ⊆ B" says what `A` and `B` are, unless that is known.
        let known := introductions.flatMap fun (_, d?) => d?.elim #[] (·.names.map (·.getId))
        let before := earlier
        let kind? ← if let #[fact] := extractFactList line[2] then
            let fact := mainReading fact
            if !fact.isOfKind ``«term_∈_» && (saysWhatKind? fact).isNone then pure none else
              runTermElabM fun _ => Term.withAutoBoundImplicit <| Term.elabBinders before fun _ => saysWhatKindHere? fact
          else pure none
        match kind? with
        | some (names, phrase) =>
          if names.all (known.contains ·.getId) then
            let d ← runTermElabM fun _ => Term.withAutoBoundImplicit <| Term.elabBinders before fun _ => introducedByName names phrase
            another? := if d.structure?.isSome then some d else none
          pure (if names.any (known.contains ·.getId) then #[] else #[(names, phrase)])
        | none => pure #[]
      else pure #[]
    if phrases.isEmpty then introductions := introductions.push (line, another?)
    for (names, phrase) in phrases do
      let known := earlier
      -- What was introduced before decides whether "element of X" is about a type or a set.
      let d ← runTermElabM fun _ => Term.withAutoBoundImplicit <| Term.elabBinders known fun _ =>
        introducedByName names phrase
      let isPlainSet := d.isOpenType && d.structure?.isNone && d.conditions.isEmpty && (tokensOf phrase).all fun word =>
        ["set", "sets", "a", "any"].contains word || d.names.any (·.getId.toString == word)
      let (types, others) := if isPlainSet then d.names.partition (asTypes.contains ·.getId) else (#[], d.names)
      unless types.isEmpty do for noun in phrase.topDown do if noun.isOfKind dcNoun then for word in noun.getArgs do if word.isAtom then recordUse word
      let parts ← types.mapM fun x => return { d with names := #[x], type? := some (← `(Type _)), isOpenType := false }
      for d in if others.isEmpty then parts else parts.push { d with names := others } do
        introductions := introductions.push (line, some d)
        -- "Let R and S be relations" is about two on one set, and "Let R be a relation and let S be a relation" does not say so.
        let isOne := d.isOpenType && d.names.size > 1 && !(d.type?.any fun type => (openNouns env type).all (·.2))
        for x in d.names do
          let isNext := isOne && d.names.toList.head?.any fun first => first.getId != x.getId
          let d := if isNext then { d with type? := d.names.toList.head?.map fun first => ⟨mkNode ``typeOfTerm #[first.raw]⟩ } else d
          earlier := earlier.push (← objectBinder d x)
  let allLines := lines ++ conclusion?.toArray
  let mut binders : Array (TSyntax `Lean.Parser.Term.bracketedBinder) := #[]
  let mut usedNames : Array Name := #[]
  -- Those that no sentence introduces
  let mut mentioned : Array Name := #[]
  -- All sets in a statement are sets of the same type, unless it says something else.
  let env ← getEnv
  let isAboutSets : Syntax × Option Described → Bool
    -- "a set of sets"
    | (_, d?) => d?.any fun d => d.isOpenType || d.type?.any fun type => (type.raw.find? (·.isOfKind dcNoun)).any fun noun => noun.getArgs.any fun part => !(openNouns env part).isEmpty
  -- Sets of one theorem are parts of one whole. Of a relation and anything else, nobody would think so.
  let nouns := allLines.flatMap (openNouns env)
  if nouns.size > 1 then if let some (noun, isSet) := (nouns.extract 1 nouns.size).find? (!·.2) <|> (if nouns.any (!·.2) then nouns[1]? else none) then
    throwErrorAt noun "this does not say what '{wordsOf noun}' is about, and there is more than one thing here that it could be. Say it, as in '{if isSet then "set of integers" else if ["relation", "operation"].any fun word => ((wordsOf noun).splitOn word).length > 1 then s!"{wordsOf noun} on A" else s!"{wordsOf noun} of A"}'"
  let claim? := conclusion?.map fun line => if line.isOfKind ``dsThen then line[1] else line[0]
  if introductions.any isAboutSets || claim?.any (isAboutEveryOpenType env ·) || areSetsOfOneType then
    let introduced := (← getAround).introduced ++ introductions.flatMap fun (_, d?) => (d?.map (·.names.map (·.getId))).getD #[]
    let letter := (ownLetters.find? (!introduced.contains ·)).getD `α
    usedNames := usedNames.push letter
    binders := binders.push (← `(bracketedBinder| {$(mkIdent letter) : Type _}))
  for (line, d?) in introductions do
    if let some d := d? then
      let before := usedNames
      for x in d.names do
        if x.getId == `itself then throwErrorAt x "'itself' is a word and no name. Use a letter"
        unless usedNames.contains x.getId do usedNames := usedNames.push x.getId
      let xs := d.names
      if let some c := d.structure? then
        for x in xs do
          -- `Int` would be another set here, and "an integer" the same as before.
          let isKind ← (← resolveGlobalName x.getId).anyM fun (c, _) => do
            return (saidBy? (← getEnv) c).any fun info => info.type.getForallBody.isSort && !info.type.getForallBody.isProp
          if isKind then throwErrorAt x "'{x.getId}' is a kind of object already, so it cannot be any set here. Use a letter"
          unless before.contains x.getId do binders := binders.push (← `(bracketedBinder| ($x : Type _)))
          for operation in operationsOf env c do
            let known := binders
            let isKnown ← runTermElabM fun _ => Term.withAutoBoundImplicit <| Term.elabBinders known fun _ => do
              return (← trySynthInstance (← Term.elabType (← `($(mkCIdent operation) $x)))) matches .some _
            unless isKnown do binders := binders.push (← `(bracketedBinder| [$(mkCIdent operation) $x]))
          binders := binders.push (← `(bracketedBinder| [$(says c #[⟨x.raw⟩])]))
      else
        let type ← d.type?.getDM `(_)
        let isExplicit := explicitBinders || (d.type?.isSome && !d.isOpenType)
        let bind (xs : Array Ident) (type : Term) := if isExplicit then `(bracketedBinder| ($xs* : $type)) else `(bracketedBinder| {$xs* : $type})
        if h : d.isOpenType ∧ xs.size > 1 ∧ !(openNouns env type).all (·.2) then
          binders := binders.push (← bind #[xs[0]] type)
          binders := binders.push (← bind (xs.extract 1 xs.size) ⟨mkNode ``typeOfTerm #[xs[0]]⟩)
        else binders := binders.push (← bind xs type)
      for fact in d.conditions do
        let h := freshHypName (deriveHypBaseFromSyntax fact) usedNames
        usedNames := usedNames.push h
        binders := binders.push (← `(bracketedBinder| ($(mkIdent h) : $fact)))
    else
      let known := binders
      let listed := extractFactList line[2]
      -- The types decide between readings, so the names must be known. This is rarely needed.
      let facts ← if !listed.any hasReadings then pure listed else
        runTermElabM fun _ => Term.withAutoBoundImplicit <| Term.elabBinders known fun _ => chooseFacts listed
      for item in ← facts.flatMapM (oneForEach known) do
        let itemTerm ← propAfter known item (unsaid := if ← sharesNames known allLines line item then .fixed else .assumed)
        for x in ← firstMentioned binders itemTerm do
          usedNames := usedNames.push x
          mentioned := mentioned.push x
          binders := binders.push (← `(bracketedBinder| {$(mkIdent x) : _}))
        let hNm := freshHypName (deriveHypBaseFromSyntax itemTerm.raw) usedNames
        usedNames := usedNames.push hNm
        let hId := mkIdent hNm
        binders := binders.push (← `(bracketedBinder| ($hId : $itemTerm)))
  let some claim := claim? | return (binders, none)
  -- "Suppose 2 * n = 3. Then n is an even integer": that `n` is an integer is claimed here. It would be taken for granted, and the claim would follow.
  let introduced := binders.flatMap fun b => if b.raw.isOfKind ``Lean.Parser.Term.instBinder then #[] else b.raw[1].getArgs.map (·.getId)
  let members := binders.flatMap (namesOfMembers ·)
  for x in kindsClaimed (← getEnv) claim do
    if !members.contains x.getId && (mentioned.contains x.getId || !introduced.contains x.getId) then
      throwErrorAt x "nothing before this says what kind of object '{x.getId}' is, and here that would be a part of the claim. Say it first, as in \"Let {x.getId} be an integer.\""
  let shares ← sharesNames binders allLines (conclusion?.getD .missing) claim
  let claim ← propAfter binders claim (unsaid := if shares then .fixed else .claimed)
  for x in ← firstMentioned binders claim do binders := binders.push (← `(bracketedBinder| {$(mkIdent x) : _}))
  return (binders, some claim)
where
  /-- The letters that `fact` is the first to mention, if they have to be introduced right before it. Lean puts what nobody has introduced before
  everything else, where nobody knows yet that `A` is a set of the same things as `X`: "Let X be a set. Suppose that A ⊆ X." -/
  firstMentioned (before : Array (TSyntax `Lean.Parser.Term.bracketedBinder)) (fact : Term) : CommandElabM (Array Name) := do
    if before.isEmpty then return #[]
    let news := (← try runTermElabM fun _ => Term.withAutoBoundImplicit <| Term.elabBinders before fun _ => unknownNames.unknownIn fact
      catch _ => pure #[]).filter isLetter
    if news.isEmpty then return #[]
    let saved ← get
    let makesSense (binders : Array (TSyntax `Lean.Parser.Term.bracketedBinder)) : CommandElabM Bool := do
      try return !(← typeOfBinders binders fact).hasExprMVar catch _ => return false finally set saved
    if ← makesSense before then return #[]
    -- "Suppose there is x ∈ X. Then x ∈ X": this is about the `x` that there is, and what is said about that has ended.
    for x in news do if before.any fun b => (introducedNames b).any (·.1 == x) then
      let place := (fact.raw.find? fun s => s.isIdent && s.getId.eraseMacroScopes == x).getD fact
      throwErrorAt place "above, '{x}' is only introduced inside of a claim, and ends with it. Introduce it in a sentence of its own, or use another letter here"
    -- In "for all a ∈ G, a * a = b", nobody can tell whether `b` is an object that comes before the `a`, or a mistake.
    unless news.all (namesOutside fact).contains do return #[]
    return if ← makesSense (before ++ (← news.mapM fun x => `(bracketedBinder| {$(mkIdent x) : _}))) then news else #[]

/-- A variable as Lean shows it in a header. -/
def showBinder (x : Expr) : TermElabM (TSyntax `Lean.Parser.Term.bracketedBinder) := do
  let d ← x.fvarId!.getDecl
  let type ← instantiateMVars d.type
  let isAutomatic := type.isAppOf ``autoParam
  let type := type.cleanupAnnotations
  let type ← if type.isSort && !type.isProp then `(Type _) else PrettyPrinter.delab type
  let x := mkIdent d.userName
  if isAutomatic then return ← `(bracketedBinder| ($x : $type := by grind))
  match d.binderInfo with
  | .default => `(bracketedBinder| ($x : $type))
  | .instImplicit => `(bracketedBinder| [$x : $type])
  | _ => `(bracketedBinder| {$x : $type})

/-- `showBinder`, for another command: what was understood is kept, and not read again. -/
private def keepBinder (x : Expr) : TermElabM (TSyntax `Lean.Parser.Term.bracketedBinder) := do
  let d ← x.fvarId!.getDecl
  let type ← keep d.type
  let x := mkIdent d.userName
  match d.binderInfo with
  | .default => `(bracketedBinder| ($x : $type))
  | .instImplicit => `(bracketedBinder| [$x : $type])
  | _ => `(bracketedBinder| {$x : $type})

/-- The lines of a definition or structure, as binders for the command that makes it. They can mention what comes `before`
them. -/
def plainBinders (lines : Array Syntax) (explicitBinders : Bool)
    (before : Array (TSyntax `Lean.Parser.Term.bracketedBinder) := #[]) :
    CommandElabM (Array (TSyntax `Lean.Parser.Term.bracketedBinder)) := do
  let (setting, conclusion?) ← formOfLines lines
  if let some line := conclusion? then
    throwErrorAt line "this says something and does not define anything. If it is assumed, write 'Suppose that …'"
  let read (asTypes : Array Name) : CommandElabM (Array (TSyntax `Lean.Parser.Term.bracketedBinder)) := do
    let (binders, _) ← lowerForm setting none explicitBinders before asTypes
    if binders.isEmpty then return #[]
    runTermElabM fun _ => Term.withAutoBoundImplicit <| Term.elabBinders before fun _ => Term.elabBinders binders fun xs => do
      Term.synthesizeSyntheticMVarsNoPostponing
      xs.mapM keepBinder
  let saved ← get
  -- As they are written, and with "on A" instead of "on a set A"
  let withFunctions := setsWithFunctions (lines ++ setting.map (·.line))
  if withFunctions.isEmpty then return ← read #[]
  try
    let binders ← read #[]
    if (← get).messages.hasErrors then throwError "it makes no sense"
    return binders
  catch _ =>
    set saved
    try
      let binders ← read withFunctions
      if (← get).messages.hasErrors then throwError "nor does this"
      return binders
    catch _ =>
      -- What is wrong is said about the usual reading.
      set saved
      read #[]

/-- Lean takes a name that it does not know for an object that comes before everything else. For a letter, as in "Suppose that A ⊆ B", that is what
an author means. A word is no such name: "The empty set is unique" does not say that ∅ = unique. `type` is what Lean made of the text in `places`. -/
def checkWords (places : Array Syntax) (introduced : Array Name) (type : Expr) : CommandElabM Unit := do
  let rec added : Expr → List Name
    | .forallE x _ b _ | .lam x _ b _ => x :: added b
    | .mdata _ e => added e
    | _ => []
  let introduced := introduced ++ places.flatMap fun p => (introducedNames p).map (·.1)
  for x in added type do
    if x.hasMacroScopes || introduced.contains x || isLetter x then continue
    for place in places do
      if let some place := place.find? fun | .ident _ _ y _ => y.eraseMacroScopes == x | _ => false then
        logErrorAt place (← saysNothingOf x place (canBeWord := true))
        return

/-- If Lean cannot make sense of a statement because of two things that do not fit together, say which, at its first line with that. What Lean
says about it is not for the author, so there are only the `messages` from before. -/
private def checkFits (binders : Array (TSyntax `Lean.Parser.Term.bracketedBinder)) (claim : Term) (messages : MessageLog) :
    CommandElabM Term := do
  let now := (← get).messages
  let type? ← try some <$> typeOfBinders binders claim catch _ => pure none
  modify ({ · with messages := now })
  -- With one, it is not known what kind of object the `n` in "for all n" is.
  let withoutKind := (introducedNames claim).filterMap fun (x, isWithout) => if isWithout then some x else none
  let isOpen (type : Expr) : Bool := (type.find? fun
    | .forallE x t _ _ => t.getAppFn.isMVar && withoutKind.contains x.eraseMacroScopes
    | _ => false).isSome
  if let some type ← (type?.filter (!isOpen ·)).filterM canBeStated then
    let introduced := binders.flatMap fun b => if b.raw.isOfKind ``Lean.Parser.Term.instBinder then #[] else b.raw[1].getArgs.map (·.getId)
    checkWords (binders.map (·.raw) |>.push claim) introduced type
    return claim
  for n in [0:binders.size + 1] do
    let line : Syntax := (binders[n]?.map (·.raw)).getD claim
    let found? ← try
        runTermElabM fun _ => Term.withAutoBoundImplicit <| Term.elabBinders (binders.extract 0 n) fun _ => mismatch? line
      catch _ => break
    if let some (place, message) := found? then
      -- "'x' is an element of ?m.1" says that nobody knows what `x` is.
      let isAboutUnknown := (((← message.toString).splitOn "?m").length > 1)
      let unknown ← if !isAboutUnknown then pure #[] else
        runTermElabM fun _ => Term.withAutoBoundImplicit <| Term.elabBinders (binders.extract 0 n) fun _ => unknownNames.unknownIn ⟨place⟩
      let place? := unknown[0]?.bind fun x => place.find? fun | .ident _ _ y _ => x == y | _ => false
      let (place, message) ← match place? with
        | some x => pure (x, toMessageData (← saysNothingOf x.getId x))
        | none => pure (place, message)
      modify ({ · with messages })
      -- The theorem goes on without this sentence making sense, so that its proof stays where it is.
      logErrorAt place message
      return claim
    -- The first line without a meaning is the one with the mistake. What comes after it would be said to be wrong because of it.
    if n < binders.size then
      modify ({ · with messages := {} })
      try
        runTermElabM fun _ => Term.withoutErrToSorry <| Term.withAutoBoundImplicit <| Term.elabBinders (binders.extract 0 (n + 1)) fun _ =>
          Term.synthesizeSyntheticMVars
      catch e => logException e
      let mistakes := (← get).messages.toList.filter (·.severity == .error)
      modify ({ · with messages := now })
      if let some mistake := mistakes[0]? then
        -- What Lean calls `?m` is no help. In "Let X be a set. Suppose that A ⊆ X", nobody has said what `A` is.
        let unknown ← if !isAboutUnknownKind (← mistake.data.toString) then pure #[] else
          runTermElabM fun _ => Term.withAutoBoundImplicit <| Term.elabBinders (binders.extract 0 n) fun _ => unknownNames.unknownIn ⟨line⟩
        modify ({ · with messages := messages.add mistake })
        if let some x := unknown[0]?.bind fun x => line.find? fun | .ident _ _ y _ => x == y | _ => false then
          modify ({ · with messages })
          logErrorAt x (← saysNothingOf x.getId x)
        return claim
  -- If only the claim makes no sense, the proof below it is still the proof of this theorem.
  let isOnlyTheClaim ← try discard <| typeOfBinders binders (← `(True)); pure true catch _ => pure false
  modify ({ · with messages := now })
  unless isOnlyTheClaim do
    if messages.hasErrors || now.hasErrors then return claim
    -- Two lines before it do not fit together, or one of them does not say enough. Lean would say so later, in its own words.
    for n in [0:binders.size] do
      let error? ← try discard <| typeOfBinders (binders.extract 0 (n + 1)) (← `(True)); pure none catch e => pure (some e)
      modify ({ · with messages := now })
      if let some e := error? then
        modify ({ · with messages })
        withRef (binders[n]?.map (·.raw) |>.getD claim) <| logException e
        break
    return claim
  let unknown ← runTermElabM fun _ => Term.withAutoBoundImplicit <| Term.elabBinders binders fun _ => unknownNames.unknownIn claim
  let before := (← get).messages
  modify ({ · with messages := {} })
  let isOpen ← try pure (isOpen (← typeOfBinders binders claim)) catch e => logException e; pure false
  let mistakes := (← get).messages
  modify ({ · with messages := before })
  -- Lean says that `x : ?m` is no element of `G`. That is not what is wrong.
  let isAboutUnknown := isOpen || (← mistakes.toList.anyM fun m => return ((← m.data.toString).splitOn "?m").length > 1)
  if !isAboutUnknown && mistakes.hasErrors then modify ({ · with messages := before ++ mistakes }) else
    let first? (xs : Array Name) : Option Syntax := claim.raw.find? fun | .ident _ _ x _ => xs.contains x.eraseMacroScopes | _ => false
    let known := binders.flatMap fun b => b.raw[1].getArgs.map (·.getId)
    -- "n = n for all n", where nothing says what the second `n` is
    if let some x := first? unknown then logErrorAt x (← saysNothingOf x.getId x)
    else if let some x := first? (withoutKind.filter known.contains) then
      logErrorAt x m!"'{x.getId}' stands for something already. Give what is meant here another name"
    else if let some x := first? withoutKind then logErrorAt x m!"nothing says what kind of object '{x.getId}' is. Say it, as in '{x.getId} ∈ ℤ'"
    else logErrorAt claim "this does not fit together, or it is not clear what kind of objects it is about. Introduce them, as in \"Let n be an integer.\""
  `((sorry : Prop))
where
  /-- What makes sense line by line can still be no theorem, if nothing says what kind of object `R` is. Lean puts a variable for that if it can,
  and that is only seen by letting it try. What it says would come too late, and in its own words. The proof can come later, as for any theorem:
  the kernel takes one declaration after the other, so this would wait for every proof above. -/
  canBeStated (_ : Expr) : CommandElabM Bool := do
    let saved ← get
    modify ({ · with messages := {} })
    try
      withReader ({ · with snap? := none }) do
        elabCommand (← `(command| theorem $(mkIdent `distill_trial):ident $binders* : $claim := sorry))
      return !(← get).messages.hasErrors
    catch _ => return false
    finally set saved

/-- Lower statement lines for a theorem, lemma or example, which must have a conclusion. -/
private def lowerStatementLines (lines : Array Syntax) :
    CommandElabM (Array (TSyntax `Lean.Parser.Term.bracketedBinder) × TSyntax `term) := do
  let (setting, some conclusion) ← formOfLines lines
    | throwError "this statement has no conclusion, such as `Then P.`"
  let saved ← get
  -- As they are written, and with "on A" instead of "on a set A"
  let withFunctions := setsWithFunctions (lines ++ setting.map (·.line))
  let makesSense? (asTypes : Array Name) (areSetsOfOneType := false) : CommandElabM (Option Expr) := do
      try
        let (binders, some concl) ← lowerForm setting conclusion (asTypes := asTypes) (areSetsOfOneType := areSetsOfOneType) | unreachable!
        let type ← typeOfBinders binders concl
        return if type.hasExprMVar || (← get).messages.hasErrors && !saved.messages.hasErrors then none else some type
      catch _ => return none
      finally set saved
  -- "There are sets A and B such that A ≠ B" is not true for sets of elements of any type, since a type can be empty. And "if for all sets A, P" does
  -- not suppose `P` for the sets of one type only. So nothing is taken for granted here.
  if isAboutEveryOpenType (← getEnv) conclusion (inside := true) then
    if (← makesSense? #[]).isNone then if let some type ← makesSense? #[] (areSetsOfOneType := true) then
      if isForEveryType type then
        let (binders, some concl) ← lowerForm setting conclusion (areSetsOfOneType := true) | unreachable!
        return (binders, ← checkFits binders concl saved.messages)
      throwErrorAt conclusion "this does not say what the sets in it are sets of. Say it, as in 'a set A of integers'"
  unless withFunctions.isEmpty do
    if (← makesSense? #[]).isNone then
      if (← makesSense? withFunctions).any isAboutTypes then
        throwErrorAt conclusion "for sets that functions go from or to, it cannot be said yet whether they are the same set"
      -- If neither makes sense, then what is wrong is said about this one, since a function goes from a type to a type.
      let (binders, some concl) ← lowerForm setting conclusion (asTypes := withFunctions) | unreachable!
      let claim ← checkFits binders concl saved.messages
      let messages ← (← get).messages.toList.mapM fun m => do
        let text ← m.data.toString
        let isOfLean := ["ype mismatch", "failed to synthesize"].any fun s => (text.splitOn s).length > 1
        return if m.severity == .error && isOfLean then
          { m with data := "this cannot be read yet. A set that functions go from or to can be used for its elements and for its subsets so far" } else m
      modify ({ · with messages := messages.foldl (·.add ·) {} })
      return (binders, claim)
  let (binders, some concl) ← lowerForm setting conclusion | unreachable!
  return (binders, ← checkFits binders concl saved.messages)

def mkRpcSpan? (fm : FileMap) (startStx endStx : Syntax) : Option RpcSpan := do
  let s ← startStx.getPos? (canonicalOnly := true)
  let e ← endStx.getTailPos? (canonicalOnly := true)
  let (sp, ep) := (editorPosition fm s, editorPosition fm e)
  return {
    startLine := sp.line - 1
    startChar := sp.column
    endLine := ep.line - 1
    endChar := ep.column
  }

/-- The names that are introduced, and those that were mentioned -/
private partial def namesInSteps (stx : Syntax) (found : Array Name × Array Name) : Array Name × Array Name := Id.run do
  let (names, mentioned) := found
  if stx.isIdent then return (names, mentioned.push stx.getId.eraseMacroScopes.getRoot)
  let kind := stx.getKind
  let isStep := (`Lean.Parser.Tactic).isPrefixOf kind && ![``Lean.Parser.Tactic.tacticSeq, ``Lean.Parser.Tactic.tacticSeq1Indented, ``Lean.Parser.Tactic.tacticSeqBracketed].contains kind
  if !isStep then
    let parts := if kind == choiceKind then stx.getArgs.extract 0 1 else stx.getArgs
    return parts.foldl (init := found) fun found part => namesInSteps part found
  let mut new := #[]
  let mut all := #[]
  for part in stx.topDown (firstChoiceOnly := true) do
    if part.isIdent then all := all.push part.getId.eraseMacroScopes.getRoot
    if [``Lean.Parser.Term.letId, ``Lean.Parser.Tactic.intro, ``Lean.Parser.Tactic.rcasesPat.one].contains part.getKind then
      for x in part.topDown do if x.isIdent then new := new.push x.getId.eraseMacroScopes
  let isOurs (x : Name) := mentioned.contains x || (all.filter (· == x)).size > (new.filter (· == x)).size
  return (names ++ new.filter (!isOurs ·), mentioned ++ all)

/-- What steps in Lean introduce: `have h1`, `intro h1`, `obtain ⟨h1, h2⟩`. If something mentions the name before, or in the same step as in
`have h1 := h1.1`, it is one that we have given, and stays ours. -/
private def namesInLean (stx : Syntax) : Array Name := (namesInSteps stx (#[], #[])).1

/-- Run what reads English, so that what Lean says about it is in words for its author. A body in Lean is for somebody who knows Lean. -/
def forAuthor (act : CommandElabM Unit) : CommandElabM Unit := do
  if (← getRef).getArgs.any fun s => (s.getArgs.push s).any (· matches .atom _ ":=" | .atom _ " := ") then return ← act
  let before := (← get).messages
  modify ({ · with messages := {} })
  let error? ← try act; pure none catch e => pure (some e)
  if let some e := error? then logException e
  let said ← messagesForAuthor (← get).messages
  modify ({ · with messages := before ++ said })
  if error?.isSome then throwAbortCommand

private partial def namesWritten : Syntax → Array Name
  | .ident _ _ x _ => #[x.eraseMacroScopes]
  | s => s.getArgs.flatMap namesWritten

/-- Read a statement as on paper: `ak` is a product if `a` and `k` are numbers. -/
def onPaper (act : CommandElabM α) : CommandElabM α := do
  let ref ← getRef
  let statement := statementOf ref
  -- What comes from `variable` has been named by the author, too.
  let given := namesGiven ref ++ (← getScope).varDecls.flatMap fun b => namesWritten b
  -- "Let x be an element of α" says that `α` is what the sets are made of. In `f : α → β` it is a set of the author's.
  let rec isWritten (x : Name) : Syntax → Bool
    | .ident _ _ y _ => y.eraseMacroScopes == x
    | .node info kind args =>
      let isElement := kind == ``dcNoun && ((wordsOf (.node info kind args)).startsWith "element")
      !isElement && args.any (isWritten x)
    | _ => false
  let known : Around := {
    isOnPaper := true
    given
    introduced := (inPhrases statement ++ given ++ ownLetters.filter (isWritten · statement)).toList.eraseDups.toArray
    propositions := (claimedLetters statement).toList.eraseDups.toArray
    namedInLean := namesInLean ref }
  withScope (fun sc => { sc with opts := Around.set sc.opts fun _ => known }) act
where
  /-- Without the proof, which can suppose something else. -/
  statementOf (stx : Syntax) : Syntax := match stx.getArgs.findIdx? (· matches .atom _ "proof" | .atom _ "proof ") with
    | some i => mkNullNode (stx.getArgs.extract 0 i)
    | none => stx
  /-- All names in phrases such as "an integer n" -/
  inPhrases (stx : Syntax) : Array Name := Id.run do
    let mut names := #[]
    for part in stx.topDown do if part.isOfKind dnpDescribed then names := names ++ namesOf part
    return names
  /-- The names after "Let", and not those in "for all n" -/
  namesGiven (stx : Syntax) : Array Name := Id.run do
    let mut names := #[]
    for line in stx.topDown (firstChoiceOnly := true) do
      if line.isOfKind ``dsLet then names := names ++ namesOf (mainPhrase line[1])
      else if line.isOfKind ``lpObjects then names := names ++ namesOf (mainPhrase line[0])
      else if line.isOfKind ``lpBe then names := names ++ (extractVarList line[0]).map (·.getId)
      else if line.isOfKind ``dsLetBe then
        names := names ++ (extractVarList line[1] ++ line[5].getArgs.flatMap fun next => next.getArgs.flatMap extractVarList).map (·.getId)
      else if line.isOfKind ``dsLetWithKind || line.isOfKind ``dsLetEach then
        names := names ++ (line.getArgs.filter fun part => (mainPhrase part).isOfKind dnpDescribed).flatMap (namesOf <| mainPhrase ·)
    return names

/-! ## What an English declaration has of Lean -/

/-- What was written before `distill`: nothing, usually. -/
structure Preface where
  /-- Where the declaration starts. -/
  start? : Option Syntax := none
  modifiers : WrittenModifiers := {}
  /-- The same for the declaration that this becomes. -/
  written : TSyntax ``Lean.Parser.Command.declModifiers :=
    ⟨mkNode ``Lean.Parser.Command.declModifiers (Array.replicate 7 mkNullNode)⟩
  /-- From `distill_signature`. -/
  name? : Option Name := none
  binders : Array (TSyntax `Lean.Parser.Term.bracketedBinder) := #[]
  /-- From `distill_operations`: the class, the names of the operations, and those of their instances. -/
  operations? : Option (Ident × Array Ident × Array Ident) := none

def Preface.read (stx : Syntax) : Preface := Id.run do
  let text (s : Syntax) := ((s.unsetTrailing.reprint).getD "").trimAscii.toString
  let first := stx[0]
  let isDoc := first[0].isOfKind ``Lean.Parser.Command.docComment || first.isOfKind ``Lean.Parser.Command.docComment
  let parts := if first.isOfKind ``Lean.Parser.Command.docComment || first.isOfKind ``Lean.Parser.Term.attributes then #[first] else first.getArgs
  let doc? := if isDoc then parts[0]? else none
  let attributes? := (parts.map fun p => if p.isOfKind nullKind then p[0] else p).find? (·.isOfKind ``Lean.Parser.Term.attributes)
  let instances := (attributes?.map (·[1].getSepArgs)).getD #[]
  let isSignature (a : Syntax) := (a.find? fun s => s.isOfKind ``distillSignature || s.isOfKind ``distillOperations).isSome
  let operations? := instances.findSome? (·.find? (·.isOfKind ``distillOperations))
  let others := instances.filter (!isSignature ·)
  let signature? := instances.findSome? (·.find? (·.isOfKind ``distillSignature))
  let keywords := #[stx[1], stx[2], stx[3]]
  let attributes := if others.isEmpty then mkNullNode else
    mkNullNode #[attributes?.get!.setArg 1 (Syntax.mkSep others (mkAtom ", "))]
  return {
    start? := some stx
    modifiers := { doc? := doc?.map text, attributes := others.map text, keywords := (keywords.map text).filter (!·.isEmpty) }
    written := ⟨mkNode ``Lean.Parser.Command.declModifiers
      (#[mkNullNode doc?.toArray, attributes] ++ keywords ++ #[mkNullNode, mkNullNode])⟩
    name? := signature?.bind fun s => (s[1].getArgs[0]?).map (·.getId.eraseMacroScopes)
    binders := (signature?.map (·[2].getArgs.map (⟨·⟩))).getD #[]
    operations? := operations?.map fun s =>
      let names (i : Nat) : Array Ident := ((s[2].getArgs[i]?).map (·[1].getArgs.map (⟨·⟩))).getD #[]
      (⟨s[1]⟩, names 0, names 1) }

private abbrev Binder' := TSyntax `Lean.Parser.Term.bracketedBinder

/-- One argument of a declaration, as it is written in Lean. -/
private structure Argument where
  name? : Option Ident := none
  info : BinderInfo := .default
  type? : Option Term := none
  /-- `:= 0` or `:= by simp` -/
  default? : Option Syntax := none
  /-- As it was written, if this is not something with a name and a type. -/
  written : Binder' := default
  deriving Inhabited

private def Argument.ofBinder (b : Binder') : Array Argument :=
  let stx := b.raw
  let named (names : Syntax) (info : BinderInfo) (type : Syntax) (default? : Option Syntax := none) :=
    names.getArgs.map fun x =>
      { name? := if x.isIdent then some ⟨x⟩ else none, info, type? := if type.isNone then none else some ⟨type[1]⟩, default?, written := b }
  match stx.getKind with
  | ``Lean.Parser.Term.explicitBinder => named stx[1] .default stx[2] stx[3].getOptional?
  | ``Lean.Parser.Term.implicitBinder => named stx[1] .implicit stx[2]
  | ``Lean.Parser.Term.strictImplicitBinder => named stx[1] .strictImplicit stx[2]
  | ``Lean.Parser.Term.instBinder =>
    #[{ name? := if stx[1].isNone then none else some ⟨stx[1][0]⟩, info := .instImplicit, type? := some ⟨stx[2]⟩, written := b }]
  | _ => #[{ written := b }]

private def Argument.binder (a : Argument) : CommandElabM Binder' := do
  let (some x, some type) := (a.name?, a.type?) | return a.written
  match a.info, a.default? with
  | .implicit, _ => `(bracketedBinder| {$x : $type})
  | .strictImplicit, _ => `(bracketedBinder| ⦃$x : $type⦄)
  | .instImplicit, _ => `(bracketedBinder| [$x : $type])
  | .default, none => `(bracketedBinder| ($x : $type))
  | .default, some value =>
    let b ← `(bracketedBinder| ($x : $type))
    return ⟨b.raw.setArg 3 (mkNullNode #[value])⟩

/-- The variables and the claim of a statement, as the author's Lean has them: with its names, in its order, and each given
in the same way. What the statement does not have any more is left out, and what is new comes after what was before it. -/
def Preface.sign (p : Preface) (binders : Array Binder') (claim : Term) : CommandElabM (Array Binder' × Term) := do
  if p.binders.isEmpty then return (binders, claim)
  let wanted := p.binders.flatMap Argument.ofBinder
  let parts := binders.flatMap Argument.ofBinder
  let one : Array Binder' ← parts.mapM (·.binder)
  -- For each of `parts`, the one of `wanted` that it is, and which of `parts` it mentions. Then the ones of `wanted` that
  -- Lean adds by itself, and those that are several of `parts` in one: "Suppose that P and Q" for `(h : P ∧ Q)`.
  let some (found, uses, added, joined, isType) ← runTermElabM fun _ => Term.withoutModifyingElabMetaStateWithInfo do
    try Term.withAutoBoundImplicit <| Term.elabBinders (one.map (·.raw)) fun xs => do
      Term.synthesizeSyntheticMVarsNoPostponing
      if xs.size != parts.size then return none
      let isOf (w : Argument) (v : Expr) : TermElabM Bool := do
        let d ← v.fvarId!.getDecl
        let isType := (← instantiateMVars d.type).isSort && !(← instantiateMVars d.type).isProp
        unless isType || (← isProof v) || w.info == .instImplicit do return false
        let some type := w.type? | return false
        try
          let type ← Term.withoutErrToSorry (Term.elabType type)
          Term.synthesizeSyntheticMVarsNoPostponing
          let type ← instantiateMVars type
          if isType then return type.isSort && !type.isProp
          withReducible <| isDefEq d.type type
        catch _ => return false
      let mut found : Array (Option Nat) := parts.map fun _ => none
      let mut added : Array Nat := #[]
      let mut joined : Array (Nat × List Nat) := #[]
      -- An object is the one with its name. What has another name now is found by what it is.
      for h : i in [0:wanted.size] do
        let some x := wanted[i].name? | continue
        if let some k ← xs.findIdxM? fun v => return (← v.fvarId!.getUserName) == x.getId && !(← isProof v) then
          found := found.set! k (some i)
      for h : i in [0:wanted.size] do
        let w := wanted[i]
        if found.contains (some i) then continue
        let isFree (k : Nat) := (found[k]?.bind id).isNone
        if let some k ← (Array.range xs.size).findM? fun k => pure (isFree k) <&&> isOf w xs[k]! then
          found := found.set! k (some i)
        else if let some ks@(_ :: _ :: _) ← partsIn xs found w then
          joined := joined.push (i, ks)
          for k in ks do found := found.set! k (some i)
        else if let some x := w.name? then
          -- A type that the statement mentions without introducing it.
          let isAdded := (← getLCtx).any fun d => !d.isImplementationDetail && d.userName == x.getId && !xs.contains d.toExpr
          if isAdded && w.info != .instImplicit then added := added.push i
      let uses ← xs.mapM fun x => do
        let type ← instantiateMVars (← inferType x)
        return (Array.range xs.size).filter fun k => type.containsFVar xs[k]!.fvarId!
      let isType ← xs.mapM fun x => return (← instantiateMVars (← inferType x)).isSort
      return some (found, uses, added, joined, isType)
    catch _ => return none
    | return (binders, claim)
  let renamed (s : Syntax) : Syntax := Id.run <| s.replaceM fun part => return do
    guard part.isIdent
    let k ← parts.findIdx? (·.name?.any (·.getId == part.getId))
    let new ← (wanted[(← (← found[k]?))]?).bind (·.name?)
    guard (new.getId != part.getId)
    return mkIdentFrom part new.getId
  let signed ← parts.mapIdxM fun k a => do
    if let some (i, _) := joined.find? (·.2.head? == some k) then return wanted[i]!
    let a := { a with type? := a.type?.map (⟨renamed ·⟩) }
    let some w := (found[k]?.bind id).bind (wanted[·]?) | return a
    -- "Let A be a set" does not say how large the type of its elements can be.
    let type? := if isType[k]! then w.type? <|> a.type? else a.type?
    return { a with name? := w.name? <|> a.name?, type?, info := w.info, default? := w.default? }
  -- The place of each: that of the wanted one, or right after what is before it in the statement.
  let mut place : Array Nat := #[]
  for f in found do place := place.push (match f with | some i => 2 * i | none => (place.back?.getD 0) ||| 1)
  -- Nothing can come before what it mentions.
  let mut ordered : Array Binder' := #[]
  let isRest (k : Nat) := joined.any (·.2.tail.contains k)
  let mut left := ((Array.range parts.size).filter (!isRest ·)).toList.mergeSort fun j k => place[j]! < place[k]! || (place[j]! == place[k]! && j ≤ k)
  let mut done : Array Nat := #[]
  let mut waiting := added.toList
  while !left.isEmpty do
    let some k := left.find? fun k => uses[k]!.all fun j => isRest j || done.contains j | return (binders, claim)
    while !waiting.isEmpty && 2 * waiting.head! ≤ place[k]! do
      ordered := ordered.push (← wanted[waiting.head!]!.binder)
      waiting := waiting.tail
    ordered := ordered.push (← signed[k]!.binder)
    done := done.push k
    left := left.erase k
  for i in waiting do ordered := ordered.push (← wanted[i]!.binder)
  return (ordered, ⟨renamed claim⟩)
where
  /-- The assumptions that say together what `w` says. -/
  partsIn (xs : Array Expr) (found : Array (Option Nat)) (w : Argument) : TermElabM (Option (List Nat)) := do
    let some type := w.type? | return none
    try
      let type ← Term.withoutErrToSorry (Term.elabType type)
      Term.synthesizeSyntheticMVarsNoPostponing
      let conjuncts (e : Expr) : List Expr := conjunctsOf e |>.toList
      let mut ks := []
      for p in conjuncts (← instantiateMVars type) do
        let some k ← (List.range xs.size).findM? fun k => do
            if ks.contains k || (found[k]?.bind id).isSome || !(← isProof xs[k]!) then return false
            withReducible <| isDefEq p (← inferType xs[k]!)
          | return none
        ks := ks ++ [k]
      return some ks
    catch _ => return none

/-- The variables and the claim of a statement with what is written above it. -/
private def signedStatement (preface : Preface) (lines : Array Syntax) :
    CommandElabM (Array Binder' × Term) := do
  let (binders, claim) ← lowerStatementLines lines
  preface.sign binders claim

/-- What the command `stx` states, which is a theorem, a lemma or an example in English. It must have `modifiers`. -/
def typeOfStatement (modifiers : WrittenModifiers) (stx : Syntax) : CommandElabM Expr := do
  let (preface, inner) := if stx.isOfKind ``distillModified then (Preface.read stx, stx[stx.getNumArgs - 1]) else ({}, stx)
  unless preface.modifiers.isSame modifiers do throwErrorAt stx "it has other attributes"
  let lines ← match inner.getKind with
    | ``distillTheoremCmd | ``distillLemmaCmd => pure inner[3]
    | ``distillExampleCmd => pure inner[2]
    | _ => throwUnsupportedSyntax
  let (binders, claim) ← signedStatement preface lines.getArgs
  let type ← typeOfBinders binders claim
  if let some message ← liftTermElabM (twoMeanings? type) then throwErrorAt stx message
  return type

/-- Build a `Lean.Parser.Term.byTactic` node carrying `proofKw`'s source info so downstream
extraction and incremental tactic snapshots see the exact `proof` keyword position. -/
private def mkByTerm (proofKw tacticSeqStx : Syntax) : TSyntax `term :=
  let byAtom := Syntax.atom proofKw.getHeadInfo "by"
  ⟨Syntax.node proofKw.getHeadInfo ``Lean.Parser.Term.byTactic #[byAtom, tacticSeqStx]⟩

/-- Forward Lean's command snapshot bundle (`Command.Context.snap?`) through a synthesized
declaration command so `elabDeclaration` and `MutualDef.mkTacTask` preserve tactic-level
incremental snapshot reuse inside `distill theorem` / `distill lemma` / `distill example`. -/
private def elabExpandedIncremental (declTag : Name) (cmd : Syntax) : CommandElabM Unit := do
  if let some snap := (← read).snap? then
    let nextMacroScope := (← get).nextMacroScope
    let hasTraces := (← getTraceState).traces.size > 0
    let oldSnap? := do
      let oldSnap ← snap.old?
      let oldSnap ← oldSnap.val.get.toTyped? Command.MacroExpandedSnapshot
      guard <| oldSnap.macroDecl == declTag && oldSnap.newNextMacroScope == nextMacroScope
      guard <| !oldSnap.hasTraces && !hasTraces
      return oldSnap
    if snap.old?.isSome && oldSnap?.isNone then
      snap.old?.forM (·.val.cancelRec)
    let cmdPromise ← IO.Promise.new
    let cancelTk? := (← read).cancelTk?
    snap.new.resolve <| .ofTyped {
      diagnostics := .empty
      macroDecl := declTag
      newStx := cmd
      newNextMacroScope := nextMacroScope
      hasTraces
      next := #[{ stx? := some cmd, task := cmdPromise.resultD default, cancelTk? }]
      : Command.MacroExpandedSnapshot
    }
    withReader ({ · with snap? := some {
      new := cmdPromise
      old? := do
        let old ← oldSnap?
        return { stx := old.newStx, val := (← old.next[0]?) }
    } }) do
      elabCommand cmd
      cmdPromise.resolve default
  else
    elabCommand cmd

/-- An unused hypothesis or variable in an English statement is not a mistake, and the linter's
advice to rename it to `_x` means nothing in prose. -/
@[unused_variables_ignore_fn]
def ignoreUnusedInEnglish : Lean.Linter.IgnoreFunction := fun _ stack _ =>
  stack.any fun (s, _) =>
    s.isOfKind ``distillTheoremCmd || s.isOfKind ``distillLemmaCmd ||
      s.isOfKind ``distillExampleCmd || s.isOfKind ``distillDefCmd || s.isOfKind ``distillWordsCmd ||
      s.isOfKind ``distillInstanceCmd || s.isOfKind `Distill.English.distillTextbook

/-- Elaborate a lowered declaration whose English proof warns about unfinished work on the step
where it happens, dropping Lean's extra "declaration uses `sorry`" on the header. A literal Lean
`sorry` in the `body` has no such step warning, so Lean's own is kept for it. -/
private def elabEnglishProofDecl (declTag : Name) (cmd body : Syntax) (isPlain : Bool) : CommandElabM Unit := do
  let hasLeanSorry := (body.find? fun s =>
    s.isOfKind ``Lean.Parser.Term.sorry || s.isOfKind ``Lean.Parser.Tactic.tacticSorry).isSome
  let above := aboveKey (← getEnv) (← getFileName) (← getFileMap).source ((← getRef).getPos?.getD 0)
  -- An attribute can depend on the proof.
  if isPlain then liftCoreM (addProof body)
  withScope (fun sc => { sc with opts := distill.above.set (warn.sorry.set sc.opts hasLeanSorry) above }) do
    elabExpandedIncremental declTag cmd

/-- The tag of the warning that a statement does not say which numbers it is about. -/
def unsaidNumbersTag : Name := `distill.unsaidNumbers

/-- What a theorem is about, and the types of that. -/
private def objectsOf : Expr → List (Name × Expr)
  | .forallE x t b _ => (x, t) :: objectsOf b
  | _ => []

/-- The names that have no type. A sentence can have several readings, and a name that has a type in one of them has
been given one. -/
private def untypedNames (stx : Syntax) : Array Name :=
  let names := introducedNames stx
  names.foldl (init := #[]) fun out (x, _) =>
    if out.contains x || names.any (fun (y, isBare) => y == x && !isBare) then out else out.push x

/-- What Lean may have chosen a kind of number for, if the statement makes no sense with `SomeNumber`: something in
it only exists for the numbers that Lean took. Nothing is known then except that nobody said what these are. -/
private def withoutType (binders : Array (TSyntax `Lean.Parser.Term.bracketedBinder)) (claim : Term) (type : Expr) :
    Unsaid := Id.run do
  let isWritten (x : Name) := binders.any fun b => (b.raw.find? fun | .ident _ _ y _ => y.eraseMacroScopes == x | _ => false).isSome
  let isGuessed (t : Expr) := guessedNumbers.any fun (n, _) => t.isConstOf n
  let bare := untypedNames claim
  let mut bound := #[]
  for x in bare do
    let isExists := (type.find? fun e => e.isAppOfArity ``Exists 2 && (e.appArg! matches .lam ..) &&
      e.appArg!.bindingName!.eraseMacroScopes == x).isSome
    let some b := type.find? fun e => e.isBinding && e.bindingName!.eraseMacroScopes == x | continue
    if isGuessed b.bindingDomain! then bound := bound.push (x, isExists)
  -- What nobody introduced, Lean adds by itself, as something that need not be said.
  let rec added : Expr → Array Name
    | .forallE x t b i => (if i.isImplicit && isGuessed t && !x.hasMacroScopes && !isWritten x then #[x] else #[]) ++ added b
    | _ => #[]
  return { free := added type, bound }

/-- Read a statement again with `SomeNumber` wherever Lean would choose a kind of number by itself. The objects
that have this type then are the ones that nothing in the statement determines, whatever is said of others. -/
private partial def unsaidNumbers (binders : Array (TSyntax `Lean.Parser.Term.bracketedBinder)) (claim : Term) :
    TermElabM Unsaid := withSomeNumber <| Term.withoutModifyingElabMetaStateWithInfo do
  let messages ← Core.getMessageLog
  try
    Term.withoutErrToSorry <| Term.withAutoBoundImplicit <| Term.elabBinders binders fun _ => do
      let claim ← Term.elabType claim
      Term.synthesizeSyntheticMVarsNoPostponing
      let mut found : Unsaid := {}
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        let type ← instantiateMVars d.type
        if ← isProof d.toExpr then found := found.inside type
        else if type.isConstOf ``SomeNumber then found := { found with free := found.free.push d.userName }
        else if kindsOfNumbers.any type.isConstOf then found := { found with said := found.said.push d.userName.eraseMacroScopes }
        else if hasSomeNumber type then found := { found with about := found.about.push d.userName }
      return found.inside (← instantiateMVars claim)
  finally
    Core.setMessageLog messages

/-- "Suppose 2 * n = 3. Then n is even": only the claim makes `n` an integer, and what it claims would be false for other numbers. What a statement is
about has to be known from what comes before the claim. So it is read once more without the claim, and what is unsaid then is asked for. -/
private def askForNumbersOfClaim (statement : Syntax) (binders : Array (TSyntax `Lean.Parser.Term.bracketedBinder)) (type : Expr) : TermElabM Unit := do
  let some line := statement.getArgs.back? | return
  let claim := if line.isOfKind ``dsThen then line[1] else if line.isOfKind ``dsClaim then line[0] else if line.isOfKind ``dsThenBelow then line[2] else .missing
  if claim.isMissing then return
  -- What is wrong with the statement has been said.
  let messages ← Core.getMessageLog
  if messages.hasErrors then return
  let read (claim : Syntax) : TermElabM Unsaid := do
    try
      let term ← Term.withoutModifyingElabMetaStateWithInfo <| Term.withAutoBoundImplicit <| Term.elabBinders binders fun _ => distillPropToTerm claim
      unsaidNumbers binders term
    catch _ => return {}
    finally Core.setMessageLog messages
  let mut asked : Array Name := #[]
  let mut said : Array Name := #[]
  for given in withoutClaims claim do
    let unsaid ← read given
    asked := asked ++ unsaid.free ++ unsaid.bound.map (·.1)
    said := said ++ unsaid.said
  -- "For every x there is an integer k with x = k": nothing is supposed of `x`.
  -- Only names that the author wrote are asked about: "a unique integer x" also makes one of Distill's own.
  let isWritten (x : Name) := (claim.find? fun | .ident _ _ y _ => y.eraseMacroScopes == x | _ => false).isSome
  let (others, open_) := withoutKinds (← getEnv) claim
  if !others.isEmpty then
    let unsaid ← read open_
    -- That there is a number `y` is all the more true if it is an integer, unless something says "no" or "not" before it.
    let canBeNegated := (claim.find? fun s => Claim.of s matches .not .. | .thereIs .none ..).isSome
    let bound := unsaid.bound.filter fun (_, isExists) => !isExists || canBeNegated
    asked := asked ++ (unsaid.free ++ bound.map (·.1)).filter fun x =>
      !(others ++ said).contains x.eraseMacroScopes && isWritten x.eraseMacroScopes
  let some x := asked[0]? | return
  let some t := (type.find? fun e => e.isBinding && e.bindingName!.eraseMacroScopes == x.eraseMacroScopes).map (·.bindingDomain!) | return
  let kind := ([(``Int, "an integer"), (``Nat, "a natural number"), (``Rat, "a rational number")].lookup (t.constName?.getD .anonymous)).getD "a number of this kind"
  let place := (statement.find? fun | .ident _ _ y _ => y.eraseMacroScopes == x.eraseMacroScopes | _ => false).getD line
  pushInfoLeaf (.ofCustomInfo { stx := place, value := Dynamic.mk CitationWarning.mk })
  logWarningAt place <| .tagged unsaidNumbersTag m!"Only the claim makes '{x.eraseMacroScopes}' {kind}, and for other numbers it could be false. \
    Say it before, as in \"Let {x.eraseMacroScopes} be {kind}.\""

/-- In the claim, this is what a definition defines. -/
def definedName : Name := `«what is defined»

/-- "If a + b > 10, then a > 5 or b > 5" does not say which numbers it is about. Lean takes natural numbers, and
the author has to know that, because it can be another theorem than the one that was meant. -/
def askForNumbers (statement : Syntax) (binders : Array (TSyntax `Lean.Parser.Term.bracketedBinder))
    (claim : Term) (type : Expr) : TermElabM Unit := do
  let some first := statement.getArgs[0]? | return
  -- A name that nobody has introduced can stand for anything. `elabUsualNumbers` gives `ℤ` its meaning, and this is for the case that something gets by it.
  let isSymbol (x : Name) := ["ℕ", "ℤ", "ℚ", "ℝ", "ℂ"].contains x.toString
  if let some x := objectsOf type |>.find? fun (x, _) => isSymbol x then
    logWarningAt first m!"'{x.1}' has no meaning in this file, so this is about anything of that name. Say which \
      numbers in words, or add a line such as{indentD m!"notation \"ℤ\" => Int"}"
    pushInfoLeaf (.ofCustomInfo { stx := first, value := Dynamic.mk CitationWarning.mk })
  if !hasGuessable type then return ← askForNumbersOfClaim statement binders type
  let unsaid ← try unsaidNumbers binders claim catch _ => pure (withoutType binders claim type)
  if unsaid.isEmpty then return ← askForNumbersOfClaim statement binders type
  if ← ((binders.map (·.raw)).push claim.raw).anyM (checkKindSaidLater · (unsaid.free ++ unsaid.bound.map (·.1))) then return
  -- The sentence that first mentions one of them.
  let asked := unsaid.free ++ unsaid.bound.map (·.1) ++ unsaid.about
  let mentions (stx : Syntax) := (stx.find? fun | .ident _ _ x _ => asked.contains x.eraseMacroScopes | _ => false).isSome
  let first := (statement.getArgs.find? mentions).getD first
  -- What is proved can be another theorem, so it is not verified before the author has said it.
  pushInfoLeaf (.ofCustomInfo { stx := first, value := Dynamic.mk CitationWarning.mk })
  let list (names : Array Name) : String := match names.toList.map toString with
    | [] => ""
    | [x] => x
    | xs => s!"{", ".intercalate xs.dropLast} and {xs.getLast!}"
  let taken := (guessedNumbers.find? fun (n, _) => (type.find? fun e =>
    e.isBinding && asked.contains e.bindingName!.eraseMacroScopes && (e.bindingDomain!.find? (·.isConstOf n)).isSome).isSome).elim
      "natural numbers" (·.2)
  let unsaid : Unsaid := { unsaid with bound := unsaid.bound.filter (·.1 != definedName), about := unsaid.about.filter (· != definedName) }
  if unsaid.isEmpty then
    logWarningAt first <| .tagged unsaidNumbersTag m!"Nothing says what kind of numbers these are, so Distill takes {taken}. Say it for one of them, as in '(2 : ℕ)' or '(2 : ℤ)'"
    return
  let names := unsaid.free ++ unsaid.bound.map (·.1)
  if names.isEmpty then
    logWarningAt first <| .tagged unsaidNumbersTag m!"Nothing says what kind of numbers {list unsaid.about} \
      {if unsaid.about.size == 1 then "is" else "are"} about, so Distill takes {taken}. Say it, as in \
      \"Let {unsaid.about[0]!} be a set of integers.\""
    return
  let isGiven := unsaid.bound.isEmpty
  let (one, many) := if taken == "floating-point numbers" then ("a rational number", "rational numbers") else ("an integer", "integers")
  let advice := if isGiven then s!"Let {list names} be {if names.size == 1 then one else many}."
    else match unsaid.bound[0]! with
      | (x, true) => s!"there is {one} {x}"
      | (x, false) => s!"for every {(one.splitOn " ").tail |> " ".intercalate} {x}"
  logWarningAt first <| .tagged unsaidNumbersTag m!"Nothing says what kind of number {list names} \
    {if names.size == 1 then "is" else "are"}, so Distill takes {taken}. Say it, as in \"{advice}\""
  unless isGiven do return
  let line := (first.reprint.getD "").trimAscii.toString
  for (one, many) in [("a natural number", "natural numbers"), ("an integer", "integers"), ("a rational number", "rational numbers")] do
    let say := s!"Let {list names} be {if names.size == 1 then one else many}."
    offerReading first s!"{say}\n  {line}" say

/-- A name of the statement that a quantifier inside of it takes for something else. In what Lean understood, `n` is
one thing, so whatever read the sentences cannot hide here that it took the author's `k` for another one. -/
partial def takenTwice? (known : List Name) (isWritten : Name → Bool) : Expr → Option Name
  | .forallE x t b i => again x t i <|> takenTwice? known isWritten t <|> takenTwice? (x :: known) isWritten b
  -- A set such as `{x | x > 0}` says itself what its `x` is.
  | .lam x t b _ => takenTwice? known isWritten t <|> takenTwice? (x :: known) isWritten b
  | .app f a => (if let .lam x t _ i := a then if f.isAppOf ``Exists then again x t i else none else none) <|>
      takenTwice? known isWritten f <|> takenTwice? known isWritten a
  | .letE x t v b _ => takenTwice? known isWritten t <|> takenTwice? known isWritten v <|> takenTwice? (x :: known) isWritten b
  | .mdata _ e | .proj _ _ e => takenTwice? known isWritten e
  | _ => none
where
  again (x : Name) (_ : Expr) (i : BinderInfo) : Option Name :=
    if i.isInstImplicit || x.hasMacroScopes || !known.contains x || !isWritten x then none else some x

/-- For a subset `A` of a set `X`, a reader can take `Aᶜ` for what is in `X` and not in `A`. It is everything that is not in `A`. -/
private def warnOfComplement (statement : Syntax) (type : Expr) : CommandElabM Unit := do
  let found? ← liftTermElabM <| forallTelescope type fun xs claim => do
    let facts ← xs.mapM (inferType ·)
    facts.findSomeM? fun fact => do
      unless fact.isAppOfArity ``HasSubset.Subset 4 do return none
      let (a, x) := (fact.appFn!.appArg!, fact.appArg!)
      unless a.isFVar && x.isFVar do return none
      let hasComplementOf (s : Expr) := (facts.push claim).any fun e => (e.find? fun e => e.isAppOfArity `Distill.Compl 2 && e.appArg! == s).isSome
      -- "If A ⊆ B, then Bᶜ ⊆ Aᶜ" is not about what is in `B`.
      unless hasComplementOf a && !hasComplementOf x do return none
      return some (← a.fvarId!.getUserName, ← x.fvarId!.getUserName)
  if let some (a, x) := found? then
    logWarningAt statement m!"'{a}ᶜ' is everything that is not in '{a}', and not only what is in '{x}'. Write '{x} \\ {a}' for that"

/-- What Lean understood has to be what a reader understands. The names in the sentences are the only thing that both
have, so each of them has to stand for one thing. -/
def checkNames (statement : Syntax) (type : Expr) : CommandElabM Unit := do
  warnOfComplement statement type
  let mentions (x : Name) (stx : Syntax) := (stx.find? fun | .ident _ _ y _ => y.eraseMacroScopes == x | _ => false).isSome
  -- In "Every nonempty set is nonempty", both letters are Distill's.
  let some x := takenTwice? [] (mentions · statement) type | return
  -- The last sentence with this name is the one that takes it again.
  let place := (statement.getArgs.reverse.find? (mentions x)).getD statement
  logErrorAt place m!"'{x}' stands for two things in this statement. Give one of them another name"

/-- The same for the symbols -/
def checkSymbols (statement : Syntax) (type : Expr) : CommandElabM Unit := do
  if isAboutTypes type && (tokensOf statement).any (["set", "sets", "ℕ", "ℤ", "ℚ"].contains ·) then
    logErrorAt ((statement.getArgs.reverse.find? (·.getPos?.isSome)).getD statement) (if (tokensOf statement).any ["set", "sets"].contains
      then m!"for sets that functions go from or to, it cannot be said yet whether they are the same set"
      else "these are all numbers of a kind, and it cannot be said yet whether they are the same as something else")
  if let some message ← liftTermElabM (twoMeanings? type) then
    logErrorAt (statement.getArgs.back?.getD statement) message

/-- "There is a set B such that for all sets C, C ⊆ B" is true here, since all of these are sets of elements of one type. In set theory there is no such
`B`, so a reader should know. If the author says what they are sets of, it is no question. -/
def noteOneKindOfSets (statement : Syntax) (type : Expr) : CommandElabM Unit := do
  let isOpen (t : Expr) : Bool := t.isAppOfArity `Distill.Set 1 && t.appArg!.isBVar
  let isSaid := (type.find? fun
    | .app (.app (.const ``Exists _) t) says => isOpen t && (says.find? fun | .forallE _ t _ _ => isOpen t | _ => false).isSome
    | _ => false).isSome
  if isSaid then
    logInfoAt (statement.getArgs.back?.getD statement) "In one theorem, all sets of anything are sets of the same kind of elements. So this is not about all sets \
      that there are."

/-- The messages so far, each once. A sentence is read several times, and says what is wrong with it each time. -/
def saidOnce : CommandElabM MessageLog := do
  let mut seen : Array (Position × String) := #[]
  let mut log : MessageLog := {}
  for m in (← messagesForAuthor (← get).messages).toList do
    let key := (m.pos, ← m.data.toString)
    unless seen.contains key do
      seen := seen.push key
      log := log.add m
  return log

/-- Shared elaborator for `distill theorem` and `distill lemma`. Emits `DistillDeclMeta`
custom info, elaborates the lowered Lean theorem incrementally, and registers the title phrase. -/
private def elabDistillTheoremLike
    (declTag : Name) (stx : Syntax) (role : String) (kind : ConceptKind) (preface : Preface := {}) : CommandElabM Unit := onPaper do
  let titleWordsNode := stx[2]
  let title := extractTitlePhrase titleWordsNode
  let shortName ← preface.name?.getDM (declNameOfTitle title)
  let fullName := (← getCurrNamespace) ++ shortName
  withRef titleWordsNode <| liftCoreM <| registerDistillName.checkPhraseIsNew .anonymous "" title
  let fm ← getFileMap
  if let some hSpan := mkRpcSpan? fm (preface.start?.getD stx) stx[4] then
    let metaVal : DistillDeclMeta := {
      declName := fullName, headerOrigin := .english, headerSpan := hSpan, bodySpan? := mkRpcSpan? fm stx[5] stx[5]
      role? := some role, modifiers? := preface.start?.map fun _ => preface.modifiers }
    pushInfoLeaf (.ofCustomInfo { stx, value := Dynamic.mk metaVal })
  -- Anchor synthetic header tokens to `stx[0]` (`"distill "`) so edits inside the proof body
  -- do not perturb header `SourceInfo` and invalidate `MutualDef` tactic snapshot reuse.
  let messages := (← get).messages
  modify ({ · with messages := {} })
  let (binders, concl) ← try withRef stx[0] <| signedStatement preface stx[3].getArgs catch e =>
    -- There is no theorem, but what is wrong is said like everything else.
    logException e
    let said ← saidOnce
    modify ({ · with messages := messages ++ said })
    throwAbortCommand
  -- A sentence is read several times, and says what is wrong with it each time.
  let said ← saidOnce
  modify ({ · with messages := messages ++ said })
  let cmd ← withRef stx[0] do
    let declId := mkIdent shortName
    let byTerm := mkByTerm stx[4] stx[5]
    `(command| $(preface.written):declModifiers theorem $declId:ident $binders* : $concl := $byTerm)
  -- The parser has said what is wrong with half a sentence. What Lean makes of the rest is nobody's mistake.
  if stx.hasMissing then
    withReader ({ · with snap? := none }) <| withScope (fun sc => { sc with opts := Elab.async.set sc.opts false }) <| elabEnglishProofDecl declTag cmd stx[5] preface.start?.isNone
    modify ({ · with messages := messages ++ said })
  else if !said.hasErrors then elabEnglishProofDecl declTag cmd stx[5] preface.start?.isNone else
    -- Not step by step, since what is reported on the way cannot be changed any more.
    withReader ({ · with snap? := none }) <| withScope (fun sc => { sc with opts := Elab.async.set sc.opts false }) <|
      elabEnglishProofDecl declTag cmd stx[5] preface.start?.isNone
    -- Lean says once more what is wrong with the statement, and that there is no theorem for that reason.
    let map := (← read).fileMap
    let isInStatement (m : Message) : Bool := stx[3].getRange?.any fun r =>
      let p := map.ofPosition m.pos
      r.start ≤ p && p < r.stop
    let known ← said.toList.mapM fun m => return (m.pos, ← m.data.toString)
    let all ← saidOnce
    let mut log : MessageLog := {}
    for m in all.toList do
      let text ← m.data.toString
      if text.startsWith "(kernel) declaration has metavariables" then continue
      if m.severity == .error && isInStatement m && !known.contains (m.pos, text) then continue
      -- What cannot be shown because nobody knows what it says is no mistake of its own, and what is unfinished can wait.
      if !known.contains (m.pos, text) && (m.severity == .warning || (text.splitOn "sorry").length > 1) then continue
      log := log.add m
    modify ({ · with messages := log })
  if let some info := saidBy? (← getEnv) fullName then
    checkNames stx[3] info.type
    checkSymbols stx[3] info.type
    noteOneKindOfSets stx[3] info.type
    -- Whatever went wrong: a statement that is not all understood is never shown as one that is.
    if info.type.hasSorry && !stx.hasMissing && !(← get).messages.hasErrors then
      logErrorAt (stx[3].getArgs.back?.getD stx[3]) "this sentence could not be understood. Say it in other words, or in several sentences"
    runTermElabM fun _ => askForNumbers stx[3] binders concl info.type
  if (← getEnv).contains fullName then liftCoreM (registerName fullName title (some kind))

/-- Command elaborator for `distill theorem <title> ... proof ...`. -/
@[command_elab distillTheoremCmd, incremental]
def elabDistillTheorem : CommandElab := fun stx =>
  elabDistillTheoremLike ``distillTheoremCmd stx "theorem" .theorem

/-- Command elaborator for `distill lemma <title> ... proof ...`. -/
@[command_elab distillLemmaCmd, incremental]
def elabDistillLemma : CommandElab := fun stx =>
  elabDistillTheoremLike ``distillLemmaCmd stx "lemma" .lemma_

private def elabDistillExampleLike (stx : Syntax) (preface : Preface := {}) : CommandElabM Unit := onPaper do
  let fm ← getFileMap
  if let some hSpan := mkRpcSpan? fm (preface.start?.getD stx) stx[3] then
    let metaVal : DistillDeclMeta := {
      declName := `_example, headerOrigin := .english, headerSpan := hSpan, bodySpan? := mkRpcSpan? fm stx[4] stx[4]
      role? := some "example", modifiers? := preface.start?.map fun _ => preface.modifiers }
    pushInfoLeaf (.ofCustomInfo { stx, value := Dynamic.mk metaVal })
  let (binders, concl) ← withRef stx[0] <| signedStatement preface stx[2].getArgs
  let cmd ← withRef stx[0] do
    let byTerm := mkByTerm stx[3] stx[4]
    `(command| $(preface.written):declModifiers example $binders* : $concl := $byTerm)
  elabEnglishProofDecl ``distillExampleCmd cmd stx[4] preface.start?.isNone
  let type? ← try some <$> typeOfBinders binders concl catch _ => pure none
  if let some type := type? then
    checkNames stx[2] type
    runTermElabM fun _ => askForNumbers stx[2] binders concl type

/-- Command elaborator for `distill example ... proof ...`. -/
@[command_elab distillExampleCmd, incremental]
def elabDistillExample : CommandElab := fun stx => elabDistillExampleLike stx

/-- A theorem, lemma or example with documentation, attributes or a signature before it. -/
def elabModifiedProof? (stx inner : Syntax) : Option (CommandElabM Unit) :=
  let preface := Preface.read stx
  match inner.getKind with
  | ``distillTheoremCmd => some <| elabDistillTheoremLike ``distillModified inner "theorem" .theorem preface
  | ``distillLemmaCmd => some <| elabDistillTheoremLike ``distillModified inner "lemma" .lemma_ preface
  | ``distillExampleCmd => some <| elabDistillExampleLike inner preface
  | _ => none

end Distill.English
