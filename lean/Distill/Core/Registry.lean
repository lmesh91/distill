import Distill.Core.Lookup
import Lean
import Distill.Core.Document
import Distill.Core.LatexRules
import Distill.Core.HiddenConversions
import Distill.Core.Regrouping
import Distill.Core.WholeNumbers

/-!
# Distill Core Registry (`@[distill_name]`, `@[distill_unfold]`, `@[distill_ext]`)

Shared bidirectional registry backed by `SimpleScopedEnvExtension`, mapping Lean declarations
to human-readable mathematical English phrases (and back), plus domain lemmas for controlled
automation.

Duplicate `distill_name` titles (including plural aliases) within the same environment/file
are rejected as elaboration errors.
-/

namespace Distill.Core

open Lean Meta

/-- Grammatical/semantic category of a registered mathematical concept. -/
inductive ConceptKind where
  | type
  | structure_
  | inductive_
  | definition
  | theorem
  | lemma_
  | example_
  deriving Inhabited, Repr, BEq, DecidableEq

/-- Something that is proved, and that a step can give as its reason -/
def ConceptKind.isTheorem (kind : ConceptKind) : Bool := kind matches .theorem | .lemma_

/-- A single entry in `nameRegistryExt` mapping a Lean declaration to its English phrase. -/
structure NameEntry where
  declName : Name
  phrase : String
  plural? : Option String := none
  kind : ConceptKind := .definition
  deriving Inhabited, Repr, BEq

/-- Indexed state of `nameRegistryExt` (lookup by declaration name or normalized phrase). A phrase
can mean several things: a set and a space can both be compact. -/
structure RegistryState where
  byDecl : Std.HashMap Name NameEntry := {}
  byPhrase : Std.HashMap String (Array NameEntry) := {}
  deriving Inhabited

/-- Normalize an English phrase for case-insensitive, whitespace-collapsed lookup. -/
def normalizePhrase (s : String) : String :=
  let cleaned := s.replace "-" " "
  let words := cleaned.trimAscii.toString.splitOn " " |>.filter (fun w => !w.isEmpty)
  String.intercalate " " (words.map (·.toLower))

/-- Lightweight singularization for English mathematical type nouns (e.g. "sets" → "set"). -/
def singularizeNoun (word : String) : String :=
  let w := word.toLower
  if w.endsWith "ies" && w.length > 3 then
    (w.dropEnd 3).toString ++ "y"
  else if w.endsWith "ses" && w.length > 3 then
    (w.dropEnd 2).toString
  else if w.endsWith "s" && !w.endsWith "ss" && w.length > 1 then
    (w.dropEnd 1).toString
  else
    w

initialize nameRegistryExt : SimpleScopedEnvExtension NameEntry RegistryState ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun st entry =>
      let index (m : Std.HashMap String (Array NameEntry)) (phrase : String) :=
        m.alter (normalizePhrase phrase) fun es? =>
          some <| (es?.getD #[]).filter (·.declName != entry.declName) |>.push entry
      -- The first phrase given to a declaration is the one used to display it.
      { byDecl := st.byDecl.insertIfNew entry.declName entry
        byPhrase := entry.plural?.toList.foldl index (index st.byPhrase entry.phrase) }
  }

/-- Lemmas by the kind of goal that each applies to -/
structure LemmasByGoal where
  all : NameSet := {}
  byGoal : Std.HashMap Name (Array Name) := {}
  deriving Inhabited

private def registerLemmasByGoal (name : Name) : IO (SimpleScopedEnvExtension (Name × Name) LemmasByGoal) :=
  registerSimpleScopedEnvExtension {
    name
    initial := {}
    addEntry := fun st (goal, n) => {
      all := st.all.insert n
      byGoal := st.byGoal.alter goal fun ns? =>
        let ns := ns?.getD #[]
        some (if ns.contains n then ns else ns.push n) }
  }

/-- `@[distill_ext]`: "two sets are equal if they have the same elements" -/
initialize extRegistryExt : SimpleScopedEnvExtension (Name × Name) LemmasByGoal ← registerLemmasByGoal `Distill.Core.extRegistryExt
/-- `@[distill_fact]`: "an integer that is not odd is even" -/
initialize factRegistryExt : SimpleScopedEnvExtension (Name × Name) LemmasByGoal ← registerLemmasByGoal `Distill.Core.factRegistryExt

/-- State of `unfoldAliasExt`: the notation that stands for each definition, and the reverse. -/
structure UnfoldAliasState where
  byDecl : Std.HashMap Name (Array Name) := {}
  byHead : Std.HashMap Name (Array Name) := {}
  deriving Inhabited

initialize unfoldAliasExt : SimpleScopedEnvExtension (Name × Array Name) UnfoldAliasState ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun st (decl, heads) =>
      let add (m : Std.HashMap Name (Array Name)) (k v : Name) := m.alter k fun vs? =>
        let vs := vs?.getD #[]
        some (if vs.contains v then vs else vs.push v)
      heads.foldl (init := st) fun st head =>
        { byDecl := add st.byDecl decl head, byHead := add st.byHead head decl }
  }

/-- What to look a phrase up with: as it is, without "the", and as a singular. -/
def phraseKeys (phrase : String) : List String :=
  let key := normalizePhrase phrase
  let stripped := if key.startsWith "the " then (key.drop 4).toString else key
  [key, stripped, singularizeNoun key, singularizeNoun stripped]

/-- Everything a phrase can mean, trying it without "the" and as a singular if needed. -/
def findByPhrase (env : Environment) (phrase : String) : Array NameEntry :=
  let st := nameRegistryExt.getState env
  let found := ((phraseKeys phrase).findSome? (st.byPhrase[·]?)).getD #[]
  -- What this file names comes before what it imports.
  let here := found.filter fun e => (env.getModuleIdxFor? e.declName).isNone
  if here.isEmpty then found else here

/-- Look up a registered entry by Lean declaration name. -/
def findByDecl? (env : Environment) (declName : Name) : Option NameEntry :=
  (nameRegistryExt.getState env).byDecl[declName]?

private def goalKeyOf (goal : Expr) : MetaM Name := do
  let goal ← instantiateMVars goal
  let subject := if goal.isAppOfArity ``Eq 3 then goal.getArg! 0 else goal
  let subject ← whnfR subject
  return if subject.isForall then `«forall» else subject.getAppFn.constName?.getD .anonymous

private def lemmasFor (st : LemmasByGoal) (goal : Expr) : MetaM (Array Name) := do
  let key ← goalKeyOf goal
  let general := st.byGoal.getD .anonymous #[]
  return if key.isAnonymous then general else st.byGoal.getD key #[] ++ general

/-- The lemmas registered with `@[distill_ext]` that can apply to `goal`. -/
def extLemmasFor (goal : Expr) : MetaM (Array Name) := do
  lemmasFor (extRegistryExt.getState (← getEnv)) goal

/-- The lemmas registered with `@[distill_fact]` that can apply to `goal`. -/
def factsFor (goal : Expr) : MetaM (Array Name) := do
  let env ← getEnv
  return (← lemmasFor (factRegistryExt.getState env) goal).filter fun n => (env.getModuleIdxFor? n).isSome

/-- Whether `declName` is registered with `@[distill_ext]`. -/
def isExtLemma (env : Environment) (declName : Name) : Bool :=
  (extRegistryExt.getState env).all.contains declName

/-- Whether a library says that everybody knows this theorem, so that a proof does not name it. What the document itself proves has to be named. -/
def isCommonFact (env : Environment) (declName : Name) : Bool :=
  (env.getModuleIdxFor? declName).isSome && (factRegistryExt.getState env).all.contains declName

/-- Return all notation/typeclass heads registered to unfold alongside `declName`. -/
def getUnfoldAliases (env : Environment) (declName : Name) : Array Name :=
  (unfoldAliasExt.getState env).byDecl.getD declName #[]

/-- The definition that overloaded notation stands for in `e`, if it has a name. `A ⊆ B` between
sets is `Distill.Set.Subset`, and between lists is something else. -/
def resolveOverload? (e : Expr) : MetaM (Option NameEntry) := do
  let env ← getEnv
  let .const head _ := e.getAppFn | return none
  if let some entry := findByDecl? env head then return entry
  let unfolded ← try withTransparency .instances (whnf e) catch _ => return none
  let .const c _ := unfolded.getAppFn | return none
  return if c == head then none else findByDecl? env c

/-- The named definition that an instance such as `instInterSet` gives a meaning to. -/
def instanceConcept? (env : Environment) (inst : Name) : Option NameEntry := do
  guard (Lean.Meta.isInstanceCore env inst)
  let value ← (← definedAs? env inst).value?
  value.getUsedConstants.findSome? fun c =>
    (findByDecl? env c).filter (·.kind == .definition)

/-- The registered definitions that unfolding `es` can reach. It starts from what `es` mention, so
it does not depend on how many definitions are registered. -/
def reachableConcepts (env : Environment) (es : Array Expr) : Array Name := Id.run do
  let mut found := #[]
  let mut seen : NameSet := {}
  let mut work := es.flatMap (·.getUsedConstants)
  while !work.isEmpty do
    let c := work.back!
    work := work.pop
    if seen.contains c then continue
    seen := seen.insert c
    let isConcept := (findByDecl? env c).any (·.kind == .definition)
    if isConcept then found := found.push c
    if isConcept || Lean.Meta.isInstanceCore env c then
      if let some value := (definedAs? env c).bind (·.value?) then
        work := work ++ value.getUsedConstants
  return found

/-- Classify a Lean declaration into `ConceptKind` using `Meta.isProp` for axioms. -/
def classifyDeclKindM (declName : Name) : CoreM ConceptKind := do
  let env ← getEnv
  if isTheorem env declName then return .theorem
  match definedAs? env declName with
  | some (.inductInfo _) => return .type
  | some (.defnInfo info) =>
    if info.type.isSort then return .type else return .definition
  | some (.axiomInfo info) =>
    let isP ← try Meta.MetaM.run' (Meta.isProp info.type) catch _ => pure false
    if isP then return .theorem else return .definition
  | _ => return .definition

/-- Register a `distill_name` entry. Different files can use one phrase for different things, but
using it twice in a file is an error. -/
def registerDistillName (declName : Name) (phrase : String)
    (plural? : Option String := none) (kind? : Option ConceptKind := none) : CoreM Unit := do
  checkPhraseIsNew declName "" phrase
  if let some pl := plural? then checkPhraseIsNew declName " plural" pl
  let kind ←
    match kind? with
    | some k => pure k
    | none => classifyDeclKindM declName
  nameRegistryExt.add { declName, phrase := phrase.trimAscii.toString, plural?, kind }
where
  checkPhraseIsNew (declName : Name) (what phrase : String) : CoreM Unit := do
    let env ← getEnv
    let entries := (nameRegistryExt.getState env).byPhrase.getD (normalizePhrase phrase) #[]
    for e in entries do
      if e.declName != declName && (env.getModuleIdxFor? e.declName).isNone then
        throwError "duplicate distill_name{what} '{phrase}': already registered for '{e.declName}'"

/-! ## Notation & LaTeX Registry -/

/-- Indexed state of `notationRegistryExt`. -/
structure NotationRegistryState where
  byDecl : Std.HashMap Name (Array NotationEntry) := {}
  /-- The declarations whose notation belongs to an overloaded constant such as `Inter.inter`. -/
  byHead : Std.HashMap Name (Array Name) := {}
  bySymbol : Std.HashMap String NotationEntry := {}
  latexOverride : Std.HashMap Name String := {}
  deriving Inhabited

/-- Derive default LaTeX from a Lean notation symbol when no explicit `@[distill_latex]`
template is set. -/
def deriveDefaultLatex (sym : String) : String :=
  match sym.trimAscii.toString with
  | "∩" => "\\cap"
  | "∪" => "\\cup"
  | "⊆" => "\\subseteq"
  | "⊇" => "\\supseteq"
  | "⊂" => "\\subset"
  | "⊃" => "\\supset"
  | "∈" => "\\in"
  | "∉" => "\\notin"
  | "∅" => "\\emptyset"
  | "\\" | "∖" => "\\setminus"
  | "≤" => "\\le"
  | "≥" => "\\ge"
  | "≠" => "\\neq"
  | "→" => "\\to"
  | "↔" => "\\leftrightarrow"
  | "∧" => "\\land"
  | "∨" => "\\lor"
  | "¬" => "\\neg"
  | "∀" => "\\forall"
  | "∃" => "\\exists"
  | "×" => "\\times"
  | "∘" => "\\circ"
  | "⊕" => "\\oplus"
  | "⊗" => "\\otimes"
  | "△" => "\\triangle"
  | "⋆" => "\\star"
  | "·" => "\\cdot"
  | "∣" => "\\mid"
  | "≈" => "\\approx"
  | "≡" => "\\equiv"
  | "≃" => "\\simeq"
  | "≅" => "\\cong"
  | "⟨" => "\\langle"
  | "⟩" => "\\rangle"
  | "ℕ" => "\\mathbb{N}"
  | "ℤ" => "\\mathbb{Z}"
  | "ℚ" => "\\mathbb{Q}"
  | "ℝ" => "\\mathbb{R}"
  | "ℂ" => "\\mathbb{C}"
  | s => s

/-- True when a LaTeX template string contains positional argument placeholders (`#1` or `#2`). -/
def hasTemplatePlaceholder (tpl : String) : Bool :=
  (tpl.splitOn "#1").length > 1 || (tpl.splitOn "#2").length > 1

initialize notationRegistryExt :
    SimpleScopedEnvExtension (Name × NotationEntry) NotationRegistryState ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun st (declName, entry) =>
      let prev := st.byDecl.getD declName #[]
      let filtered := prev.filter (·.symbol != entry.symbol)
      let byDecl := st.byDecl.insert declName (filtered.push entry)
      let bySymbol :=
        if entry.symbol.isEmpty then st.bySymbol
        else st.bySymbol.insert entry.symbol entry
      let latexOverride :=
        if entry.isTemplate || entry.symbol.isEmpty then
          st.latexOverride.insert declName entry.latex
        else st.latexOverride
      let byHead := match entry.headConst? with
        | none => st.byHead
        | some head => st.byHead.alter head.toName fun ds? =>
          let ds := ds?.getD #[]
          some (if ds.contains declName then ds else ds.push declName)
      { byDecl, byHead, bySymbol, latexOverride }
  }

/-- Register a notation (and optional explicit LaTeX template) for `declName`. -/
def registerDistillNotation (declName : Name) (symbol : String)
    (latex? : Option String := none) (fixity : String := "infix")
    (precedence : Nat := 65) (headConst? : Option Name := none) : CoreM Unit := do
  let sym := symbol.trimAscii.toString
  let existingOverride := (notationRegistryExt.getState (← getEnv)).latexOverride[declName]?
  let rawLatex :=
    match latex? with
    | some l => l
    | none => existingOverride.getD (deriveDefaultLatex sym)
  let entry : NotationEntry := {
    declName := declName.toString
    symbol := sym
    latex := rawLatex
    fixity
    precedence
    headConst? := headConst?.map (·.toString)
    isTemplate := hasTemplatePlaceholder rawLatex
  }
  notationRegistryExt.add (declName, entry)

/-- Register an explicit LaTeX template override (e.g. `#1 \cap #2`, `\overline{#1}`,
`\frac{#1}{#2}`) for `declName`. Updates any already-registered notation entries for `declName`
as well. -/
def registerDistillLatex (declName : Name) (latexTemplate : String) : CoreM Unit := do
  let env ← getEnv
  let st := notationRegistryExt.getState env
  let existing := st.byDecl.getD declName #[]
  if existing.isEmpty then
    let fixity :=
      if (latexTemplate.splitOn "#2").length > 1 then "infix"
      else if (latexTemplate.splitOn "#1").length > 1 then "prefix"
      else "constant"
    notationRegistryExt.add (declName, {
      declName := declName.toString
      symbol := ""
      latex := latexTemplate
      fixity
      isTemplate := hasTemplatePlaceholder latexTemplate
    })
  else
    for e in existing do
      notationRegistryExt.add (declName, {
        e with
        latex := latexTemplate
        isTemplate := hasTemplatePlaceholder latexTemplate
      })

/-- Standard Lean typeclass-to-notation mapping used to detect and attach instance notations
(e.g. `instance : Inter (Set α)` → `∩` attached to `Set.Intersection`). -/
def typeclassNotationSpec? (className : Name) : Option (String × String × Nat × Name) :=
  match className with
  | `Inter => some ("∩", "infix", 70, `Inter.inter)
  | `Union => some ("∪", "infix", 65, `Union.union)
  | `HasSubset => some ("⊆", "infix", 50, `HasSubset.Subset)
  | `SDiff => some ("\\", "infix", 70, `SDiff.sdiff)
  | `EmptyCollection => some ("∅", "constant", 100, `EmptyCollection.emptyCollection)
  | `Membership => some ("∈", "infix", 50, `Membership.mem)
  | `Add | `HAdd => some ("+", "infix", 65, `HAdd.hAdd)
  | `Sub | `HSub => some ("-", "infix", 65, `HSub.hSub)
  | `Mul | `HMul => some ("*", "infix", 70, `HMul.hMul)
  | `Div | `HDiv => some ("/", "infix", 70, `HDiv.hDiv)
  | `Mod | `HMod => some ("%", "infix", 70, `HMod.hMod)
  | `Pow | `HPow => some ("^", "infix", 80, `HPow.hPow)
  | `LE => some ("≤", "infix", 50, `LE.le)
  | `LT => some ("<", "infix", 50, `LT.lt)
  | `Neg => some ("-", "prefix", 75, `Neg.neg)
  | _ => none

/-- Collect referenced user-defined constant names inside an instance value expression. -/
private partial def collectInstanceTargets
    (env : Environment) (e : Expr) (acc : Array Name) : Array Name :=
  match e with
  | .const n _ =>
    let s := n.toString
    let isStdCtor :=
      s.startsWith "Lean." || s.startsWith "Init." ||
      n == `Inter.mk || n == `Union.mk || n == `HasSubset.mk || n == `SDiff.mk ||
      n == `EmptyCollection.mk || n == `Membership.mk || n == `Add.mk || n == `HAdd.mk ||
      n == `Mul.mk || n == `HMul.mk || n == `Sub.mk || n == `Div.mk ||
      n == `LE.mk || n == `LT.mk || n == `Neg.mk || n == `Pow.mk || n == `HPow.mk
    if isStdCtor then acc
    else if acc.contains n then acc
    else acc.push n
  | .app f a => collectInstanceTargets env a (collectInstanceTargets env f acc)
  | .lam _ _ b _ => collectInstanceTargets env b acc
  | .letE _ _ v b _ => collectInstanceTargets env b (collectInstanceTargets env v acc)
  | .proj _ _ s => collectInstanceTargets env s acc
  | .mdata _ b => collectInstanceTargets env b acc
  | _ => acc

/-- Inspect a Lean `instance` declaration and, if it implements a known notation typeclass
(e.g. `Inter (Set α)`), return `(targetDeclName, NotationEntry)` attached to the underlying
definition (`Set.Intersection`). -/
def detectInstanceNotation? (env : Environment) (instDecl : Name) :
    Option (Name × NotationEntry) := do
  let info ← definedAs? env instDecl
  let rec targetClass : Expr → Name
    | .forallE _ _ b _ => targetClass b
    | e => e.getAppFn.constName
  let cls := targetClass info.type
  let (sym, fixity, prec, headConst) ← typeclassNotationSpec? cls
  let val ← info.value?
  let targets := collectInstanceTargets env val #[]
  -- Prefer a non-projection `def` target (so `Set.Subset`/`Set.Union`/etc. beat the carrier
  -- type `Set`), falling back to a registered structure/inductive (e.g. `Set` for `Membership`).
  let isUserDef (n : Name) : Bool :=
    !env.isProjectionFn n &&
    match definedAs? env n with
    | some (.defnInfo _) => true
    | _ => false
  let picked? :=
    targets.find? (fun n => isUserDef n && (findByDecl? env n).isSome)
    <|> targets.find? isUserDef
  let target ← picked?
  let st := notationRegistryExt.getState env
  let override? := st.latexOverride[target]?
  let latex := override?.getD (deriveDefaultLatex sym)
  return (target, {
    declName := target.toString
    symbol := sym
    latex
    fixity
    precedence := prec
    headConst? := some headConst.toString
    isTemplate := hasTemplatePlaceholder latex
  })

/-- Helper for concise `builtinLogicNotations` entries. -/
private def mkBuiltinNot (declName symbol latex fixity : String) (precedence : Nat)
    (headConst? : Option String := some declName) : NotationEntry :=
  { declName, symbol, latex, fixity, precedence, headConst? }

/-- Core logic/quantifier/relation notations that are always part of Lean's built-in notation layer. -/
def builtinLogicNotations : Array NotationEntry := #[
  mkBuiltinNot "Not" "¬" "\\neg" "prefix" 40,
  mkBuiltinNot "And" "∧" "\\land" "infix" 35,
  mkBuiltinNot "Or" "∨" "\\lor" "infix" 30,
  mkBuiltinNot "Iff" "↔" "\\iff" "infix" 20,
  mkBuiltinNot "Imp" "→" "\\Rightarrow" "infix" 25 none,
  mkBuiltinNot "Ne" "≠" "\\neq" "infix" 50,
  mkBuiltinNot "LE.le" "≤" "\\le" "infix" 50,
  mkBuiltinNot "GE.ge" "≥" "\\ge" "infix" 50,
  mkBuiltinNot "Forall" "∀" "\\forall" "prefix" 10 none,
  mkBuiltinNot "Exists" "∃" "\\exists" "prefix" 10,
  mkBuiltinNot "Membership.mem" "∈" "\\in" "infix" 50,
  mkBuiltinNot "NotMem" "∉" "\\notin" "infix" 50 none,
  mkBuiltinNot "HasSubset.Subset" "⊆" "\\subseteq" "infix" 50,
  mkBuiltinNot "Inter.inter" "∩" "\\cap" "infix" 70,
  mkBuiltinNot "Union.union" "∪" "\\cup" "infix" 65,
  mkBuiltinNot "EmptyCollection.emptyCollection" "∅" "\\emptyset" "constant" 100,
  mkBuiltinNot "SDiff.sdiff" "\\" "\\setminus" "infix" 70,
  mkBuiltinNot "Prod" "×" "\\times" "infix" 35,
  mkBuiltinNot "Function.comp" "∘" "\\circ" "infix" 90
]

private def builtinNotationOf : Std.HashMap String NotationEntry :=
  builtinLogicNotations.foldl (init := {}) fun m e =>
    let m := m.insertIfNew e.declName e
    e.headConst?.elim m (m.insertIfNew · e)

/-- The notations that the browser needs, one for each symbol. `extra` holds the ones that the
document itself defines. -/
def collectAllNotations
    (env : Environment) (extra : Array NotationEntry := #[]) : Array NotationEntry := Id.run do
  let st := notationRegistryExt.getState env
  let mut bySym : Std.HashMap String NotationEntry := {}
  for e in builtinLogicNotations do
    bySym := bySym.insert e.symbol e
  for e in extra do
    if !e.symbol.isEmpty then
      let e' := match st.latexOverride[e.declName.toName]? with
        | some tpl => { e with latex := tpl, isTemplate := hasTemplatePlaceholder tpl }
        | none => e
      bySym := bySym.insert e'.symbol e'
  return (st.bySymbol.fold (·.insert) bySym).toArray.map (·.2)

/-- The notation of the constant at the head of `e`: its own, or for an overloaded constant that of
the definition it stands for in `e`. -/
def findNotation? (e : Expr) : MetaM (Option NotationEntry) := do
  let env ← getEnv
  let .const c _ := e.getAppFn | return none
  let st := notationRegistryExt.getState env
  let of (declName : Name) := (st.byDecl.getD declName #[]).back?
  if let some n := of c then return n
  let decls := st.byHead.getD c #[]
  if decls.size > 1 then
    if let some n := (← resolveOverload? e).bind (of ·.declName) then return n
  return decls[0]?.bind of <|> builtinNotationOf[toString c]?

/-- Look up all registered notations attached to a specific declaration. -/
def getNotationsForDecl (env : Environment) (declName : Name) : Array NotationEntry :=
  (notationRegistryExt.getState env).byDecl.getD declName #[]

/-- Look up an explicit LaTeX override for a declaration if present. -/
def getLatexOverride? (env : Environment) (declName : Name) : Option String :=
  (notationRegistryExt.getState env).latexOverride[declName]?

/-- One word of ordinary English, whatever Lean uses it for: `open`, `closed-open` and `Hölder's`
are not Lean identifiers. A title can also be a name such as `Set.union_comm`. The words in `except` are left for what follows. -/
def englishWordFn (sameLine : Bool) (except : List String) : Parser.ParserFn := fun c s => Id.run do
  let isWordChar (ch : Char) : Bool :=
    isIdRest ch || (0xC0 ≤ ch.val && ch.val ≤ 0x24F && ch != '×' && ch != '÷')
  let start := s.pos
  let mut pos := start
  while pos < c.endPos do
    let ch := c.get pos
    let next := c.next pos
    if isWordChar ch || ((ch == '-' || (ch == '.' && sameLine)) && start < pos && next < c.endPos && isWordChar (c.get next)) then
      pos := next
    else break
  let word := c.extract start pos
  if word.isEmpty || word == "_" || except.contains word then
    return s.mkError "word"
  if sameLine then
    let mut before := start
    while before.byteIdx > 0 do
      before := c.prev before
      let ch := c.get before
      if ch == '\n' then return s.mkError "word"
      if !ch.isWhitespace then break
  return Parser.rawFn (fun _ s => s.setPos pos) (trailingWs := true) c s

/-- See `englishWordFn`. The word may be on the next line. -/
def englishWord : Parser.Parser := { fn := englishWordFn false [] }
/-- See `englishWordFn`, for a title that takes up the rest of its line. -/
def englishTitleWord : Parser.Parser := { fn := englishWordFn true [] }
/-- See `englishWordFn`, for the title of a definition, which other parts can follow. -/
def englishDefTitleWord : Parser.Parser :=
  { fn := englishWordFn true ["where", "notation", "prefix", "postfix", "symbol", "LaTeX"] }

/-- See `englishWordFn`, for what is defined, as in "We say that n is even if …". -/
def englishDefinedWord : Parser.Parser :=
  { fn := englishWordFn false ["if", "iff", "when", "whenever", "exactly", "precisely", "just", "to", "from", "by"] }

open PrettyPrinter in
@[combinator_parenthesizer englishWord, combinator_parenthesizer englishTitleWord,
  combinator_parenthesizer englishDefTitleWord, combinator_parenthesizer englishDefinedWord]
def englishWord.parenthesizer : Parenthesizer := Parenthesizer.visitToken
open PrettyPrinter in
@[combinator_formatter englishWord, combinator_formatter englishTitleWord,
  combinator_formatter englishDefTitleWord, combinator_formatter englishDefinedWord]
def englishWord.formatter : Formatter := Formatter.visitAtom Name.anonymous

/-- How something is written, as in "and write A ⊊ B, if …": all signs up to a comma that is in no brackets, or to " if " and " to be ". Its signs can be new to Lean. -/
private partial def writtenFormFn : Parser.ParserFn := fun c s => Id.run do
  let input := c.inputString
  let start := s.pos
  let mut p := start
  let mut depth := 0
  let stops (p : String.Pos.Raw) : Bool :=
    [" if ", " iff ", " when ", " to be ", " for "].any (fun w => (String.Pos.Raw.extract input p (p + w)) == w)
  while p < c.endPos do
    let ch := p.get input
    if ch == '\n' || (depth == 0 && (ch == ',' || stops p)) || (ch == '.' && ((p.next input) ≥ c.endPos || ((p.next input).get input).isWhitespace)) then break
    if "([{".contains ch then depth := depth + 1
    if ")]}".contains ch then depth := depth - 1
    p := p.next input
  if p == start then return s.mkError "what is written, such as A ⊊ B"
  let written := String.Pos.Raw.extract input start p
  let s := s.setPos p
  let s := Parser.whitespace c s
  return s.pushSyntax (.atom (.original { str := input, startPos := start, stopPos := start } start { str := input, startPos := p, stopPos := s.pos } p) written)

/-- See `writtenFormFn`. -/
def writtenForm : Parser.Parser := { fn := writtenFormFn }
open PrettyPrinter in
@[combinator_parenthesizer writtenForm] def writtenForm.parenthesizer : Parenthesizer := Parenthesizer.visitToken
open PrettyPrinter in
@[combinator_formatter writtenForm] def writtenForm.formatter : Formatter := Formatter.visitAtom Name.anonymous

/-- A word of `@[distill_name subset property of intersection]`. -/
declare_syntax_cat distill_attr_word
syntax ident : distill_attr_word
syntax englishWord : distill_attr_word

syntax (name := distillNameAttr) "distill_name " distill_attr_word+ : attr
syntax (name := distillExtAttr) "distill_ext" : attr
syntax (name := distillFactAttr) "distill_fact" : attr
syntax (name := distillUnfoldAttr) "distill_unfold " ident+ : attr
syntax (name := distillLatexAttr) "distill_latex " str : attr
syntax (name := distillNotationAttr) "distill_notation " str ("," str)? : attr

private def addByGoal (ext : SimpleScopedEnvExtension (Name × Name) LemmasByGoal) (declName : Name) : AttrM Unit := do
  let goal ← MetaM.run' do
    let (_, _, goal) ← forallMetaTelescope (← getConstVal declName).type
    goalKeyOf goal
  ext.add (goal, declName)

initialize registerBuiltinAttribute {
  name := `distillExtAttr
  descr := "Register a domain extensionality/splitting lemma for Distill."
  add := fun declName _stx _kind => addByGoal extRegistryExt declName
}

initialize registerBuiltinAttribute {
  name := `distillFactAttr
  descr := "Say that a theorem is common knowledge: a step can use it without naming it, if what it asks for is known. In the Lean of the step, \
    it stands by its name, so a library says with it what would otherwise be found by unfolding definitions."
  add := fun declName _stx _kind => addByGoal factRegistryExt declName
}

initialize registerBuiltinAttribute {
  name := `distillUnfoldAttr
  descr := "Register notation/typeclass projection heads to unfold with a Distill definition."
  add := fun declName stx _kind => do
    match stx with
    | `(attr| distill_unfold $ids*) =>
      let mut resolved : Array Name := #[]
      for id in ids do
        let nm ← try resolveGlobalConstNoOverload id catch _ => pure id.getId
        resolved := resolved.push nm
      unfoldAliasExt.add (declName, resolved)
    | _ => throwError "invalid @[distill_unfold] attribute syntax"
}

initialize registerBuiltinAttribute {
  name := `distillLatexAttr
  descr :=
    "Register an explicit LaTeX template (e.g. `#1 \\cap #2`, `\\overline{#1}`) " ++
    "for a Distill definition."
  add := fun declName stx _kind => do
    match stx with
    | `(attr| distill_latex $s:str) =>
      registerDistillLatex declName s.getString
    | _ => throwError "invalid @[distill_latex] attribute syntax"
}

initialize registerBuiltinAttribute {
  name := `distillNotationAttr
  descr :=
    "Register a notation symbol (and optional explicit LaTeX template) for a Distill definition."
  add := fun declName stx _kind => do
    match stx with
    | `(attr| distill_notation $sym:str, $tpl:str) =>
      registerDistillNotation declName sym.getString (some tpl.getString)
    | `(attr| distill_notation $sym:str) =>
      registerDistillNotation declName sym.getString none
    | _ => throwError "invalid @[distill_notation] attribute syntax"
}


/-! ## Expression-to-LaTeX Renderer (Registry-Driven) -/

/-- `N₁`, `x1` and `x_1` are a letter with an index, and `x'` is a letter with a prime. Longer names are words. -/
def escapeLatexIdent (s : String) : String := Id.run do
  let isGreek (c : Char) : Bool := 'Α' ≤ c && c ≤ 'ω'
  let digit? (c : Char) : Option Char :=
    if c.isDigit then some c
    else if '₀' ≤ c && c ≤ '₉' then some (Char.ofNat (c.toNat - '₀'.toNat + '0'.toNat)) else none
  if let letter :: rest := s.toList then
    let rest := if rest.head? == some '_' then rest.tail else rest
    let digits := (rest.takeWhile (digit? · |>.isSome)).filterMap digit?
    let primes := rest.drop digits.length
    if (letter.isAlpha || isGreek letter) && primes.all (· == '\'') then
      let index := if digits.isEmpty then "" else s!"_\{{String.ofList digits}}"
      return s!"{letter}{index}{String.ofList primes}"
  let escaped := s.replace "_" "\\_"
  let isWord := s.length > 1 && s.toList.all fun c => c.isAlphanum || "_.'".contains c
  return if isWord then s!"\\mathrm\{{escaped}}" else escaped

private def applyLatexTemplate (tpl : String) (a1 : String) (a2 : String := "") : String :=
  let rec go (cs : List Char) (acc : String) : String :=
    match cs with
    | '#' :: '1' :: rest => go rest (acc ++ a1)
    | '#' :: '2' :: rest => go rest (acc ++ a2)
    | c :: rest => go rest (acc.push c)
    | [] => acc
  go tpl.toList ""

private def explicitArgsOf (fn : Expr) (args : Array Expr) : MetaM (Array Expr) := do
  let fnTy ← inferType fn
  let mut ty := fnTy
  let mut out : Array Expr := #[]
  for a in args do
    let tyW ← whnf ty
    match tyW with
    | .forallE _ _ b bi =>
      if bi.isExplicit then
        out := out.push a
      ty := b.instantiate1 a
    | _ =>
      out := out.push a
  return out

private def wrapPrec (s : String) (innerPrec outerPrec : Nat) : String :=
  if innerPrec < outerPrec then s!"({s})" else s

/-- The symbols of Lean's own operations, and how tightly they bind. -/
private def operatorOf : Std.HashMap String (String × Nat) := .ofList [
  ("HAdd.hAdd", "+", 65), ("Add.add", "+", 65), ("HSub.hSub", "-", 65), ("Sub.sub", "-", 65),
  ("HMul.hMul", "\\cdot", 70), ("Mul.mul", "\\cdot", 70), ("HDiv.hDiv", "/", 70), ("Div.div", "/", 70),
  ("HMod.hMod", "\\bmod", 70), ("LE.le", "\\le", 50), ("LT.lt", "<", 50), ("GE.ge", "\\ge", 50),
  ("GT.gt", ">", 50), ("Dvd.dvd", "\\mid", 50), ("HasSubset.Subset", "\\subseteq", 50),
  ("HasSSubset.SSubset", "\\subset", 50), ("HasEquiv.Equiv", "\\approx", 50), ("Inter.inter", "\\cap", 70), ("Union.union", "\\cup", 65),
  ("SDiff.sdiff", "\\setminus", 70), ("Prod", "\\times", 35), ("HAppend.hAppend", "\\mathbin{+\\!\\!+}", 65),
  ("Function.comp", "\\circ", 75), ("List.cons", "::", 67)]

/-- How a relation is written when it does not hold. -/
private def negatedRelation : Std.HashMap String String := .ofList [
  ("Eq", "\\neq"), ("LE.le", "\\nleq"), ("LT.lt", "\\nless"), ("GE.ge", "\\ngeq"), ("GT.gt", "\\ngtr"),
  ("Dvd.dvd", "\\nmid"), ("HasSubset.Subset", "\\nsubseteq")]

/-- The letter for a set of numbers. -/
def numbersToLatex? : Name → Option String
  | ``Nat => some "\\mathbb{N}"
  | ``Int => some "\\mathbb{Z}"
  | ``Rat => some "\\mathbb{Q}"
  | _ => none

/-- The last part of a name says enough: `length`, not `List.length`. -/
private def nameToLatex (c : Name) : String :=
  (numbersToLatex? c).getD <| escapeLatexIdent <| match c with
    | .str _ s => s
    | _ => toString c

/-- Whether Lean shows this by applying a function, as `f x` or `x.f`. -/
private partial def isApplication (stx : Syntax) : Bool :=
  stx.isIdent || [``Parser.Term.app, ``Parser.Term.proj, ``Parser.Term.explicit].any stx.isOfKind ||
    (stx.isOfKind ``Parser.Term.paren && isApplication stx[1])

/-- Typeset a notation that is only known from how Lean prints it. -/
private partial def notationToLatex (stx : Syntax) : MetaM String := do
  match stx with
  | .ident _ _ n _ => return escapeLatexIdent (toString n.eraseMacroScopes)
  | .atom _ s =>
    let s := s.trimAscii.toString
    let isWord := s.length > 1 && s.toList.all Char.isAlpha
    return if isWord then "\\operatorname{" ++ s ++ "}" else (s.replace "{" "\\{").replace "}" "\\}"
  | .node _ ``Parser.Term.app #[f, args] =>
    return s!"{← notationToLatex f}({", ".intercalate (← args.getArgs.mapM notationToLatex).toList})"
  | .node _ ``Parser.Term.proj #[e, _, field] =>
    return s!"{← notationToLatex e}.{← notationToLatex field}"
  | .node _ `hygieneInfo _ => return ""
  | .node _ ``Parser.Term.paren args => return String.join (← args.mapM notationToLatex).toList
  | .node _ _ args => return " ".intercalate ((← args.mapM notationToLatex).filter (· != "")).toList
  | .missing => throwError "nothing to typeset"

/-- Whether what comes after `stx` would become a part of it, as after `∃ x, P x` and `fun n => n` -/
private partial def isOpenAtEnd (stx : Syntax) : Bool :=
  let args := stx.getArgs
  match args.back? with
  | none => false
  | some last =>
    let hasBody := args.pop.any fun s => s.isAtom && [",", "=>", "↦", "else", ";"].contains s.getAtomVal.trimAscii.toString
    !last.isAtom && (hasBody || isOpenAtEnd last)

/-- What `delab` gives has no parentheses yet: `(A ∪ B)ᶜ` would be typeset as `A ∪ Bᶜ`. Lean knows how tightly each notation binds, so it says whether
there are some around the whole, too, where something has to bind as tightly as `outerPrec`. -/
private def withParentheses (stx : Term) (outerPrec : Nat) : MetaM Syntax :=
  -- On paper a product has no sign, so nothing without parentheses can stand beside another factor, and from there on only what stands by itself.
  -- Lean does not know what comes after this.
  let level := if outerPrec ≥ 70 || (outerPrec > 0 && isOpenAtEnd stx) then Parser.maxPrec else outerPrec
  PrettyPrinter.parenthesize (PrettyPrinter.Parenthesizer.categoryParser.parenthesizer `term level) stx

/-- Whether `e` is typeset as something that goes on to the end, such as a sum. -/
private def goesOn (e : Expr) : MetaM Bool := do
  let some (template, _) ← latexPattern? e | return false
  let parts := readTemplate template
  return parts.contains (TemplatePart.slot "x" false) && (parts.back? matches some (TemplatePart.slot ..))

/-- What a slot needs around it: nothing between braces or bars, and parentheses before `^` or `(`. The
number is how tightly something has to bind to stand there by itself. -/
private def slotLevel (before after : String) (isLast hasVariable isApplied : Bool) : Nat :=
  let before := before.trimAsciiEnd.toString
  let opens := ["{", "(", "|", "\\|", ",", "[", "\\lfloor", "\\lceil", "\\langle"].any (before.endsWith ·)
  let isSide := ["=", "<", "\\to", "\\in", "\\equiv"].any (before.endsWith ·) || [" =", " <", " \\equiv"].any (after.startsWith ·)
  if ["^", "_", "(", "'", "!"].any (after.startsWith ·) then 86
  else if (opens && !isLast) || ["}", ")", ","].any (after.startsWith ·) then 0
  else if isApplied then 66
  else if isSide then 51
  else if isLast && hasVariable then 66 else 86

/-- Fill a pattern's template. `go` typesets what goes into a slot. -/
private def fillTemplate (go : Expr → Nat → MetaM String) (template : String) (slots : Array (Name × Expr))
    (outerPrec : Nat) : MetaM String := do
  let parts := readTemplate template
  let textAt (i : Nat) : String := match parts[i]? with
    | some (TemplatePart.text s) => s
    | _ => ""
  -- "#A \\cup #B" binds as tightly as its operator, and "#a #b" is a product.
  if let #[TemplatePart.slot a false, TemplatePart.text op, TemplatePart.slot b false] := parts then
    if let some p := [("\\cup", 65), ("\\cap", 70), ("\\subseteq", 50), ("\\subset", 50), ("\\subsetneq", 50), ("\\times", 70), ("", 70)].lookup op.trimAscii.toString then
      let side (name : String) := ((slots.find? (·.1 == .mkSimple name)).map (·.2)).getD (mkConst `_)
      let right ← go (side b) (p + 1)
      -- "a · 0", since "a 0" is not a product.
      let op := if op.trimAscii.isEmpty && right.front.isDigit then " \\cdot " else op
      return wrapPrec s!"{← go (side a) p}{op}{right}" p outerPrec
  let hasVariable := parts.contains (TemplatePart.slot "x" false)
  let endsWithSlot := parts.back? matches some (TemplatePart.slot ..)
  let less (e : Expr) (level : Nat) : MetaM String := do
    if let some n := e.nat? then return toString ((n : Int) - 1)
    if let (``HAdd.hAdd, #[_, _, _, _, m, k]) := e.getAppFnArgs then if k.nat? == some 1 then return ← go m level
    return s!"{← go e 65} - 1"
  let said (x? : Option Expr) : MetaM String := do
    let mut out := ""
    for part in parts, i in [0:parts.size] do
      match part with
      | TemplatePart.text s => out := out ++ s
      | TemplatePart.slot name oneLess =>
        if name == "x" then if let some x := x? then out := out ++ (← go x 0); continue
        let some (_, value) := slots.find? (·.1 == .mkSimple name) | continue
        let mut value := value
        let mut isApplied := false
        if let some x := x? then
          let type ← whnf (← inferType value)
          if type.isForall then if ← isDefEq type.bindingDomain! (← inferType x) then
              value := (mkApp value x).headBeta
              isApplied := true
        let level := slotLevel (if i == 0 then "" else textAt (i - 1)) (textAt (i + 1)) (i + 1 == parts.size) hasVariable isApplied
        out := out ++ (← if oneLess then less value level else go value level)
    return out
  let isRelation := (List.range parts.size).any fun i => [" = ", " < ", " \\equiv "].any fun r => ((textAt i).splitOn r).length > 1
  let precedence :=
    if isRelation && !(hasVariable && (textAt (parts.size - 2)).endsWith "} ") then 50
    else if hasVariable && endsWithSlot then 66
    else if parts[0]? matches some (TemplatePart.slot ..) then 75 else 100
  unless hasVariable do return wrapPrec (← said none) precedence outerPrec
  -- The variable of the first function, or one that goes with its type.
  let function? ← slots.findSomeM? fun (_, f) => do
    if let .lam n t _ _ := f.consumeMData then return some (n.eraseMacroScopes, t)
    let .forallE _ t _ _ ← whnf (← inferType f) | return none
    return some (if t.isConstOf ``Nat then `n else `x, t)
  let some (name, type) := function? | return ← said none
  -- A name that the formula does not use for something else.
  let used ← slots.flatMapM fun (_, e) => (collectFVars {} e).fvarIds.mapM (·.getUserName)
  let letters := if type.isConstOf ``Nat then ["n", "m", "k", "i"] else ["x", "y", "z", "t"]
  let name := if !used.contains name then name else (letters.map Name.mkSimple |>.find? (!used.contains ·)).getD name
  withLocalDeclD name type fun x => return wrapPrec (← said (some x)) precedence outerPrec

/-- An operation or a relation of numbers that is written with a symbol between two things: the symbol, the two, how
strongly it binds, and whether it is a relation. -/
private def infix? (e : Expr) : Option (String × Expr × Expr × Nat × Bool) := do
  let c ← e.getAppFn.constName?
  let (symbol, precedence) ← match c with
    | ``Eq => some ("=", 50) | ``Ne => some ("\\neq", 50) | _ => operatorOf[toString c]?
  let args := e.getAppArgs
  guard (args.size ≥ 2)
  return (symbol, args[args.size - 2]!, args[args.size - 1]!, precedence, precedence == 50)

/-- `{y | ∃ x, x ∈ A ∧ f x = y}` as `{f(x) | x ∈ A}`, which says at once what is in it. `claim` is what is said of `y`, and `go` typesets a formula. -/
private partial def valuesOf? (go : Expr → Nat → MetaM String) (y claim : Expr) (xs : Array Expr := #[]) : MetaM (Option String) := do
  if let (``Exists, #[type, .lam n _ body _]) := claim.consumeMData.getAppFnArgs then
    return ← withLocalDeclD n type fun x => valuesOf? go y (body.instantiate1 x) (xs.push x)
  let rec parts (e : Expr) : Array Expr := match e.consumeMData.and? with
    | some (p, q) => parts p ++ parts q
    | none => #[e.consumeMData]
  let all := parts claim
  let value? (e : Expr) : Option Expr := do
    let (_, a, b) ← e.eq?
    let value ← if b.consumeMData == y then some a else if a.consumeMData == y then some b else none
    guard (!value.containsFVar y.fvarId! && !value.consumeMData.isFVar && xs.all (value.containsFVar ·.fvarId!))
    return value
  let some i := all.findIdx? fun e => (value? e).isSome | return none
  let some value := value? all[i]! | return none
  let others := all.eraseIdxIfInBounds i
  if xs.isEmpty || others.any (·.containsFVar y.fvarId!) then return none
  -- What nothing else is said of is any object of its kind.
  let free ← (xs.filter fun x => !others.any (·.containsFVar x.fvarId!)).mapM fun x => do
    return s!"{← go x 0} \\in {← go (← inferType x) 51}"
  let said := free ++ (← others.mapM (go · 0))
  return s!"\\\{{← go value 0} \\mid {", ".intercalate said.toList}\\}"

/-- `{p | p.1 ∈ A ∧ p.2 ∈ B}` as `{(x, y) | x ∈ A ∧ y ∈ B}` -/
private def pairsOf? (go : Expr → Nat → MetaM String) (p claim : Expr) : MetaM (Option String) := do
  let (``Prod, #[left, right]) := (← whnfR (← inferType p)).getAppFnArgs | return none
  let name (wanted : Name) : MetaM Name := do
    let lctx ← getLCtx
    return if lctx.usesUserName wanted then lctx.getUnusedName wanted else wanted
  withLocalDeclD (← name `x) left fun x => do withLocalDeclD (← name `y) right fun y => do
    let claim := claim.replace fun e =>
      if e.isAppOfArity ``Prod.fst 3 && e.appArg!.consumeMData == p then some x
      else if e.isAppOfArity ``Prod.snd 3 && e.appArg!.consumeMData == p then some y
      else match e with
        | .proj ``Prod i inner => if inner.consumeMData == p then some (if i == 0 then x else y) else none
        | _ => none
    if claim.containsFVar p.fvarId! then return none
    return some s!"\\\{({← go x 0}, {← go y 0}) \\mid {← go claim 0}\\}"

/-- Render an elaborated Lean `Expr` directly to LaTeX using the active notation registry
(including `#1`/`#2` templates, infix/prefix/postfix/constant notations, and built-in connectives). -/
partial def exprToLatex (e : Expr) (outerPrec : Nat := 0) : MetaM String := do
  -- Marks for the compiler or for printing are no mathematics, and types with and without them are the same.
  let rec withoutMarks (e : Expr) : Expr := e.replace fun | .mdata _ e => some (withoutMarks e) | _ => none
  let e := withoutMarks (← instantiateMVars e)
  -- As a part of a sentence: "if P then we have a contradiction".
  if e.consumeMData.isConstOf ``False then return "\\text{we have a contradiction}"
  let env ← getEnv
  -- Operations that have to say which numbers they are about, and the ones that have just done it: see
  -- `Core/HiddenConversions.lean`.
  let hasTypes ← hasHiddenTypes e
  -- With an operation that nobody expects, nothing in the formula can be taken for what it usually is.
  let unexpected ← unexpectedInstances e
  let unclear ← IO.mkRef ({} : Std.HashMap Expr (Option String))
  let clear ← IO.mkRef ({} : Std.HashSet Expr)
  let grouped ← IO.mkRef (#[] : Array Expr)
  let rec go (e : Expr) (outerPrec : Nat) : MetaM String := do
    let e := e.consumeMData
    -- In `(a + b) + c = a + (b + c)`, all of the parentheses are shown.
    let parts := regrouped e
    let around ← grouped.get
    if parts.any (!around.contains ·) then
      -- Only there: `a + b` can be somewhere else in the formula, where nobody asks how it is put together.
      grouped.set (around ++ parts)
      let said ← go e outerPrec
      grouped.set around
      return said
    let outerPrec := if (← grouped.get).contains e then 1024 else outerPrec
    let asItIs (e : Expr) : MetaM String := do
      clear.modify (·.insert e)
      let said ← go e 0
      clear.modify (·.erase e)
      return said
    -- `a -_ℕ b`, as an operation of a group is written `+_G`, and `1_G`.
    let withType (e : Expr) (type : String) (key? : Option String) : MetaM String := do
      if let some (symbol, a, b, precedence, isRelation) := infix? e then
        let symbol := s!"{withExplanation key? symbol}_\{{type}}"
        let symbol := if isRelation then s!"\\mathrel\{{symbol}}" else s!"\\mathbin\{{symbol}}"
        let left := if isRelation then precedence + 1 else precedence
        return wrapPrec s!"{← go a left} {symbol} {← go b (precedence + 1)}" precedence outerPrec
      if isNumeral e then return s!"{← asItIs e}_\{{type}}"
      return s!"({← asItIs e})_\{{type}}"
    let named (e : Expr) (type : String) := match unexpectedIn? unexpected e with
      | some name => s!"{type}, {escapeLatexIdent name}" | none => type
    if !unexpected.isEmpty && e.isApp && !(← clear.get).contains e then
      let parts? := compared? e <|> operands? e
      if parts?.isSome || (unexpectedIn? unexpected e).isSome then
        let type := named e (← go (← instantiateMVars (← inferType ((parts?.bind (·[0]?)).getD e))) 0)
        return ← withType e type none
    else if hasTypes && e.isApp && !(← clear.get).contains e then
      if isFloor e then
        return withExplanation (operationKey? e) s!"\\lfloor {← asItIs e} \\rfloor"
      if let some (convert, a) ← conversion? e then
        let key? ← conversionKey? e
        for part in ← changedBy convert a do unclear.modify (·.insert part key?)
      let known? := (← unclear.get)[e]?
      let type? ← if known?.isSome then some <$> inferType e else unsaidType? e
      -- If there is a mistake in the formula, it can be that Lean does not know the type.
      if let some type := type?.filter (!·.hasMVar) then
        unclear.modify (·.erase e)
        return ← withType e (withExplanation known?.join (← go (← instantiateMVars type) 0)) (operationKey? e)
      -- What a function is given has nothing beside it that says which numbers it is among.
      if (compared? e <|> operands? e).isNone && !isNumeral e && (← conversion? e).isNone then
        let beside := (collectFVars {} e).fvarIds
        for a in e.getAppArgs do
          if ← isOfUnsaidKind a beside then unclear.modify (·.insert a none)
    match e with
    | .fvar fv =>
      match (← getLCtx).find? fv with
      | some ld => return escapeLatexIdent (toString ld.userName.eraseMacroScopes)
      | none => return "x"
    | .lit (.natVal n) => return toString n
    | .lit (.strVal s) => return "\\text{" ++ s ++ "}"
    | .const c _ =>
      if c == ``sorryAx then return "\\text{?}"
      if let some (template, slots) ← latexPattern? e then return ← fillTemplate go template slots outerPrec
      if let some entry ← findNotation? e then
        if entry.fixity == "constant" || (!entry.isTemplate && !entry.latex.isEmpty) then
          return entry.latex
      let short := c.eraseMacroScopes
      if short == `False then return "\\bot"
      if short == `True then return "\\text{True}"
      return nameToLatex short
    | .forallE n ty body i =>
      -- An operation can be about this one.
      if i.isInstImplicit && body.hasLooseBVar 0 then
        return ← withLocalDecl n i ty fun x => exprToLatex (body.instantiate1 x) outerPrec
      let isP ← try isProp ty catch _ => pure false
      let bodyIsP ←
        try
          withLocalDeclD n ty fun fv => isProp (body.instantiate1 fv)
        catch _ => pure false
      if !body.hasLooseBVar 0 then
        if isP && bodyIsP then
          if body.isConstOf `False then
            let a ← go ty 75
            return wrapPrec s!"\\neg {a}" 75 outerPrec
          let a ← go ty 26
          let b ← go body 25
          return wrapPrec s!"{a} \\Rightarrow {b}" 25 outerPrec
        else
          let a ← go ty 26
          let b ← go body 25
          return wrapPrec s!"{a} \\to {b}" 25 outerPrec
      else
        let vName := escapeLatexIdent (toString n.eraseMacroScopes)
        withLocalDeclD n ty fun fv => do
          let b ← go (body.instantiate1 fv) 0
          return wrapPrec s!"\\forall {vName}, {b}" 10 outerPrec
    | .app .. =>
      if let some n := e.nat? then return toString n
      if e.isAppOfArity ``Nat.succ 1 then return ← go (mkNatAdd e.appArg! (mkNatLit 1)) outerPrec
      let fn := e.getAppFn.consumeMData
      let args := e.getAppArgs
      if e.isAppOfArity ``OfNat.ofNat 3 then return ← go args[1]! outerPrec
      if e.isAppOfArity ``Not 1 && args[0]!.isAppOfArity ``Membership.mem 5 then
        let mem := args[0]!.getAppArgs
        return wrapPrec s!"{← go mem[4]! 51} \\notin {← go mem[3]! 51}" 50 outerPrec
      -- `a ≠ b` and `a ∤ b` instead of `¬ (a = b)`.
      if e.isAppOfArity ``Not 1 then
        let relation := args[0]!.consumeMData
        if let some symbol := relation.getAppFn.constName?.bind (negatedRelation[toString ·]?) then
          let sides ← if relation.isAppOfArity ``Eq 3 then pure #[relation.getArg! 1, relation.getArg! 2]
            else try explicitArgsOf relation.getAppFn relation.getAppArgs catch _ => pure #[]
          if let #[a, b] := sides then
            return wrapPrec s!"{← go a 51} {symbol} {← go b 51}" 50 outerPrec
      if e.isAppOfArity ``ite 5 then
        return s!"\\begin\{cases} {← go args[3]! 0} & \\text\{if } {← go args[1]! 0} \\\\ {← go args[4]! 0} & \\text\{otherwise} \\end\{cases}"
      if let some (template, slots) ← latexPattern? e then return ← fillTemplate go template slots outerPrec
      if let .const c _ := fn then
        -- `(f - g) x`, for functions that are subtracted.
        if operatorOf.contains (toString c) then
          let given := (← explicitArgsOf fn args).size
          if given > 2 then
            let head := mkAppN fn (args.extract 0 (args.size - (given - 2)))
            let rest ← (args.extract (args.size - (given - 2)) args.size).mapM (go · 0)
            return wrapPrec s!"{← go head 100}({", ".intercalate rest.toList})" 85 outerPrec
        -- Built-in core logic & set/arithmetic operators
        if c == ``Eq && args.size >= 3 then
          let l ← go args[1]! 51
          let r ← go args[2]! 51
          return wrapPrec s!"{l} = {r}" 50 outerPrec
        if c == ``Ne && args.size >= 3 then
          let l ← go args[1]! 51
          let r ← go args[2]! 51
          return wrapPrec s!"{l} \\neq {r}" 50 outerPrec
        if c == ``And && args.size >= 2 then
          let l ← go args[0]! 36
          let r ← go args[1]! 35
          return wrapPrec s!"{l} \\land {r}" 35 outerPrec
        if c == ``Or && args.size >= 2 then
          let l ← go args[0]! 31
          let r ← go args[1]! 30
          return wrapPrec s!"{l} \\lor {r}" 30 outerPrec
        if c == ``Not && args.size >= 1 then
          let a ← go args[0]! 75
          return wrapPrec s!"\\neg {a}" 75 outerPrec
        if c == ``Iff && args.size >= 2 then
          let l ← go args[0]! 21
          let r ← go args[1]! 21
          return wrapPrec s!"{l} \\iff {r}" 20 outerPrec
        if c == ``Exists && args.size >= 2 then
          if let .lam n ty body _ := args[1]!.consumeMData then
            let vName := escapeLatexIdent (toString n.eraseMacroScopes)
            return ← withLocalDeclD n ty fun fv => do
              let b ← go (body.instantiate1 fv) 0
              return wrapPrec s!"\\exists {vName}, {b}" 10 outerPrec
        if c == ``Membership.mem && args.size >= 5 then
          -- Membership.mem {α γ} [inst] (s : γ) (x : α)
          let s ← go args[3]! 51
          let x ← go args[4]! 51
          return wrapPrec s!"{x} \\in {s}" 50 outerPrec
        if c == ``EmptyCollection.emptyCollection then
          return "\\emptyset"
        if c == ``Prod.mk && args.size == 4 then
          let rec parts (e : Expr) : MetaM (List String) := do
            if e.isAppOfArity ``Prod.mk 4 then
              return (← go (e.getArg! 2) 0) :: (← parts (e.getArg! 3))
            return [← go e 0]
          return s!"({", ".intercalate (← parts e)})"
        if (c == ``Prod.fst || c == ``Prod.snd) && args.size == 3 then
          let side := if c == ``Prod.fst then 2 else 3
          if args[2]!.consumeMData.isAppOfArity ``Prod.mk 4 then return ← go (args[2]!.consumeMData.getArg! side) outerPrec
          return s!"{← go args[2]! 90}_\{{if c == ``Prod.fst then 1 else 2}}"
        let isCtor := (definedAs? env c |>.map (fun ci => ci matches .ctorInfo _) |>.getD false)
        if args.size >= 2 && isCtor then
          -- `{x | p x}` for `Set.mk p`
          let says := args[args.size - 1]!.consumeMData
          let says ← if says.isLambda then pure says else match ← whnfR (← inferType says) with
            | .forallE _ ty _ _ => pure (.lam `x ty (.app says (.bvar 0)) .default)
            | _ => pure says
          if let .lam n ty body _ := says then
            let hasMem ←
              try
                let memApp ← mkAppOptM ``Membership #[some ty, some (← inferType e)]
                let _ ← synthInstance memApp
                pure true
              catch _ => pure false
            if hasMem then
              let vName := escapeLatexIdent (toString n.eraseMacroScopes)
              return ← withLocalDeclD n ty fun fv => do
                let claim := (body.instantiate1 fv).headBeta
                if let some values ← valuesOf? go fv claim then return values
                if let some pairs ← pairsOf? go fv claim then return pairs
                let b ← go claim 0
                return s!"\\\{{vName} \\mid {b}\\}"
        -- `Point(1, 2)`: Lean writes `{ x := 1, y := 2 }`, and what kind of object this is has to be seen.
        if let some (.ctorInfo info) := definedAs? env c then
          if isStructure env info.induct && !isClass env info.induct && args.size == info.numParams + info.numFields && info.numFields > 0 then
            let isPlain := (latexRuleExt.getState env).contains c || (← findNotation? e).isSome
            let fields ← (args.extract info.numParams).filterM fun a => return !(← isProof a)
            if !isPlain then
              return wrapPrec s!"{nameToLatex info.induct}({", ".intercalate (← fields.mapM (go · 0)).toList})" 85 outerPrec
        -- `distill latex` says how it is written with these arguments.
        if (latexRuleExt.getState env).contains c then
          let exArgs ← try explicitArgsOf fn args catch _ => pure #[]
          let entry? ← findNotation? e
          let precedence := match operatorOf[toString c]? with
            | some (_, p) => p
            | none => entry?.elim 100 (·.precedence)
          let isOperator := operatorOf.contains (toString c) || entry?.any (·.fixity == "infix")
          let level (i : Nat) := if isOperator then precedence + i else 0
          let sides? ← match exArgs with
            | #[a] => pure (some ((a, ← go a (level 0)), (a, "")))
            | #[a, b] =>
              -- `2 \sum a_i` needs no parentheses, since the sum goes on to the end.
              let b' ← go b (if ← goesOn b then 0 else level 1)
              pure (some ((a, ← go a (level 0)), (b, b')))
            | _ => pure none
          if let some (left, right) := sides? then
            if let some rule := latexRule? env c left right then
              -- Between braces, as in `\\frac{#1}{#2}`, nothing needs parentheses.
              let inBraces (slot : String) := (rule.template.splitOn s!"\{{slot}}").length > 1
              let said (side : Expr × String) (slot : String) : MetaM String :=
                if inBraces slot then go side.1 0 else pure side.2
              let isClosed := inBraces "#1" && (exArgs.size == 1 || inBraces "#2")
              return wrapPrec (applyLatexTemplate rule.template (← said left "#1") (← said right "#2"))
                (if isClosed then 100 else precedence) outerPrec
        -- Check notation registry (custom templates, Sets.lean, user defs, typeclass heads)
        if let some entry ← findNotation? e then
          let exArgs ← try explicitArgsOf fn args catch _ => pure args
          -- `(g ∘ f) a`: the operator only has the first two.
          let arity := if entry.fixity == "infix" then 2 else if entry.fixity == "constant" then 0 else exArgs.size
          if arity > 0 && exArgs.size > arity then
            let head := mkAppN fn (args.extract 0 (args.size - (exArgs.size - arity)))
            let rest ← (exArgs.extract arity).mapM (go · 0)
            return wrapPrec s!"({← go head 0})({", ".intercalate rest.toList})" 85 outerPrec
          if entry.fixity == "constant" then
            return entry.latex
          if entry.isTemplate || entry.latex.contains '#' then
            let hasArg2 := (entry.latex.splitOn "#2").length > 1
            if entry.latex.contains '#' && exArgs.size >= 2 && hasArg2 then
              let a1 ← go exArgs[exArgs.size - 2]! entry.precedence
              let a2 ← go exArgs[exArgs.size - 1]! (entry.precedence + 1)
              return wrapPrec (applyLatexTemplate entry.latex a1 a2) entry.precedence outerPrec
            else if exArgs.size >= 1 then
              let a1 ← go exArgs[exArgs.size - 1]! entry.precedence
              return wrapPrec (applyLatexTemplate entry.latex a1) entry.precedence outerPrec
          else if entry.fixity == "infix" && exArgs.size >= 2 then
            -- "(A \ B) ∪ C": Lean ranks these operations, and readers do not.
            let ofSets := [``Union.union, ``Inter.inter, ``SDiff.sdiff, `Distill.Product]
            let isOtherOfSets (side : Expr) : Bool :=
              ofSets.any e.isAppOf && ofSets.any side.consumeMData.isAppOf && side.consumeMData.getAppFn.constName? != fn.constName?
            let level (side : Expr) (level : Nat) := if isOtherOfSets side then 100 else level
            let (left, right) := (exArgs[exArgs.size - 2]!, exArgs[exArgs.size - 1]!)
            -- For Lean, `∘` binds more tightly than `^`. On paper, no operation between two things does.
            let precedence := min entry.precedence 75
            let a1 ← go left (level left precedence)
            let a2 ← go right (level right (precedence + 1))
            return wrapPrec s!"{a1} {entry.latex} {a2}" precedence outerPrec
          else if entry.fixity == "prefix" && exArgs.size >= 1 then
            let a1 ← go exArgs[exArgs.size - 1]! entry.precedence
            return wrapPrec s!"{entry.latex} {a1}" entry.precedence outerPrec
          else if entry.fixity == "postfix" && exArgs.size >= 1 then
            let a1 ← go exArgs[exArgs.size - 1]! entry.precedence
            return wrapPrec s!"{a1} {entry.latex}" entry.precedence outerPrec
        -- Standard arithmetic / order typeclasses
        let exArgs ← try explicitArgsOf fn args catch _ => pure #[]
        if let (some (op, prec), #[a, b]) := (operatorOf[toString c]?, exArgs) then
          return wrapPrec s!"{← go a prec} {op} {← go b (prec + 1)}" prec outerPrec
        if (c == ``HPow.hPow || c == ``Pow.pow) && exArgs.size == 2 then
          -- `x ^ n` for an integer `n` that is not negative
          let exponent := (← wholeExponent? e).getD exArgs[1]!
          return wrapPrec s!"{← go exArgs[0]! 76}^\{{← go exponent 0}}" 75 outerPrec
        if (c == ``Neg.neg) && exArgs.size == 1 then
          return wrapPrec s!"-{← go exArgs[0]! 75}" 65 outerPrec
        if (c == ``Inv.inv) && exArgs.size == 1 then
          return wrapPrec s!"{← go exArgs[0]! 76}^\{-1}" 75 outerPrec
        -- `(n : Int)` for a natural number `n` is still written `n`.
        if let some info ← getCoeFnInfo? c then
          if info.type == .coe && args.size == info.numArgs then return ← go args[info.coercee]! outerPrec
        unless exArgs.isEmpty do
          -- What another library writes with a notation of its own.
          let stx ← PrettyPrinter.delab e
          unless isApplication stx do return ← notationToLatex (← withParentheses stx outerPrec)
          -- `Nat.sqrt 5` and `Real.sqrt 5`: only the name says which numbers these are.
          let isUnsaid ← exArgs.anyM fun a => do
            if (isNumeral a || (operands? a).isSome) && (← typeForReader? a).isNone then
              return c.getPrefix.isStr && (← instantiateMVars (← inferType a)).getAppFn.constName? == some c.getPrefix
            return false
          let name := if isUnsaid then escapeLatexIdent (toString c) else nameToLatex c
          return wrapPrec s!"{name}({", ".intercalate (← exArgs.mapM (go · 0)).toList})" 85 outerPrec
      -- Fallback for non-const app (e.g., f x where f is a local fvar)
      let fnStr ← go fn 85
      let exArgs ← try explicitArgsOf fn args catch _ => pure args
      if exArgs.isEmpty then return fnStr
      let argStrs ← exArgs.mapM (go · 0)
      return wrapPrec s!"{fnStr}({String.intercalate ", " argStrs.toList})" 85 outerPrec
    | .sort u => return if u.isZero then "\\mathrm{Prop}" else "\\mathrm{Type}"
    | .lam n ty body _ =>
      -- A relation is the set of the pairs in it.
      let relation? ← lambdaTelescope e fun xs claim => do
        if !(← isProp claim) then return none
        let names := ", ".intercalate (← xs.mapM (go · 0)).toList
        let claim ← go claim 0
        return some (if xs.size == 1 then s!"\\\{{names} \\mid {claim}\\}" else s!"\\\{({names}) \\mid {claim}\\}")
      if let some relation := relation? then return relation
      withLocalDeclD n ty fun x => do
        -- "f - g" for `fun x => f x - g x`.
        let body := (body.instantiate1 x).consumeMData
        let function? (e : Expr) : Option Expr := match e.consumeMData with
          | .app f a => if a == x && !f.containsFVar x.fvarId! && f.getAppFn.isFVar then some f else none
          | _ => none
        if let some (op, prec) := body.getAppFn.constName?.bind (operatorOf[toString ·]?) then
          if let #[a, b] ← (try explicitArgsOf body.getAppFn body.getAppArgs catch _ => pure #[]) then
            if let (some f, some g) := (function? a, function? b) then
              return wrapPrec s!"{← go f prec} {op} {← go g (prec + 1)}" prec outerPrec
        -- "(a, b) ↦ a + b", and not "a ↦ b ↦ a + b"
        if body.isLambda then
          return ← lambdaTelescope e fun xs body => do
            return wrapPrec s!"({", ".intercalate (← xs.mapM (go · 0)).toList}) \\mapsto {← go body 0}" 5 outerPrec
        return wrapPrec s!"{escapeLatexIdent (toString n.eraseMacroScopes)} \\mapsto {← go (body.instantiate1 x) 0}" 5 outerPrec
    | _ => notationToLatex (← withParentheses (← PrettyPrinter.delab e) outerPrec)
  -- The `0` at the end of a calculation in a ring `R` that was introduced is the one of `R`.
  if hasTypes && !(← instantiateMVars (← inferType e)).getAppFn.isFVar && (← isOfUnsaidKind e) then
    unclear.modify (·.insert e none)
  go e outerPrec

end Distill.Core
