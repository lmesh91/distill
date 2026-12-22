import Lean
import Distill.Core.Document

/-!
# Distill Core Registry (`@[distill_name]`, `@[distill_lemma]`)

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

/-- A single entry in `nameRegistryExt` mapping a Lean declaration to its English phrase. -/
structure NameEntry where
  declName : Name
  phrase : String
  plural? : Option String := none
  kind : ConceptKind := .definition
  deriving Inhabited, Repr, BEq

/-- Indexed state of `nameRegistryExt` (lookup by declaration name or normalized phrase). -/
structure RegistryState where
  byDecl : Std.HashMap Name NameEntry := {}
  byPhrase : Std.HashMap String NameEntry := {}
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
      let key := normalizePhrase entry.phrase
      -- Preserve the first registered phrase as the primary display phrase for `byDecl`,
      -- while indexing every alias in `byPhrase`.
      let byDecl :=
        if st.byDecl.contains entry.declName then st.byDecl
        else st.byDecl.insert entry.declName entry
      let st := {
        byDecl
        byPhrase := st.byPhrase.insert key entry
      }
      match entry.plural? with
      | some pl => { st with byPhrase := st.byPhrase.insert (normalizePhrase pl) entry }
      | none => st
  }

initialize lemmaRegistryExt : SimpleScopedEnvExtension Name (Array Name) ←
  registerSimpleScopedEnvExtension {
    initial := #[]
    addEntry := fun arr n => arr.push n
  }

initialize extRegistryExt : SimpleScopedEnvExtension Name (Array Name) ←
  registerSimpleScopedEnvExtension {
    initial := #[]
    addEntry := fun arr n => if arr.contains n then arr else arr.push n
  }

initialize unfoldAliasExt :
    SimpleScopedEnvExtension (Name × Array Name) (Std.HashMap Name (Array Name)) ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun m (decl, heads) =>
      let prev := m.getD decl #[]
      let merged := heads.foldl (fun acc h => if acc.contains h then acc else acc.push h) prev
      m.insert decl merged
  }

/-- Look up a registered entry by normalized English phrase (trying singularization as fallback). -/
def findByPhrase? (env : Environment) (phrase : String) : Option NameEntry :=
  let st := nameRegistryExt.getState env
  let key := normalizePhrase phrase
  let stripped := if key.startsWith "the " then (key.drop 4).toString else key
  st.byPhrase[key]?
    <|> st.byPhrase[stripped]?
    <|> st.byPhrase[singularizeNoun key]?
    <|> st.byPhrase[singularizeNoun stripped]?

/-- Look up a registered entry by Lean declaration name. -/
def findByDecl? (env : Environment) (declName : Name) : Option NameEntry :=
  (nameRegistryExt.getState env).byDecl[declName]?

/-- Return all domain extensionality/splitting lemmas registered with `@[distill_ext]`. -/
def getDistillExtLemmas (env : Environment) : Array Name :=
  extRegistryExt.getState env

/-- Return all notation/typeclass heads registered to unfold alongside `declName`. -/
def getUnfoldAliases (env : Environment) (declName : Name) : Array Name :=
  (unfoldAliasExt.getState env).getD declName #[]

/-- Reverse-lookup a registered `@[distill_name]` definition from a notation/typeclass head
(e.g. `HasSubset.Subset` → `Distill.Set.Subset`, `Inter.inter` → `Distill.Set.Intersection`,
`SDiff.sdiff` → `Distill.Set.Diff`), ignoring overly generic heads like `Membership.mem`. -/
def findDeclByUnfoldHead? (env : Environment) (head : Name) : Option (Name × String) :=
  if head == `Membership.mem then none
  else
    let m := unfoldAliasExt.getState env
    let found := m.fold (init := #[]) fun acc declName heads =>
      if heads.contains head then
        match findByDecl? env declName with
        | some e => acc.push (e.declName, e.phrase)
        | none => acc
      else acc
    let sorted := found.qsort fun a b => a.1.toString < b.1.toString
    sorted[0]?

/-- Classify a Lean declaration into `ConceptKind` using `Meta.isProp` for axioms. -/
def classifyDeclKindM (declName : Name) : CoreM ConceptKind := do
  let env ← getEnv
  match env.find? declName with
  | some (.thmInfo _) => return .theorem
  | some (.inductInfo _) => return .type
  | some (.defnInfo info) =>
    if info.type.isSort then return .type else return .definition
  | some (.axiomInfo info) =>
    let isP ← try Meta.MetaM.run' (Meta.isProp info.type) catch _ => pure false
    if isP then return .theorem else return .definition
  | _ => return .definition

/-- Register a `distill_name` entry, throwing an error if the phrase (or optional plural)
is already registered for a different declaration in the current environment. -/
def registerDistillName (declName : Name) (phrase : String)
    (plural? : Option String := none) (kind? : Option ConceptKind := none) : CoreM Unit := do
  let env ← getEnv
  let st := nameRegistryExt.getState env
  let key := normalizePhrase phrase
  if let some existing := st.byPhrase[key]? then
    if existing.declName != declName then
      throwError "duplicate distill_name '{phrase}': already registered for '{existing.declName}'"
  if let some pl := plural? then
    let plKey := normalizePhrase pl
    if let some existing := st.byPhrase[plKey]? then
      if existing.declName != declName then
        throwError
          "duplicate distill_name plural '{pl}': already registered for '{existing.declName}'"
  let kind ←
    match kind? with
    | some k => pure k
    | none => classifyDeclKindM declName
  nameRegistryExt.add { declName, phrase := phrase.trimAscii.toString, plural?, kind }


/-! ## Notation & LaTeX Registry -/

/-- Indexed state of `notationRegistryExt`. -/
structure NotationRegistryState where
  byDecl : Std.HashMap Name (Array NotationEntry) := {}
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
      { byDecl, bySymbol, latexOverride }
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
  let info ← env.find? instDecl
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
    match env.find? n with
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

/-- Collect all active notations for `DocumentInspection.notations` (built-in Lean logic +
registered `notationRegistryExt` entries, with explicit `@[distill_latex]` overrides taking
precedence). -/
def collectAllNotations
    (env : Environment) (extra : Array NotationEntry := #[]) : Array NotationEntry := Id.run do
  let st := notationRegistryExt.getState env
  let mut bySym : Std.HashMap String NotationEntry := {}
  for e in builtinLogicNotations do
    bySym := bySym.insert e.symbol e
  for e in extra do
    if !e.symbol.isEmpty then
      let ov? := st.latexOverride[e.declName.toName]?
      let e' :=
        match ov? with
        | some tpl => { e with latex := tpl, isTemplate := hasTemplatePlaceholder tpl }
        | none => e
      bySym := bySym.insert e'.symbol e'
  for (_, entries) in st.byDecl.toList do
    for e in entries do
      if !e.symbol.isEmpty then
        bySym := bySym.insert e.symbol e
  -- Also include any decl-only template overrides (e.g. `@[distill_latex "\overline{#1}"]`
  -- on a named function).
  let mut out : Array NotationEntry := bySym.toList.toArray.map (·.2)
  for (_, entries) in st.byDecl.toList do
    for e in entries do
      if e.symbol.isEmpty then
        out := out.push e
  out

/-- Look up all registered notations attached to a specific declaration. -/
def getNotationsForDecl (env : Environment) (declName : Name) : Array NotationEntry :=
  (notationRegistryExt.getState env).byDecl.getD declName #[]

/-- Look up an explicit LaTeX override for a declaration if present. -/
def getLatexOverride? (env : Environment) (declName : Name) : Option String :=
  (notationRegistryExt.getState env).latexOverride[declName]?

/-- One word of ordinary English, whatever Lean uses it for: `open`, `closed-open` and `Hölder's`
are not Lean identifiers. The words in `except` are left for what follows. -/
def englishWordFn (sameLine : Bool) (except : List String) : Parser.ParserFn := fun c s => Id.run do
  let isWordChar (ch : Char) : Bool :=
    isIdRest ch || (0xC0 ≤ ch.val && ch.val ≤ 0x24F && ch != '×' && ch != '÷')
  let start := s.pos
  let mut pos := start
  while pos < c.endPos do
    let ch := c.get pos
    let next := c.next pos
    if isWordChar ch || (ch == '-' && start < pos && next < c.endPos && isWordChar (c.get next)) then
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

open PrettyPrinter in
@[combinator_parenthesizer englishWord, combinator_parenthesizer englishTitleWord,
  combinator_parenthesizer englishDefTitleWord]
def englishWord.parenthesizer : Parenthesizer := Parenthesizer.visitToken
open PrettyPrinter in
@[combinator_formatter englishWord, combinator_formatter englishTitleWord,
  combinator_formatter englishDefTitleWord]
def englishWord.formatter : Formatter := Formatter.visitAtom Name.anonymous

/-- A word of `@[distill_name subset property of intersection]`. -/
declare_syntax_cat distill_attr_word
syntax ident : distill_attr_word
syntax englishWord : distill_attr_word

syntax (name := distillNameAttr) "distill_name " distill_attr_word+ : attr
syntax (name := distillLemmaAttr) "distill_lemma" : attr
syntax (name := distillExtAttr) "distill_ext" : attr
syntax (name := distillUnfoldAttr) "distill_unfold " ident+ : attr
syntax (name := distillLatexAttr) "distill_latex " str : attr
syntax (name := distillNotationAttr) "distill_notation " str ("," str)? : attr

private def attrWordToString (stx : Syntax) : String :=
  let raw := stx.reprint.getD ""
  raw.trimAscii.toString

initialize registerBuiltinAttribute {
  name := `distillNameAttr
  descr := "Register an English mathematical name for a Lean definition, type, or theorem."
  add := fun declName stx _kind => do
    match stx with
    | `(attr| distill_name $words*) =>
      let parts := words.map (fun w => attrWordToString w.raw)
      let phrase := String.intercalate " " parts.toList
      registerDistillName declName phrase
    | _ => throwError "invalid @[distill_name] attribute syntax"
}

initialize registerBuiltinAttribute {
  name := `distillLemmaAttr
  descr := "Register a domain lemma for Distill's controlled proof automation."
  add := fun declName _stx _kind => do
    lemmaRegistryExt.add declName
}

initialize registerBuiltinAttribute {
  name := `distillExtAttr
  descr := "Register a domain extensionality/splitting lemma for Distill."
  add := fun declName _stx _kind => do
    extRegistryExt.add declName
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

private def escapeLatexIdent (s : String) : String :=
  let cs := s.toList
  let fallback :=
    let esc := s.replace "_" "\\_"
    let isAsciiIdent :=
      s.length > 1 && cs.all (fun ch => ch.isAlphanum || ch == '_' || ch == '.' || ch == '\'')
    if isAsciiIdent then s!"\\mathrm\{{esc}}" else esc
  match cs with
  | c :: rest =>
    if c.isAlpha && !rest.isEmpty then
      let body :=
        match rest with
        | '_' :: r => r
        | r => r
      let digits := body.takeWhile (·.isDigit)
      let primes := body.drop digits.length
      if !digits.isEmpty && primes.all (· == '\'') then
        s!"{c}_\{{String.ofList digits}}{String.ofList primes}"
      else fallback
    else fallback
  | [] => ""

private def applyLatexTemplate (tpl : String) (a1 : String) (a2 : String := "") : String :=
  let rec go (cs : List Char) (acc : String) : String :=
    match cs with
    | '#' :: '1' :: rest => go rest (acc ++ a1)
    | '#' :: '2' :: rest => go rest (acc ++ a2)
    | c :: rest => go rest (acc.push c)
    | [] => acc
  go tpl.toList ""

def findNotationForConst
    (notations : Array NotationEntry) (c : Name) : Option NotationEntry :=
  let s := toString c
  notations.find? (fun n => n.declName == s || n.headConst? == some s)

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

/-- Render an elaborated Lean `Expr` directly to LaTeX using the active notation registry
(including `#1`/`#2` templates, infix/prefix/postfix/constant notations, and built-in connectives). -/
partial def exprToLatex (e : Expr) (outerPrec : Nat := 0) : MetaM String := do
  let e ← instantiateMVars e
  let env ← getEnv
  let notations := collectAllNotations env
  let rec go (e : Expr) (outerPrec : Nat) : MetaM String := do
    let e := e.consumeMData
    match e with
    | .fvar fv =>
      match (← getLCtx).find? fv with
      | some ld => return escapeLatexIdent (toString ld.userName.eraseMacroScopes)
      | none => return "x"
    | .lit (.natVal n) => return toString n
    | .lit (.strVal s) => return "\\text{" ++ s ++ "}"
    | .const c _ =>
      if c == ``sorryAx then return "\\text{?}"
      if let some entry := findNotationForConst notations c then
        if entry.fixity == "constant" || (!entry.isTemplate && !entry.latex.isEmpty) then
          return entry.latex
      let short := c.eraseMacroScopes
      if short == `False then return "\\bot"
      if short == `True then return "\\top"
      return escapeLatexIdent (toString short)
    | .forallE n ty body _ =>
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
      let fn := e.getAppFn.consumeMData
      let args := e.getAppArgs
      if e.isAppOfArity ``OfNat.ofNat 3 then return ← go args[1]! outerPrec
      if e.isAppOfArity ``Not 1 && args[0]!.isAppOfArity ``Membership.mem 5 then
        let mem := args[0]!.getAppArgs
        return wrapPrec s!"{← go mem[4]! 51} \\notin {← go mem[3]! 51}" 50 outerPrec
      if let .const c _ := fn then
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
        let isCtor := (env.find? c |>.map (fun ci => ci matches .ctorInfo _) |>.getD false)
        if args.size >= 2 && isCtor then
          if let .lam n ty body _ := args[args.size - 1]!.consumeMData then
            let hasMem ←
              try
                let memApp ← mkAppOptM ``Membership #[some ty, some (← inferType e)]
                let _ ← synthInstance memApp
                pure true
              catch _ => pure false
            if hasMem then
              let vName := escapeLatexIdent (toString n.eraseMacroScopes)
              return ← withLocalDeclD n ty fun fv => do
                let b ← go (body.instantiate1 fv) 0
                return s!"\\\{{vName} \\mid {b}\\}"
        -- Check notation registry (custom templates, Sets.lean, user defs, typeclass heads)
        if let some entry := findNotationForConst notations c then
          let exArgs ← try explicitArgsOf fn args catch _ => pure args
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
            let a1 ← go exArgs[exArgs.size - 2]! entry.precedence
            let a2 ← go exArgs[exArgs.size - 1]! (entry.precedence + 1)
            return wrapPrec s!"{a1} {entry.latex} {a2}" entry.precedence outerPrec
          else if entry.fixity == "prefix" && exArgs.size >= 1 then
            let a1 ← go exArgs[exArgs.size - 1]! entry.precedence
            return wrapPrec s!"{entry.latex} {a1}" entry.precedence outerPrec
          else if entry.fixity == "postfix" && exArgs.size >= 1 then
            let a1 ← go exArgs[exArgs.size - 1]! entry.precedence
            return wrapPrec s!"{a1} {entry.latex}" entry.precedence outerPrec
        -- Standard arithmetic / order typeclasses
        let exArgs ← try explicitArgsOf fn args catch _ => pure #[]
        if exArgs.size >= 2 then
          let op? : Option (String × Nat) :=
            if c == ``HAdd.hAdd || c == ``Add.add then some ("+", 65)
            else if c == ``HSub.hSub || c == ``Sub.sub then some ("-", 65)
            else if c == ``HMul.hMul || c == ``Mul.mul then some ("\\cdot", 70)
            else if c == ``HDiv.hDiv || c == ``Div.div then some ("/", 70)
            else if c == ``LE.le then some ("\\le", 50)
            else if c == ``LT.lt then some ("<", 50)
            else if c == ``HasSubset.Subset then some ("\\subseteq", 50)
            else if c == ``Inter.inter then some ("\\cap", 70)
            else if c == ``Union.union then some ("\\cup", 65)
            else if c == ``SDiff.sdiff then some ("\\setminus", 70)
            else none
          if let some (op, prec) := op? then
            let a1 ← go exArgs[exArgs.size - 2]! prec
            let a2 ← go exArgs[exArgs.size - 1]! (prec + 1)
            return wrapPrec s!"{a1} {op} {a2}" prec outerPrec
        -- General function application
        if !exArgs.isEmpty then
          let fnStr := escapeLatexIdent (toString c.eraseMacroScopes)
          let argStrs ← exArgs.mapM (go · 0)
          return wrapPrec s!"{fnStr}({String.intercalate ", " argStrs.toList})" 85 outerPrec
      -- Fallback for non-const app (e.g., f x where f is a local fvar)
      let fnStr ← go fn 85
      let exArgs ← try explicitArgsOf fn args catch _ => pure args
      if exArgs.isEmpty then return fnStr
      let argStrs ← exArgs.mapM (go · 0)
      return wrapPrec s!"{fnStr}({String.intercalate ", " argStrs.toList})" 85 outerPrec
    | _ =>
      let s := (← ppExpr e).pretty
      return escapeLatexIdent s
  go e outerPrec

end Distill.Core
