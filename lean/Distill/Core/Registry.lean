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

open Lean

inductive ConceptKind where
  | type
  | structure_
  | inductive_
  | definition
  | theorem
  | lemma_
  | example_
  deriving Inhabited, Repr, BEq, DecidableEq

structure NameEntry where
  declName : Name
  phrase : String
  plural? : Option String := none
  kind : ConceptKind := .definition
  deriving Inhabited, Repr, BEq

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
      let byDecl := if st.byDecl.contains entry.declName then st.byDecl else st.byDecl.insert entry.declName entry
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

initialize unfoldAliasExt : SimpleScopedEnvExtension (Name × Array Name) (Std.HashMap Name (Array Name)) ←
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
  st.byPhrase[key]? <|> st.byPhrase[singularizeNoun key]?

/-- Look up a registered entry by Lean declaration name. -/
def findByDecl? (env : Environment) (declName : Name) : Option NameEntry :=
  (nameRegistryExt.getState env).byDecl[declName]?

/-- Return all lemmas registered with `@[distill_lemma]`. -/
def getDistillLemmas (env : Environment) : Array Name :=
  lemmaRegistryExt.getState env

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

/-- Pure fallback classification when `CoreM` is unavailable. -/
def classifyDeclKind (env : Environment) (declName : Name) : ConceptKind :=
  match env.find? declName with
  | some (.thmInfo _) => .theorem
  | some (.inductInfo _) => .type
  | some (.defnInfo info) =>
    if info.type.isSort then .type else .definition
  | _ => .definition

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
        throwError "duplicate distill_name plural '{pl}': already registered for '{existing.declName}'"
  let kind ← match kind? with
    | some k => pure k
    | none => classifyDeclKindM declName
  nameRegistryExt.add { declName, phrase := phrase.trimAscii.toString, plural?, kind }


/-! ## Notation & LaTeX Registry -/

structure NotationRegistryState where
  byDecl : Std.HashMap Name (Array NotationEntry) := {}
  bySymbol : Std.HashMap String NotationEntry := {}
  latexOverride : Std.HashMap Name String := {}
  deriving Inhabited

/-- Derive default LaTeX from a Lean notation symbol when no explicit `@[distill_latex]` template is set. -/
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

def hasTemplatePlaceholder (tpl : String) : Bool :=
  (tpl.splitOn "#1").length > 1 || (tpl.splitOn "#2").length > 1

initialize notationRegistryExt : SimpleScopedEnvExtension (Name × NotationEntry) NotationRegistryState ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun st (declName, entry) =>
      let prev := st.byDecl.getD declName #[]
      let filtered := prev.filter (·.symbol != entry.symbol)
      let byDecl := st.byDecl.insert declName (filtered.push entry)
      let bySymbol := if entry.symbol.isEmpty then st.bySymbol else st.bySymbol.insert entry.symbol entry
      let latexOverride :=
        if entry.isTemplate || entry.symbol.isEmpty then st.latexOverride.insert declName entry.latex
        else st.latexOverride
      { byDecl, bySymbol, latexOverride }
  }

/-- Register a notation (and optional explicit LaTeX template) for `declName`. -/
def registerDistillNotation (declName : Name) (symbol : String)
    (latex? : Option String := none) (fixity : String := "infix")
    (precedence : Nat := 65) (headConst? : Option Name := none) : CoreM Unit := do
  let sym := symbol.trimAscii.toString
  let existingOverride := (notationRegistryExt.getState (← getEnv)).latexOverride[declName]?
  let rawLatex := match latex? with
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

/-- Register an explicit LaTeX template override (e.g. `#1 \cap #2`, `\overline{#1}`, `\frac{#1}{#2}`)
for `declName`. Updates any already-registered notation entries for `declName` as well. -/
def registerDistillLatex (declName : Name) (latexTemplate : String) : CoreM Unit := do
  let env ← getEnv
  let st := notationRegistryExt.getState env
  let existing := st.byDecl.getD declName #[]
  if existing.isEmpty then
    notationRegistryExt.add (declName, {
      declName := declName.toString
      symbol := ""
      latex := latexTemplate
      fixity := if (latexTemplate.splitOn "#2").length > 1 then "infix" else if (latexTemplate.splitOn "#1").length > 1 then "prefix" else "constant"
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
private partial def collectInstanceTargets (env : Environment) (e : Expr) (acc : Array Name) : Array Name :=
  match e with
  | .const n _ =>
    let s := n.toString
    if s.startsWith "Lean." || s.startsWith "Init." || n == `Inter.mk || n == `Union.mk ||
       n == `HasSubset.mk || n == `SDiff.mk || n == `EmptyCollection.mk || n == `Membership.mk ||
       n == `Add.mk || n == `HAdd.mk || n == `Mul.mk || n == `HMul.mk || n == `Sub.mk || n == `Div.mk ||
       n == `LE.mk || n == `LT.mk || n == `Neg.mk || n == `Pow.mk || n == `HPow.mk then
      acc
    else if acc.contains n then acc else acc.push n
  | .app f a => collectInstanceTargets env a (collectInstanceTargets env f acc)
  | .lam _ _ b _ => collectInstanceTargets env b acc
  | .letE _ _ v b _ => collectInstanceTargets env b (collectInstanceTargets env v acc)
  | .proj _ _ s => collectInstanceTargets env s acc
  | .mdata _ b => collectInstanceTargets env b acc
  | _ => acc

/-- Inspect a Lean `instance` declaration and, if it implements a known notation typeclass
(e.g. `Inter (Set α)`), return `(targetDeclName, NotationEntry)` attached to the underlying
definition (`Set.Intersection`). -/
def detectInstanceNotation? (env : Environment) (instDecl : Name) : Option (Name × NotationEntry) := do
  let info ← env.find? instDecl
  let rec targetClass : Expr → Name
    | .forallE _ _ b _ => targetClass b
    | e => e.getAppFn.constName
  let cls := targetClass info.type
  let (sym, fixity, prec, headConst) ← typeclassNotationSpec? cls
  let val ← info.value?
  let targets := collectInstanceTargets env val #[]
  -- Prefer a non-projection `def` target (so `Set.Subset`/`Set.Union`/etc. beat the carrier type `Set`),
  -- falling back to a registered structure/inductive (e.g. `Set` for `Membership`).
  let isUserDef (n : Name) : Bool :=
    !env.isProjectionFn n && match env.find? n with | some (.defnInfo _) => true | _ => false
  let picked? :=
    targets.find? (fun n => isUserDef n && (findByDecl? env n).isSome)
    <|> targets.find? isUserDef
    <|> targets.find? (fun n => (findByDecl? env n).isSome)
    <|> targets.back?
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

/-- Core logic/quantifier/relation notations that are always part of Lean's built-in notation layer. -/
def builtinLogicNotations : Array NotationEntry := #[
  { declName := "Not", symbol := "¬", latex := "\\neg", fixity := "prefix", precedence := 40, headConst? := some "Not" },
  { declName := "And", symbol := "∧", latex := "\\land", fixity := "infix", precedence := 35, headConst? := some "And" },
  { declName := "Or", symbol := "∨", latex := "\\lor", fixity := "infix", precedence := 30, headConst? := some "Or" },
  { declName := "Iff", symbol := "↔", latex := "\\leftrightarrow", fixity := "infix", precedence := 20, headConst? := some "Iff" },
  { declName := "Imp", symbol := "→", latex := "\\to", fixity := "infix", precedence := 25 },
  { declName := "Ne", symbol := "≠", latex := "\\neq", fixity := "infix", precedence := 50, headConst? := some "Ne" },
  { declName := "LE.le", symbol := "≤", latex := "\\le", fixity := "infix", precedence := 50, headConst? := some "LE.le" },
  { declName := "GE.ge", symbol := "≥", latex := "\\ge", fixity := "infix", precedence := 50, headConst? := some "GE.ge" },
  { declName := "Forall", symbol := "∀", latex := "\\forall", fixity := "prefix", precedence := 10 },
  { declName := "Exists", symbol := "∃", latex := "\\exists", fixity := "prefix", precedence := 10, headConst? := some "Exists" },
  { declName := "Membership.mem", symbol := "∈", latex := "\\in", fixity := "infix", precedence := 50, headConst? := some "Membership.mem" },
  { declName := "NotMem", symbol := "∉", latex := "\\notin", fixity := "infix", precedence := 50 },
  { declName := "HasSubset.Subset", symbol := "⊆", latex := "\\subseteq", fixity := "infix", precedence := 50, headConst? := some "HasSubset.Subset" },
  { declName := "Inter.inter", symbol := "∩", latex := "\\cap", fixity := "infix", precedence := 70, headConst? := some "Inter.inter" },
  { declName := "Union.union", symbol := "∪", latex := "\\cup", fixity := "infix", precedence := 65, headConst? := some "Union.union" },
  { declName := "EmptyCollection.emptyCollection", symbol := "∅", latex := "\\emptyset", fixity := "constant", precedence := 100, headConst? := some "EmptyCollection.emptyCollection" },
  { declName := "SDiff.sdiff", symbol := "\\", latex := "\\setminus", fixity := "infix", precedence := 70, headConst? := some "SDiff.sdiff" },
  { declName := "Prod", symbol := "×", latex := "\\times", fixity := "infix", precedence := 35, headConst? := some "Prod" },
  { declName := "Function.comp", symbol := "∘", latex := "\\circ", fixity := "infix", precedence := 90, headConst? := some "Function.comp" }
]

/-- Collect all active notations for `DocumentInspection.notations` (built-in Lean logic +
registered `notationRegistryExt` entries, with explicit `@[distill_latex]` overrides taking precedence). -/
def collectAllNotations (env : Environment) (extra : Array NotationEntry := #[]) : Array NotationEntry := Id.run do
  let st := notationRegistryExt.getState env
  let mut bySym : Std.HashMap String NotationEntry := {}
  for e in builtinLogicNotations do
    bySym := bySym.insert e.symbol e
  for e in extra do
    if !e.symbol.isEmpty then
      let ov? := st.latexOverride[e.declName.toName]?
      let e' := match ov? with
        | some tpl => { e with latex := tpl, isTemplate := hasTemplatePlaceholder tpl }
        | none => e
      bySym := bySym.insert e'.symbol e'
  for (_, entries) in st.byDecl.toList do
    for e in entries do
      if !e.symbol.isEmpty then
        bySym := bySym.insert e.symbol e
  -- Also include any decl-only template overrides (e.g. `@[distill_latex "\overline{#1}"]` on a named function)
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

/-- Syntax for multi-word unquoted `@[distill_name subset property of intersection]`.
Only already-reserved Lean keywords are listed alongside `ident`; ordinary English words
(`a`, `the`, `of`, etc.) stay non-reserved so they never shadow variable names. -/
declare_syntax_cat distill_attr_word
syntax ident : distill_attr_word
syntax "in" : distill_attr_word
syntax "for" : distill_attr_word
syntax "by" : distill_attr_word
syntax "with" : distill_attr_word
syntax "from" : distill_attr_word
syntax "to" : distill_attr_word
syntax "if" : distill_attr_word
syntax "then" : distill_attr_word
syntax "where" : distill_attr_word
syntax "do" : distill_attr_word
syntax "notation" : distill_attr_word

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
  descr := "Register an explicit LaTeX template (e.g. `#1 \\cap #2`, `\\overline{#1}`) for a Distill definition."
  add := fun declName stx _kind => do
    match stx with
    | `(attr| distill_latex $s:str) =>
      registerDistillLatex declName s.getString
    | _ => throwError "invalid @[distill_latex] attribute syntax"
}

initialize registerBuiltinAttribute {
  name := `distillNotationAttr
  descr := "Register a notation symbol (and optional explicit LaTeX template) for a Distill definition."
  add := fun declName stx _kind => do
    match stx with
    | `(attr| distill_notation $sym:str, $tpl:str) =>
      registerDistillNotation declName sym.getString (some tpl.getString)
    | `(attr| distill_notation $sym:str) =>
      registerDistillNotation declName sym.getString none
    | _ => throwError "invalid @[distill_notation] attribute syntax"
}

end Distill.Core
