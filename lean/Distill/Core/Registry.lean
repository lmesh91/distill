import Lean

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
  | definition
  | theorem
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

end Distill.Core
