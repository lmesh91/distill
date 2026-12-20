import Lean
import Distill.Core.Registry
import Distill.Core.Document
import Distill.English.Syntax
import Distill.English.Tactics

/-!
# Distill English Declaration Commands

Elaborates English declarations directly into genuine Lean 4 declarations:
- `distill theorem` / `distill lemma` / `distill example`
- `distill def` (with inline notation / LaTeX templates, term/where/pattern-match bodies)
- `distill structure` (with fields and optional notation)
- `distill inductive` (with constructors)

All definitions, structures, inductives, and their notations are elaborated as real Lean
declarations and registered in `Distill.Core.Registry`, so theorems later in the same file
can immediately use them.
-/

namespace Distill.English

open Lean Meta Elab Command Distill.Core

/-- Extract variable identifier names from a `distill_var_list` node. -/
partial def extractVarList (stx : Syntax) : Array Ident :=
  if stx.isOfKind ``dvlSingle then
    #[⟨stx[0]⟩]
  else if stx.isOfKind ``dvlMore then
    #[⟨stx[0]⟩] ++ extractVarList stx[2]
  else
    #[]

/-- Extract a space-joined phrase from a `distill_title_word+` node. -/
private def extractTitlePhrase (stx : Syntax) : String :=
  let parts := stx.getArgs.map fun w => (w.reprint.getD "").trimAscii.toString
  String.intercalate " " (parts.toList.filter (fun w => !w.isEmpty))

/-- Convert an English title (`subset property of intersection`) into a valid Lean identifier
(`subset_property_of_intersection`). Preserves dotted names (`Set.Union`). -/
def titleToDeclName (title : String) (preserveSingleCase : Bool := false) : Name :=
  let words := title.trimAscii.toString.splitOn " " |>.filter (fun w => !w.isEmpty)
  match words with
  | [single] =>
    if (single.splitOn ".").length > 1 then
      (single.splitOn ".").foldl (init := Name.anonymous) fun acc seg =>
        if seg.isEmpty then acc else Name.str acc seg
    else if preserveSingleCase then
      let clean := String.ofList (single.toList.filter fun c => c.isAlphanum || c == '_' || c == '\'')
      Name.mkSimple (if clean.isEmpty then "distill_decl" else clean)
    else
      let clean := String.ofList (single.toLower.toList.filter fun c => c.isAlphanum || c == '_')
      Name.mkSimple (if clean.isEmpty then "distill_thm" else clean)
  | _ =>
    let clean := words.map fun w =>
      String.ofList (w.toLower.toList.filter fun c => c.isAlphanum || c == '_')
    let slug := String.intercalate "_" (clean.filter (fun w => !w.isEmpty))
    Name.mkSimple (if slug.isEmpty then "distill_thm" else slug)

/-- Convert a `distill_prop` syntax node into a Lean `term` syntax node. -/
private partial def extractVarListStmt (s : Syntax) : Array Ident :=
  if s.isOfKind ``dvlSingle then #[⟨s[0]⟩]
  else if s.isOfKind ``dvlMore then #[⟨s[0]⟩] ++ extractVarListStmt s[2]
  else #[]

partial def stmtPropToTerm (p : Syntax) : CommandElabM (TSyntax `term) := do
  if p.isOfKind choiceKind && p.getNumArgs > 0 then
    return ← stmtPropToTerm p[0]
  if p.isOfKind ``dpIf then
    let lhs ← stmtPropToTerm p[1]
    let rhsT ← stmtPropToTerm p[4]
    `($lhs → $rhsT)
  else if p.isOfKind ``dpForEveryTyped then
    let body ← stmtPropToTerm p[6]
    let tyWord := (p[3].reprint.getD "").trimAscii.toString.toLower
    let tyOpt? : Option (TSyntax `term) ←
      if tyWord == "natural number" || tyWord == "natural numbers" then some <$> `(Nat)
      else if tyWord == "integer" || tyWord == "integers" then some <$> `(Int)
      else if tyWord == "proposition" || tyWord == "propositions" then some <$> `(Prop)
      else pure none
    (extractVarListStmt p[4]).reverse.foldlM (init := body) fun acc v =>
      match tyOpt? with
      | some ty => `(∀ ($v:ident : $ty), $acc)
      | none => `(∀ $v:ident, $acc)
  else if p.isOfKind ``dpForEvery then
    let body ← stmtPropToTerm p[4]
    (extractVarListStmt p[2]).reverse.foldlM (init := body) fun acc v => `(∀ $v:ident, $acc)
  else if p.isOfKind ``dpExists then
    let xId : Ident := ⟨p[4]⟩
    let body ← stmtPropToTerm p[7]
    `(∃ $xId:ident, $body)
  else if p.isOfKind ``dpImplies then
    let lhs : TSyntax `term := ⟨p[0]⟩
    let rhsT ← stmtPropToTerm p[2]
    `($lhs → $rhsT)
  else if p.isOfKind ``dpWhenever then
    let lhs : TSyntax `term := ⟨p[0]⟩
    let rhsT ← stmtPropToTerm p[2]
    `($rhsT → $lhs)
  else if p.isOfKind ``dpAnd then
    let lhs : TSyntax `term := ⟨p[0]⟩
    let rhsT ← stmtPropToTerm p[4]
    `($lhs ∧ $rhsT)
  else if p.isOfKind ``dpOr then
    let lhs : TSyntax `term := ⟨p[1]⟩
    let rhsT ← stmtPropToTerm p[4]
    `($lhs ∨ $rhsT)
  else if p.isOfKind ``dpBothAnd then
    let lhs : TSyntax `term := ⟨p[1]⟩
    let rhsT ← stmtPropToTerm p[4]
    `($lhs ∧ $rhsT)
  else if p.isOfKind ``dpBelongs then
    let xT : TSyntax `term := ⟨p[0]⟩
    let sT : TSyntax `term := ⟨p[3]⟩
    `($xT ∈ $sT)
  else if p.isOfKind ``dpNotBelongs then
    let xT : TSyntax `term := ⟨p[0]⟩
    let sT : TSyntax `term := ⟨p[5]⟩
    `($xT ∉ $sT)
  else if p.isOfKind ``dpExistsIn then
    let xId : Ident := ⟨p[4]⟩
    let sT : TSyntax `term := ⟨p[6]⟩
    if p[7].getNumArgs >= 3 then
      let body ← stmtPropToTerm p[7][2]
      `(∃ $xId:ident, $xId ∈ $sT ∧ $body)
    else
      `(∃ $xId:ident, $xId ∈ $sT)
  else if p.isOfKind ``dpExistsBelongs then
    let sT : TSyntax `term := ⟨p[6]⟩
    let xId := mkIdent `x
    `(∃ $xId:ident, $xId ∈ $sT)
  else if p.isOfKind ``dpAndChain then
    let a : TSyntax `term := ⟨p[0]⟩
    let b : TSyntax `term := ⟨p[2]⟩
    let c ← stmtPropToTerm p[5]
    `($a ∧ $b ∧ $c)
  else if p.isOfKind ``dpTerm then
    return ⟨p[0]⟩
  else
    throwErrorAt p "unsupported proposition in declaration statement"

/-- Build a Lean `bracketedBinder` list from `distill_stmt_line` nodes and optional conclusion. -/
private def lowerStatementLinesOpt (lines : Array Syntax) (explicitBinders : Bool := false) :
    CommandElabM (Array (TSyntax `Lean.Parser.Term.bracketedBinder) × Option (TSyntax `term)) := do
  let env ← getEnv
  let mut binders : Array (TSyntax `Lean.Parser.Term.bracketedBinder) := #[]
  let mut needsElemType := false
  let mut conclusion? : Option (TSyntax `term) := none
  let mut hypIdx : Nat := 1

  let rec countLeadingTypeParams : Expr → Nat
    | .forallE _ dom body _ =>
      if dom.isSort && !dom.isProp then 1 + countLeadingTypeParams body else 0
    | _ => 0
  let typeParamArity (declName : Name) : Nat :=
    match env.find? declName with
    | some info => countLeadingTypeParams info.type
    | none => 0

  for line in lines do
    if line.isOfKind ``dsLetType then
      let nounStr := extractTitlePhrase line[4]
      if nounStr.toLower == "element" || nounStr.toLower == "elements" then
        needsElemType := true
      else if let some entry := findByPhrase? env nounStr then
        if typeParamArity entry.declName >= 1 then
          needsElemType := true

  if needsElemType then
    let alphaId := mkIdent `α
    let alphaBinder ← `(bracketedBinder| {$alphaId : Type _})
    binders := binders.push alphaBinder

  for line in lines do
    if line.isOfKind ``dsLetType then
      let vars := line[1]
      let ids := extractVarList vars
      let nounStr := extractTitlePhrase line[4]
      if nounStr.toLower == "element" || nounStr.toLower == "elements" then
        let alphaId := mkIdent `α
        let b ← if explicitBinders then `(bracketedBinder| ($ids* : $alphaId))
                 else `(bracketedBinder| {$ids* : $alphaId})
        binders := binders.push b
        continue
      let some entry := findByPhrase? env nounStr
        | throwErrorAt line[4] "unknown mathematical object type '{nounStr}' (register with @[distill_name])"
      let arity := typeParamArity entry.declName
      let tyTerm : TSyntax `term ←
        if arity == 0 then
          `($(mkIdent entry.declName))
        else if arity == 1 then
          let alphaId := mkIdent `α
          `($(mkIdent entry.declName) $alphaId)
        else
          let alphaId := mkIdent `α
          let mut t : TSyntax `term ← `($(mkIdent entry.declName) $alphaId)
          for _ in [1:arity] do
            t ← `($t _)
          pure t
      let b ← if explicitBinders then `(bracketedBinder| ($ids* : $tyTerm))
               else `(bracketedBinder| {$ids* : $tyTerm})
      binders := binders.push b
    else if line.isOfKind ``dsLetTyped then
      let vars := line[1]
      let ty : TSyntax `term := ⟨line[3]⟩
      let ids := extractVarList vars
      let b ← `(bracketedBinder| ($ids* : $ty))
      binders := binders.push b
    else if line.isOfKind ``dsSuppose then
      let facts := line[2]
      let items := extractFactList facts
      for item in items do
        let hId := mkIdent (Name.mkSimple s!"h{hypIdx}")
        hypIdx := hypIdx + 1
        let itemInner := if item.isOfKind choiceKind && item.getNumArgs > 0 then
          (item.getArgs.find? (·.isOfKind ``dflExists)).getD item[0]
        else item
        let itemTerm : TSyntax `term ←
          if itemInner.isOfKind ``dflExists then
            let xId : Ident := ⟨itemInner[4]⟩
            let body ← stmtPropToTerm itemInner[7]
            `(Exists fun $xId => $body)
          else
            pure ⟨item⟩
        let b ← `(bracketedBinder| ($hId : $itemTerm))
        binders := binders.push b
    else if line.isOfKind ``dsThen then
      let prop := line[1]
      conclusion? := some (← stmtPropToTerm prop)
    else
      throwErrorAt line "unsupported statement line in `distill` declaration"

  return (binders, conclusion?)

private def lowerStatementLines (lines : Array Syntax) :
    CommandElabM (Array (TSyntax `Lean.Parser.Term.bracketedBinder) × TSyntax `term) := do
  let (binders, concl?) ← lowerStatementLinesOpt lines
  let some concl := concl?
    | throwError "`distill` theorem/lemma/example is missing a conclusion (`Then ... .`)"
  return (binders, concl)

/-- Helper: build a 0-based `RpcSpan` from start and end syntax nodes. -/
private def mkRpcSpan? (fm : FileMap) (startStx endStx : Syntax) : Option RpcSpan := do
  let s ← startStx.getPos? (canonicalOnly := true)
  let e ← endStx.getTailPos? (canonicalOnly := true)
  let sp := fm.toPosition s
  let ep := fm.toPosition e
  return { startLine := sp.line - 1, startChar := sp.column, endLine := ep.line - 1, endChar := ep.column }

/-- Parse and elaborate a generated Lean command string. -/
private def elabCommandString (stx : Syntax) (src : String) : CommandElabM Unit := do
  let env ← getEnv
  match Parser.runParserCategory env `command src with
  | .error err => throwErrorAt stx "failed to elaborate generated Lean command `{src}`: {err}"
  | .ok cmdStx => elabCommand cmdStx

/-- Elaborate any `distill_notation_clause` nodes attached to a `distill def` or `distill structure`,
emitting real Lean notation commands and registering them in `notationRegistryExt`. -/
private def elabNotationClauses (shortName fullName : Name) (clauses : Array Syntax) : CommandElabM (Array String) := do
  let mut leanLines : Array String := #[]
  for cl in clauses do
    if cl.isOfKind ``dncInfix then
      let symStr : TSyntax `str := ⟨cl[1]⟩
      let sym := symStr.getString.trimAscii.toString
      let prec : Nat :=
        if cl[2].getNumArgs > 0 then (cl[2][2].isNatLit?).getD 65 else 65
      let latex? : Option String :=
        if cl[3].getNumArgs > 0 then some (⟨cl[3][2]⟩ : TSyntax `str).getString else none
      let escSym := sym.replace "\\" "\\\\"
      -- Detect explicit arity so 0-ary/1-ary constructors or defs work naturally with `notation "..."`
      let env ← getEnv
      let expArity : Nat := match env.find? fullName with
        | some ci =>
          let rec countExp : Expr → Nat
            | .forallE _ _ b bi => (if bi.isExplicit then 1 else 0) + countExp b
            | _ => 0
          countExp ci.type
        | none => 2
      let (cmdSrc, fixityStr) :=
        if expArity == 0 then (s!"notation \"{escSym}\" => {fullName}", "constant")
        else if expArity == 1 then (s!"prefix:{prec} \"{escSym}\" => {fullName}", "prefix")
        else (s!"infixl:{prec} \" {escSym} \" => {fullName}", "infix")
      elabCommandString cl cmdSrc
      liftCoreM (registerDistillNotation fullName sym latex? fixityStr prec (some fullName))
      leanLines := leanLines.push (cmdSrc.replace fullName.toString shortName.toString)
      if let some tpl := latex? then
        let escTpl := tpl.replace "\\" "\\\\"
        leanLines := leanLines.push s!"attribute [distill_latex \"{escTpl}\"] {shortName}"
    else if cl.isOfKind ``dncPrefix then
      let symStr : TSyntax `str := ⟨cl[2]⟩
      let sym := symStr.getString.trimAscii.toString
      let prec : Nat :=
        if cl[3].getNumArgs > 0 then (cl[3][2].isNatLit?).getD 75 else 75
      let latex? : Option String :=
        if cl[4].getNumArgs > 0 then some (⟨cl[4][2]⟩ : TSyntax `str).getString else none
      let escSym := sym.replace "\\" "\\\\"
      let cmdSrc := s!"prefix:{prec} \"{escSym}\" => {fullName}"
      elabCommandString cl cmdSrc
      liftCoreM (registerDistillNotation fullName sym latex? "prefix" prec (some fullName))
      leanLines := leanLines.push (cmdSrc.replace fullName.toString shortName.toString)
      if let some tpl := latex? then
        let escTpl := tpl.replace "\\" "\\\\"
        leanLines := leanLines.push s!"attribute [distill_latex \"{escTpl}\"] {shortName}"
    else if cl.isOfKind ``dncPostfix then
      let symStr : TSyntax `str := ⟨cl[2]⟩
      let sym := symStr.getString.trimAscii.toString
      let prec : Nat :=
        if cl[3].getNumArgs > 0 then (cl[3][2].isNatLit?).getD 85 else 85
      let latex? : Option String :=
        if cl[4].getNumArgs > 0 then some (⟨cl[4][2]⟩ : TSyntax `str).getString else none
      let escSym := sym.replace "\\" "\\\\"
      let cmdSrc := s!"postfix:{prec} \"{escSym}\" => {fullName}"
      elabCommandString cl cmdSrc
      liftCoreM (registerDistillNotation fullName sym latex? "postfix" prec (some fullName))
      leanLines := leanLines.push (cmdSrc.replace fullName.toString shortName.toString)
      if let some tpl := latex? then
        let escTpl := tpl.replace "\\" "\\\\"
        leanLines := leanLines.push s!"attribute [distill_latex \"{escTpl}\"] {shortName}"
    else if cl.isOfKind ``dncConst then
      let symStr : TSyntax `str := ⟨cl[1]⟩
      let sym := symStr.getString.trimAscii.toString
      let latex? : Option String :=
        if cl[2].getNumArgs > 0 then some (⟨cl[2][2]⟩ : TSyntax `str).getString else none
      let escSym := sym.replace "\\" "\\\\"
      let cmdSrc := s!"notation \"{escSym}\" => {fullName}"
      elabCommandString cl cmdSrc
      liftCoreM (registerDistillNotation fullName sym latex? "constant" 100 (some fullName))
      leanLines := leanLines.push (cmdSrc.replace fullName.toString shortName.toString)
      if let some tpl := latex? then
        let escTpl := tpl.replace "\\" "\\\\"
        leanLines := leanLines.push s!"attribute [distill_latex \"{escTpl}\"] {shortName}"
    else if cl.isOfKind ``dncLatexOnly then
      let ls : TSyntax `str := ⟨cl[1]⟩
      liftCoreM (registerDistillLatex fullName ls.getString)
      let escTpl := ls.getString.replace "\\" "\\\\"
      leanLines := leanLines.push s!"attribute [distill_latex \"{escTpl}\"] {shortName}"
  return leanLines

/-- Shared elaborator for `distill theorem` and `distill lemma`. -/
private def elabDistillTheoremLike (stx : Syntax) (role : String) (kind : ConceptKind) : CommandElabM Unit := do
  let titleWordsNode := stx[2]
  let stmtLinesNode := stx[3]
  let proofKw := stx[4]
  let tacs : TSyntax `Lean.Parser.Tactic.tacticSeq := ⟨stx[5]⟩
  let title := extractTitlePhrase titleWordsNode
  let shortName := titleToDeclName title
  let ns ← getCurrNamespace
  let fullName := ns ++ shortName
  let env ← getEnv
  let key := normalizePhrase title
  if let some existing := (nameRegistryExt.getState env).byPhrase[key]? then
    throwErrorAt titleWordsNode
      "duplicate distill_name '{title}': already registered for '{existing.declName}'"
  let fm ← getFileMap
  if let some hSpan := mkRpcSpan? fm stx proofKw then
    let bSpan? := mkRpcSpan? fm stx[5] stx[5]
    pushInfoLeaf (.ofCustomInfo {
      stx
      value := Dynamic.mk (DistillDeclMeta.mk fullName .english hSpan bSpan? (some role) none)
    })
  let (binders, concl) ← lowerStatementLines stmtLinesNode.getArgs
  let declId := mkIdent shortName
  let cmd ← `(command| theorem $declId:ident $binders* : $concl := by $tacs:tacticSeq)
  elabCommand cmd
  liftCoreM (registerDistillName fullName title (kind? := some kind))

/-- Elaborator for `distill theorem <title> <stmt_lines> proof <tacticSeq>`. -/
@[command_elab distillTheoremCmd] def elabDistillTheorem : CommandElab := fun stx =>
  elabDistillTheoremLike stx "theorem" .theorem

/-- Elaborator for `distill lemma <title> <stmt_lines> proof <tacticSeq>`. -/
@[command_elab distillLemmaCmd] def elabDistillLemma : CommandElab := fun stx =>
  elabDistillTheoremLike stx "lemma" .lemma_

/-- Elaborator for `distill example <stmt_lines> proof <tacticSeq>`. -/
@[command_elab distillExampleCmd] def elabDistillExample : CommandElab := fun stx => do
  let stmtLinesNode := stx[2]
  let proofKw := stx[3]
  let tacs : TSyntax `Lean.Parser.Tactic.tacticSeq := ⟨stx[4]⟩
  let fm ← getFileMap
  if let some hSpan := mkRpcSpan? fm stx proofKw then
    let bSpan? := mkRpcSpan? fm stx[4] stx[4]
    pushInfoLeaf (.ofCustomInfo {
      stx
      value := Dynamic.mk (DistillDeclMeta.mk `_example .english hSpan bSpan? (some "example") none)
    })
  let (binders, concl) ← lowerStatementLines stmtLinesNode.getArgs
  let cmd ← `(command| example $binders* : $concl := by $tacs:tacticSeq)
  elabCommand cmd

/-- Elaborator for `distill def <title> ...`. -/
@[command_elab distillDefCmd] def elabDistillDef : CommandElab := fun stx => do
  let titleWordsNode := stx[2]
  let rawBinders : Array (TSyntax `Lean.Parser.Term.bracketedBinder) :=
    stx[3].getArgs.map (⟨·⟩)
  let stmtLines := stx[4].getArgs
  let notationClauses := stx[5].getArgs ++ stx[7].getArgs ++ stx[9].getArgs
  let retTyOpt := stx[6]
  let bodyNode := stx[8]
  let title := extractTitlePhrase titleWordsNode
  let shortName := titleToDeclName title (preserveSingleCase := true)
  let ns ← getCurrNamespace
  let fullName := ns ++ shortName
  let (stmtBinders, _) ← lowerStatementLinesOpt stmtLines (explicitBinders := true)
  let allBinders := rawBinders ++ stmtBinders
  let declId := mkIdent shortName

  let retTy? : Option (TSyntax `term) :=
    if retTyOpt.getNumArgs >= 2 then some ⟨retTyOpt[1]⟩ else none

  let cmd ←
    if bodyNode.isOfKind ``ddbTerm then
      let rhs : TSyntax `term := ⟨bodyNode[1]⟩
      match retTy? with
      | some rt => `(command| def $declId:ident $allBinders* : $rt := $rhs)
      | none => `(command| def $declId:ident $allBinders* := $rhs)
    else if bodyNode.isOfKind ``ddbDefinedAs then
      let rhs : TSyntax `term := ⟨bodyNode[2]⟩
      match retTy? with
      | some rt => `(command| def $declId:ident $allBinders* : $rt := $rhs)
      | none => `(command| def $declId:ident $allBinders* := $rhs)
    else if bodyNode.isOfKind ``ddbMatch then
      -- Build pattern-matching equations `| p1, p2 => rhs`
      let mut alts : Array (TSyntax `Lean.Parser.Term.matchAlt) := #[]
      for row in bodyNode[0].getArgs do
        -- row has children: `|`, sepBy1(term, ","), `=>`, rhs
        let pats := row[1].getSepArgs.map (fun p => (⟨p⟩ : TSyntax `term))
        let rhs : TSyntax `term := ⟨row[3]⟩
        let alt ← `(Lean.Parser.Term.matchAltExpr| | $pats,* => $rhs)
        alts := alts.push alt
      match retTy? with
      | some rt => `(command| def $declId:ident $allBinders* : $rt $alts:matchAlt*)
      | none => `(command| def $declId:ident $allBinders* $alts:matchAlt*)
    else if bodyNode.isOfKind ``ddbWhere then
      let mut lines : Array String := #[]
      for row in bodyNode[1].getArgs do
        let s := (row.reprint.getD "").trimAscii.toString
        if !s.isEmpty then lines := lines.push s
      throwErrorAt bodyNode "use `:=` or pattern equations `| pat => rhs` in `distill def` body"
    else
      throwErrorAt bodyNode "unsupported `distill def` body"

  elabCommand cmd
  liftCoreM (registerDistillName fullName title (kind? := some .definition))
  let notLines ← elabNotationClauses shortName fullName notationClauses
  let fm ← getFileMap
  if let some fullSpan := mkRpcSpan? fm stx stx then
    let rawDefStr := (cmd.raw.reprint.getD s!"def {shortName}").trimAscii.toString
    let leanDefStr := String.intercalate "\n" (rawDefStr.splitOn "\n" |>.map fun ln =>
      let trimmed := ln.trimAsciiStart.toString
      let indent := String.ofList (List.replicate (ln.length - trimmed.length) ' ')
      let parts := trimmed.splitOn " " |>.filter (!·.isEmpty)
      indent ++ String.intercalate " " parts)
    let leanFull := String.intercalate "\n" (([s!"@[distill_name {title}]", leanDefStr] ++ notLines.toList))
    pushInfoLeaf (.ofCustomInfo {
      stx
      value := Dynamic.mk (DistillDeclMeta.mk fullName .english fullSpan none (some "definition") (some leanFull))
    })

/-- Elaborator for `distill structure <title> ... where <fields>+`. -/
@[command_elab distillStructureCmd] def elabDistillStructure : CommandElab := fun stx => do
  let titleWordsNode := stx[2]
  let rawBinders : Array (TSyntax `Lean.Parser.Term.bracketedBinder) :=
    stx[3].getArgs.map (⟨·⟩)
  let stmtLines := stx[4].getArgs
  let notationClauses := stx[5].getArgs
  let fieldsNode := stx[7]
  let title := extractTitlePhrase titleWordsNode
  let shortName := titleToDeclName title (preserveSingleCase := true)
  let ns ← getCurrNamespace
  let fullName := ns ++ shortName
  let (stmtBinders, _) ← lowerStatementLinesOpt stmtLines (explicitBinders := false)
  let allBinders := rawBinders ++ stmtBinders
  let declId := mkIdent shortName

  let mut fieldStrs : Array String := #[]
  for f in fieldsNode.getArgs do
    let fname := (f[0].reprint.getD "").trimAscii.toString
    let fty := (f[2].reprint.getD "").trimAscii.toString
    fieldStrs := fieldStrs.push s!"  {fname} : {fty}"

  -- Construct Lean structure command via parser so all valid field types work identically to Lean
  let binderStr := String.intercalate " " (allBinders.toList.map fun b => (b.raw.reprint.getD "").trimAscii.toString)
  let hdr := if binderStr.isEmpty then s!"structure {shortName} where" else s!"structure {shortName} {binderStr} where"
  let src := hdr ++ "\n" ++ String.intercalate "\n" fieldStrs.toList
  let env ← getEnv
  match Parser.runParserCategory env `command src with
  | .error err => throwErrorAt stx "failed to build Lean structure for '{title}': {err}"
  | .ok cmdStx => elabCommand cmdStx

  liftCoreM (registerDistillName fullName title (kind? := some .structure_))
  let notLines ← elabNotationClauses shortName fullName notationClauses
  let fm ← getFileMap
  if let some fullSpan := mkRpcSpan? fm stx stx then
    let leanFull := String.intercalate "\n" (([s!"@[distill_name {title}]", src] ++ notLines.toList))
    pushInfoLeaf (.ofCustomInfo {
      stx
      value := Dynamic.mk (DistillDeclMeta.mk fullName .english fullSpan none (some "structure") (some leanFull))
    })

/-- Elaborator for `distill inductive <title> ... | ctor ...`. -/
@[command_elab distillInductiveCmd] def elabDistillInductive : CommandElab := fun stx => do
  let titleWordsNode := stx[2]
  let rawBinders : Array (TSyntax `Lean.Parser.Term.bracketedBinder) :=
    stx[3].getArgs.map (⟨·⟩)
  let stmtLines := stx[4].getArgs
  let retTyOpt := stx[5]
  let ctorsNode := stx[7]
  let title := extractTitlePhrase titleWordsNode
  let shortName := titleToDeclName title (preserveSingleCase := true)
  let ns ← getCurrNamespace
  let fullName := ns ++ shortName
  let (stmtBinders, _) ← lowerStatementLinesOpt stmtLines (explicitBinders := false)
  let allBinders := rawBinders ++ stmtBinders

  let binderStr := String.intercalate " " (allBinders.toList.map fun b => (b.raw.reprint.getD "").trimAscii.toString)
  let retStr :=
    if retTyOpt.getNumArgs >= 2 then
      s!" : {(retTyOpt[1].reprint.getD "").trimAscii.toString}"
    else ""
  let mut ctorStrs : Array String := #[]
  let mut ctorNotations : Array (Name × Array Syntax) := #[]
  for c in ctorsNode.getArgs do
    if c.isOfKind ``dcdCtor then
      let ctorName := c[1].getId
      let bParts := c[2].getArgs.toList.map (fun b => (b.reprint.getD "").trimAscii.toString) |>.filter (!·.isEmpty)
      let cRet := if c[3].getNumArgs >= 2 then s!" : {(c[3][1].reprint.getD "").trimAscii.toString}" else ""
      let bStr := if bParts.isEmpty then "" else " " ++ String.intercalate " " bParts
      ctorStrs := ctorStrs.push s!"  | {ctorName}{bStr}{cRet}"
      let notClauses := c[4].getArgs
      if !notClauses.isEmpty then
        ctorNotations := ctorNotations.push (ctorName, notClauses)
    else
      let s := (c.reprint.getD "").trimAscii.toString
      if !s.isEmpty then ctorStrs := ctorStrs.push s!"  {s}"

  let hdr :=
    if binderStr.isEmpty then s!"inductive {shortName}{retStr} where"
    else s!"inductive {shortName} {binderStr}{retStr} where"
  let src := hdr ++ "\n" ++ String.intercalate "\n" ctorStrs.toList
  let env ← getEnv
  match Parser.runParserCategory env `command src with
  | .error err => throwErrorAt stx "failed to build Lean inductive for '{title}': {err}"
  | .ok cmdStx => elabCommand cmdStx

  liftCoreM (registerDistillName fullName title (kind? := some .inductive_))
  let mut notLines : Array String := #[]
  for (ctorName, clauses) in ctorNotations do
    let cLines ← elabNotationClauses (shortName ++ ctorName) (fullName ++ ctorName) clauses
    notLines := notLines ++ cLines
  let fm ← getFileMap
  if let some fullSpan := mkRpcSpan? fm stx stx then
    let leanFull := String.intercalate "\n" ([s!"@[distill_name {title}]", src] ++ notLines.toList)
    pushInfoLeaf (.ofCustomInfo {
      stx
      value := Dynamic.mk (DistillDeclMeta.mk fullName .english fullSpan none (some "inductive") (some leanFull))
    })

end Distill.English
