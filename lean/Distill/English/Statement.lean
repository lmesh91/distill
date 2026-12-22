import Lean
import Distill.Core.Registry
import Distill.Core.Document
import Distill.English.Syntax
import Distill.English.PropElab
import Distill.English.Tactics

/-!
# Distill English Declaration Commands

Elaborates English declarations (`distill theorem/lemma/example/def/structure/inductive`)
directly into genuine Lean 4 declarations, sharing `PropElab.lean` with `Tactics.lean`.
-/

namespace Distill.English

open Lean Meta Elab Command Distill.Core

/-- Extract the space-joined title phrase from a null-node of `distill_title_word` children. -/
private def extractTitlePhrase (stx : Syntax) : String :=
  let words := stx.getArgs.toList
    |>.map (fun w => (w.reprint.getD "").trimAscii.toString)
    |>.filter (!·.isEmpty)
  String.intercalate " " words

/-- Convert an English title (`subset property of intersection`) into a valid Lean identifier. -/
def titleToDeclName (title : String) (preserveSingleCase : Bool := false) : Name :=
  let words := title.trimAscii.toString.splitOn " " |>.filter (!·.isEmpty)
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
      Name.mkSimple (if clean.isEmpty then "distill_thm" else clean)
  | _ =>
    let parts := words
      |>.map (fun w => String.ofList (w.toLower.toList.filter fun c => c.isAlphanum || c == '_'))
      |>.filter (!·.isEmpty)
    let slug := String.intercalate "_" parts
    Name.mkSimple (if slug.isEmpty then "distill_thm" else slug)

/-- `titleToDeclName`, avoiding names that Lean would not read back: `open`, `2nd_theorem`. -/
private def declNameOfTitle (title : String) (preserveSingleCase : Bool := false) :
    CommandElabM Name := do
  let name := titleToDeclName title preserveSingleCase
  let .str .anonymous s := name | return name
  if (Parser.getTokenTable (← getEnv)).find? s |>.isSome then return Name.mkSimple s!"{s}_"
  return if s.front.isDigit then Name.mkSimple s!"thm_{s}" else name

/-- Elaborate a statement-position `distill_prop` into a Lean `term` without auto-generalizing
unbound variables (statement binders are declared explicitly by `Let ... be ...`). -/
def stmtPropToTerm (p : Syntax) : CommandElabM (TSyntax `term) :=
  liftTermElabM (distillPropToTerm p #[] (autoGeneralize := false))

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

/-- Lower the `Let ...` / `Suppose ...` / `Then ...` statement lines of a `distill` declaration
into Lean bracketed binders (merging variables that share a type) and an optional conclusion. -/
private def lowerStatementLinesOpt (lines : Array Syntax) (explicitBinders : Bool := false) :
    CommandElabM (Array (TSyntax `Lean.Parser.Term.bracketedBinder) × Option (TSyntax `term)) := do
  let env ← getEnv
  let mut binders : Array (TSyntax `Lean.Parser.Term.bracketedBinder) := #[]
  let mut needsElemType := false
  let mut conclusion? : Option (TSyntax `term) := none
  let mut usedNames : Array Name := #[]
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
      else if let some entry ← withRef line[4] (liftCoreM (findTypeNamed? nounStr)) then
        if typeParamArity entry.declName >= 1 then needsElemType := true
  if needsElemType then
    let alphaId := mkIdent `α
    usedNames := usedNames.push `α
    binders := binders.push (← `(bracketedBinder| {$alphaId : Type _}))
  for line in lines do
    if line.isOfKind ``dsLetType then
      let ids := extractVarList line[1]
      for id in ids do usedNames := usedNames.push id.getId
      let nounStr := extractTitlePhrase line[4]
      let nounLow := nounStr.toLower
      if nounLow == "element" || nounLow == "elements" then
        let alphaId := mkIdent `α
        let b ←
          if explicitBinders then `(bracketedBinder| ($ids* : $alphaId))
          else `(bracketedBinder| {$ids* : $alphaId})
        binders := binders.push b
        continue
      if nounLow == "natural number" || nounLow == "natural numbers" then
        binders := binders.push (← `(bracketedBinder| ($ids* : Nat)))
        continue
      if nounLow == "integer" || nounLow == "integers" then
        binders := binders.push (← `(bracketedBinder| ($ids* : Int)))
        continue
      if nounLow == "proposition" || nounLow == "propositions" then
        binders := binders.push (← `(bracketedBinder| ($ids* : Prop)))
        continue
      let some entry ← liftCoreM (findTypeNamed? nounStr)
        | throwErrorAt line[4]
            "unknown mathematical object type '{nounStr}' (register with @[distill_name])"
      let arity := typeParamArity entry.declName
      let tyTerm : TSyntax `term ←
        if arity == 0 then
          `($(mkIdent entry.declName))
        else
          let alphaId := mkIdent `α
          let mut t : TSyntax `term ← `($(mkIdent entry.declName) $alphaId)
          for _ in [1:arity] do t ← `($t _)
          pure t
      let b ←
        if explicitBinders then `(bracketedBinder| ($ids* : $tyTerm))
        else `(bracketedBinder| {$ids* : $tyTerm})
      binders := binders.push b
    else if line.isOfKind ``dsLetTyped then
      let ids := extractVarList line[1]
      for id in ids do usedNames := usedNames.push id.getId
      let ty : TSyntax `term := ⟨line[3]⟩
      binders := binders.push (← `(bracketedBinder| ($ids* : $ty)))
    else if line.isOfKind ``dsSuppose then
      for item in extractFactList line[2] do
        let itemTerm : TSyntax `term := ⟨unwrapChoice item⟩
        let hNm := freshHypName (deriveHypBaseFromSyntax itemTerm.raw) usedNames
        usedNames := usedNames.push hNm
        let hId := mkIdent hNm
        binders := binders.push (← `(bracketedBinder| ($hId : $itemTerm)))
    else if line.isOfKind ``dsSupposeThat then
      let h := freshHypName "h" usedNames
      usedNames := usedNames.push h
      binders := binders.push (← `(bracketedBinder| ($(mkIdent h) : $(← stmtPropToTerm line[2]))))
    else if line.isOfKind ``dsThen || line.isOfKind ``dsClaim then
      if conclusion?.isSome then
        throwErrorAt line "a statement has one conclusion. Join two with 'and', or start the first \
          with 'Suppose that' if it is an assumption"
      let claim := if line.isOfKind ``dsThen then line[1] else line[0]
      conclusion? := some (← stmtPropToTerm claim)
    else
      throwErrorAt line "unsupported statement line in `distill` declaration"
  return (binders, conclusion?)

/-- Lower statement lines for a theorem, lemma or example, which must have a conclusion. -/
private def lowerStatementLines (lines : Array Syntax) :
    CommandElabM (Array (TSyntax `Lean.Parser.Term.bracketedBinder) × TSyntax `term) := do
  let (binders, concl?) ← lowerStatementLinesOpt lines
  let some concl := concl?
    | throwError "this statement has no conclusion, such as `Then P.`"
  return (binders, concl)

private def mkRpcSpan? (fm : FileMap) (startStx endStx : Syntax) : Option RpcSpan := do
  let s ← startStx.getPos? (canonicalOnly := true)
  let e ← endStx.getTailPos? (canonicalOnly := true)
  let (sp, ep) := (fm.toPosition s, fm.toPosition e)
  return {
    startLine := sp.line - 1
    startChar := sp.column
    endLine := ep.line - 1
    endChar := ep.column
  }

/-- Parse and elaborate a generated Lean command string, attributing parse errors to `stx`. -/
private def elabCommandString (stx : Syntax) (src : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command src with
  | .error err => throwErrorAt stx "failed to elaborate generated Lean command `{src}`: {err}"
  | .ok cmdStx => elabCommand cmdStx

/-- Elaborate inline notation and LaTeX clauses attached to a `distill def`/`structure`/`inductive`
declaration, registering them in `notationRegistryExt` and returning the corresponding Lean
notation/attribute lines for the Lean view. -/
private def elabNotationClauses
    (shortName fullName : Name) (clauses : Array Syntax) : CommandElabM (Array String) := do
  let mut leanLines : Array String := #[]
  let emit (cl : Syntax) (sym fixity cmdSrc : String) (prec : Nat)
      (latex? : Option String) (acc : Array String) : CommandElabM (Array String) := do
    elabCommandString cl cmdSrc
    liftCoreM (registerDistillNotation fullName sym latex? fixity prec (some fullName))
    let acc := acc.push (cmdSrc.replace fullName.toString shortName.toString)
    return match latex? with
      | some tpl =>
        let escTpl := tpl.replace "\\" "\\\\"
        acc.push s!"attribute [distill_latex \"{escTpl}\"] {shortName}"
      | none => acc
  for cl in clauses do
    if cl.isOfKind ``dncInfix then
      let sym := (⟨cl[1]⟩ : TSyntax `str).getString.trimAscii.toString
      let defaultPrec :=
        if ["∈", "∉", "⊆", "⊂", "≤", "≥", "∣"].contains sym then 50
        else if ["∩", "*", "×", "\\"].contains sym then 70
        else 65
      let prec :=
        if cl[2].getNumArgs > 0 then (cl[2][2].isNatLit?).getD defaultPrec else defaultPrec
      let latex? :=
        if cl[3].getNumArgs > 0 then some (⟨cl[3][2]⟩ : TSyntax `str).getString else none
      let escSym := sym.replace "\\" "\\\\"
      let expArity : Nat :=
        match (← getEnv).find? fullName with
        | some ci =>
          let rec go : Expr → Nat
            | .forallE _ _ b bi => (if bi.isExplicit then 1 else 0) + go b
            | _ => 0
          go ci.type
        | none => 2
      let (cmdSrc, fixity) :=
        if expArity == 0 then (s!"notation \"{escSym}\" => {fullName}", "constant")
        else if expArity == 1 then (s!"prefix:{prec} \"{escSym}\" => {fullName}", "prefix")
        else (s!"infixl:{prec} \" {escSym} \" => {fullName}", "infix")
      leanLines ← emit cl sym fixity cmdSrc prec latex? leanLines
    else if cl.isOfKind ``dncPrefix || cl.isOfKind ``dncPostfix then
      let isPre := cl.isOfKind ``dncPrefix
      let sym := (⟨cl[2]⟩ : TSyntax `str).getString.trimAscii.toString
      let defPrec := if isPre then 75 else 85
      let prec := if cl[3].getNumArgs > 0 then (cl[3][2].isNatLit?).getD defPrec else defPrec
      let latex? :=
        if cl[4].getNumArgs > 0 then some (⟨cl[4][2]⟩ : TSyntax `str).getString else none
      let kw := if isPre then "prefix" else "postfix"
      let escSym := sym.replace "\\" "\\\\"
      leanLines ← emit cl sym kw s!"{kw}:{prec} \"{escSym}\" => {fullName}" prec latex? leanLines
    else if cl.isOfKind ``dncConst then
      let sym := (⟨cl[1]⟩ : TSyntax `str).getString.trimAscii.toString
      let latex? :=
        if cl[2].getNumArgs > 0 then some (⟨cl[2][2]⟩ : TSyntax `str).getString else none
      let escSym := sym.replace "\\" "\\\\"
      let cmdSrc := s!"notation \"{escSym}\" => {fullName}"
      leanLines ← emit cl sym "constant" cmdSrc 100 latex? leanLines
    else if cl.isOfKind ``dncLatexOnly then
      let ls := (⟨cl[1]⟩ : TSyntax `str).getString
      liftCoreM (registerDistillLatex fullName ls)
      let escLs := ls.replace "\\" "\\\\"
      leanLines := leanLines.push s!"attribute [distill_latex \"{escLs}\"] {shortName}"
  return leanLines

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
      s.isOfKind ``distillExampleCmd

/-- Elaborate a lowered declaration whose English proof warns about unfinished work on the step
where it happens, dropping Lean's extra "declaration uses `sorry`" on the header. A literal Lean
`sorry` in the `body` has no such step warning, so Lean's own is kept for it. -/
private def elabEnglishProofDecl (declTag : Name) (cmd body : Syntax) : CommandElabM Unit := do
  let hasLeanSorry := (body.find? fun s =>
    s.isOfKind ``Lean.Parser.Term.sorry || s.isOfKind ``Lean.Parser.Tactic.tacticSorry).isSome
  withScope (fun sc => { sc with opts := warn.sorry.set sc.opts hasLeanSorry }) do
    elabExpandedIncremental declTag cmd

/-- Shared elaborator for `distill theorem` and `distill lemma`. Emits `DistillDeclMeta`
custom info, elaborates the lowered Lean theorem incrementally, and registers the title phrase. -/
private def elabDistillTheoremLike
    (declTag : Name) (stx : Syntax) (role : String) (kind : ConceptKind) : CommandElabM Unit := do
  let titleWordsNode := stx[2]
  let title := extractTitlePhrase titleWordsNode
  let shortName ← declNameOfTitle title
  let fullName := (← getCurrNamespace) ++ shortName
  withRef titleWordsNode <| liftCoreM <| registerDistillName.checkPhraseIsNew .anonymous "" title
  let fm ← getFileMap
  if let some hSpan := mkRpcSpan? fm stx stx[4] then
    let metaVal := DistillDeclMeta.mk
      fullName .english hSpan (mkRpcSpan? fm stx[5] stx[5]) (some role) none
    pushInfoLeaf (.ofCustomInfo { stx, value := Dynamic.mk metaVal })
  -- Anchor synthetic header tokens to `stx[0]` (`"distill "`) so edits inside the proof body
  -- do not perturb header `SourceInfo` and invalidate `MutualDef` tactic snapshot reuse.
  let cmd ← withRef stx[0] do
    let (binders, concl) ← lowerStatementLines stx[3].getArgs
    let declId := mkIdent shortName
    let byTerm := mkByTerm stx[4] stx[5]
    `(command| theorem $declId:ident $binders* : $concl := $byTerm)
  elabEnglishProofDecl declTag cmd stx[5]
  liftCoreM (registerDistillName fullName title (kind? := some kind))

/-- Command elaborator for `distill theorem <title> ... proof ...`. -/
@[command_elab distillTheoremCmd, incremental]
def elabDistillTheorem : CommandElab := fun stx =>
  elabDistillTheoremLike ``distillTheoremCmd stx "theorem" .theorem

/-- Command elaborator for `distill lemma <title> ... proof ...`. -/
@[command_elab distillLemmaCmd, incremental]
def elabDistillLemma : CommandElab := fun stx =>
  elabDistillTheoremLike ``distillLemmaCmd stx "lemma" .lemma_

/-- Command elaborator for `distill example ... proof ...`. -/
@[command_elab distillExampleCmd, incremental]
def elabDistillExample : CommandElab := fun stx => do
  let fm ← getFileMap
  if let some hSpan := mkRpcSpan? fm stx stx[3] then
    let metaVal := DistillDeclMeta.mk
      `_example .english hSpan (mkRpcSpan? fm stx[4] stx[4]) (some "example") none
    pushInfoLeaf (.ofCustomInfo { stx, value := Dynamic.mk metaVal })
  let cmd ← withRef stx[0] do
    let (binders, concl) ← lowerStatementLines stx[2].getArgs
    let byTerm := mkByTerm stx[3] stx[4]
    `(command| example $binders* : $concl := $byTerm)
  elabEnglishProofDecl ``distillExampleCmd cmd stx[4]

/-- Command elaborator for `distill def <title> ...`, supporting term bodies, `defined as`,
pattern-matching equations, and inline notation/LaTeX clauses. -/
@[command_elab distillDefCmd]
def elabDistillDef : CommandElab := fun stx => do
  let title := extractTitlePhrase stx[2]
  let shortName ← declNameOfTitle title (preserveSingleCase := true)
  let fullName := (← getCurrNamespace) ++ shortName
  let rawBinders : Array (TSyntax `Lean.Parser.Term.bracketedBinder) := stx[3].getArgs.map (⟨·⟩)
  let (stmtBinders, _) ← lowerStatementLinesOpt stx[4].getArgs (explicitBinders := true)
  let allBinders := rawBinders ++ stmtBinders
  let notationClauses := stx[5].getArgs ++ stx[7].getArgs ++ stx[9].getArgs
  let retTy? : Option (TSyntax `term) :=
    if stx[6].getNumArgs >= 2 then some ⟨stx[6][1]⟩ else none
  let bodyNode := stx[8]
  let declId := mkIdent shortName
  let cmd ←
    if bodyNode.isOfKind ``ddbTerm || bodyNode.isOfKind ``ddbDefinedAs then
      let rhsIdx := if bodyNode.isOfKind ``ddbTerm then 1 else 2
      let rhs : TSyntax `term := ⟨bodyNode[rhsIdx]⟩
      match retTy? with
      | some rt => `(command| def $declId:ident $allBinders* : $rt := $rhs)
      | none => `(command| def $declId:ident $allBinders* := $rhs)
    else if bodyNode.isOfKind ``ddbMatch then
      let mut alts : Array (TSyntax `Lean.Parser.Term.matchAlt) := #[]
      for row in bodyNode[0].getArgs do
        let pats := row[1].getSepArgs.map (fun p => (⟨p⟩ : TSyntax `term))
        let rhs : TSyntax `term := ⟨row[3]⟩
        alts := alts.push (← `(Lean.Parser.Term.matchAltExpr| | $pats,* => $rhs))
      match retTy? with
      | some rt => `(command| def $declId:ident $allBinders* : $rt $alts:matchAlt*)
      | none => `(command| def $declId:ident $allBinders* $alts:matchAlt*)
    else if bodyNode.isOfKind ``ddbWhere then
      throwErrorAt bodyNode "use `:=` or pattern equations `| pat => rhs` in `distill def` body"
    else
      throwErrorAt bodyNode "unsupported `distill def` body"
  elabCommand cmd
  liftCoreM (registerDistillName fullName title (kind? := some .definition))
  let notLines ← elabNotationClauses shortName fullName notationClauses
  if let some fullSpan := mkRpcSpan? (← getFileMap) stx stx then
    let rawDefStr := (cmd.raw.reprint.getD s!"def {shortName}").trimAscii.toString
    let normLines := rawDefStr.splitOn "\n" |>.map fun ln =>
      let trimmed := ln.trimAsciiStart.toString
      let indent := String.ofList (List.replicate (ln.length - trimmed.length) ' ')
      indent ++ String.intercalate " " (trimmed.splitOn " " |>.filter (!·.isEmpty))
    let leanDefStr := String.intercalate "\n" normLines
    let leanFull :=
      String.intercalate "\n" ([s!"@[distill_name {title}]", leanDefStr] ++ notLines.toList)
    let metaVal := DistillDeclMeta.mk
      fullName .english fullSpan none (some "definition") (some leanFull)
    pushInfoLeaf (.ofCustomInfo { stx, value := Dynamic.mk metaVal })

/-- Command elaborator for `distill structure <title> ... where ...`. -/
@[command_elab distillStructureCmd]
def elabDistillStructure : CommandElab := fun stx => do
  let title := extractTitlePhrase stx[2]
  let shortName ← declNameOfTitle title (preserveSingleCase := true)
  let fullName := (← getCurrNamespace) ++ shortName
  let rawBinders : Array (TSyntax `Lean.Parser.Term.bracketedBinder) := stx[3].getArgs.map (⟨·⟩)
  let (stmtBinders, _) ← lowerStatementLinesOpt stx[4].getArgs (explicitBinders := false)
  let allBinders := rawBinders ++ stmtBinders
  let fieldStrs := stx[7].getArgs.map fun f =>
    let lhs := (f[0].reprint.getD "").trimAscii.toString
    let rhs := (f[2].reprint.getD "").trimAscii.toString
    s!"  {lhs} : {rhs}"
  let binderParts := allBinders.toList.map fun b => (b.raw.reprint.getD "").trimAscii.toString
  let binderStr := String.intercalate " " binderParts
  let hdr :=
    if binderStr.isEmpty then s!"structure {shortName} where"
    else s!"structure {shortName} {binderStr} where"
  let src := hdr ++ "\n" ++ String.intercalate "\n" fieldStrs.toList
  elabCommandString stx src
  liftCoreM (registerDistillName fullName title (kind? := some .structure_))
  let notLines ← elabNotationClauses shortName fullName stx[5].getArgs
  if let some fullSpan := mkRpcSpan? (← getFileMap) stx stx then
    let leanFull :=
      String.intercalate "\n" ([s!"@[distill_name {title}]", src] ++ notLines.toList)
    let metaVal := DistillDeclMeta.mk
      fullName .english fullSpan none (some "structure") (some leanFull)
    pushInfoLeaf (.ofCustomInfo { stx, value := Dynamic.mk metaVal })

/-- Command elaborator for `distill inductive <title> ... where ...`. -/
@[command_elab distillInductiveCmd]
def elabDistillInductive : CommandElab := fun stx => do
  let title := extractTitlePhrase stx[2]
  let shortName ← declNameOfTitle title (preserveSingleCase := true)
  let fullName := (← getCurrNamespace) ++ shortName
  let rawBinders : Array (TSyntax `Lean.Parser.Term.bracketedBinder) := stx[3].getArgs.map (⟨·⟩)
  let (stmtBinders, _) ← lowerStatementLinesOpt stx[4].getArgs (explicitBinders := false)
  let allBinders := rawBinders ++ stmtBinders
  let binderParts := allBinders.toList.map fun b => (b.raw.reprint.getD "").trimAscii.toString
  let binderStr := String.intercalate " " binderParts
  let retStr :=
    if stx[5].getNumArgs >= 2 then s!" : {(stx[5][1].reprint.getD "").trimAscii.toString}"
    else ""
  let mut ctorStrs : Array String := #[]
  let mut ctorNotations : Array (Name × Array Syntax) := #[]
  for c in stx[7].getArgs do
    if c.isOfKind ``dcdCtor then
      let ctorName := c[1].getId
      let bParts := c[2].getArgs.toList
        |>.map (fun b => (b.reprint.getD "").trimAscii.toString)
        |>.filter (!·.isEmpty)
      let cRet :=
        if c[3].getNumArgs >= 2 then s!" : {(c[3][1].reprint.getD "").trimAscii.toString}"
        else ""
      let bStr := if bParts.isEmpty then "" else " " ++ String.intercalate " " bParts
      ctorStrs := ctorStrs.push s!"  | {ctorName}{bStr}{cRet}"
      if !c[4].getArgs.isEmpty then
        ctorNotations := ctorNotations.push (ctorName, c[4].getArgs)
    else
      let s := (c.reprint.getD "").trimAscii.toString
      if !s.isEmpty then ctorStrs := ctorStrs.push s!"  {s}"
  let hdr :=
    if binderStr.isEmpty then s!"inductive {shortName}{retStr} where"
    else s!"inductive {shortName} {binderStr}{retStr} where"
  let src := hdr ++ "\n" ++ String.intercalate "\n" ctorStrs.toList
  elabCommandString stx src
  liftCoreM (registerDistillName fullName title (kind? := some .inductive_))
  let mut notLines : Array String := #[]
  for (ctorName, clauses) in ctorNotations do
    let cn := shortName ++ ctorName
    let fn := fullName ++ ctorName
    notLines := notLines ++ (← elabNotationClauses cn fn clauses)
  if let some fullSpan := mkRpcSpan? (← getFileMap) stx stx then
    let leanFull :=
      String.intercalate "\n" ([s!"@[distill_name {title}]", src] ++ notLines.toList)
    let metaVal := DistillDeclMeta.mk
      fullName .english fullSpan none (some "inductive") (some leanFull)
    pushInfoLeaf (.ofCustomInfo { stx, value := Dynamic.mk metaVal })

end Distill.English
