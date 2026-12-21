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

private def extractTitlePhrase (stx : Syntax) : String :=
  String.intercalate " " (stx.getArgs.toList.map (fun w => (w.reprint.getD "").trimAscii.toString) |>.filter (!·.isEmpty))

/-- Convert an English title (`subset property of intersection`) into a valid Lean identifier. -/
def titleToDeclName (title : String) (preserveSingleCase : Bool := false) : Name :=
  let words := title.trimAscii.toString.splitOn " " |>.filter (!·.isEmpty)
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
    let slug := String.intercalate "_" (words.map (fun w => String.ofList (w.toLower.toList.filter fun c => c.isAlphanum || c == '_')) |>.filter (!·.isEmpty))
    Name.mkSimple (if slug.isEmpty then "distill_thm" else slug)

def stmtPropToTerm (p : Syntax) : CommandElabM (TSyntax `term) :=
  liftTermElabM (distillPropToTerm p #[] (autoGeneralize := false))

private partial def shortSyntaxTag? : Syntax → Option String
  | .ident _ _ val _ => let s := val.eraseMacroScopes.toString; if !s.isEmpty && s.length <= 2 && s.toList.all Char.isAlphanum then some s else none
  | .node _ _ #[a] => shortSyntaxTag? a
  | .node _ _ #[.atom _ "(", inner, .atom _ ")"] => shortSyntaxTag? inner
  | .node _ _ #[lhs, .atom _ _, rhs] => match shortSyntaxTag? lhs, shortSyntaxTag? rhs with | some a, some b => if (a ++ b).length <= 4 then some (a ++ b) else none | _, _ => none
  | _ => none

private partial def deriveHypBaseFromSyntax : Syntax → String
  | .node _ _ #[a] => deriveHypBaseFromSyntax a
  | .node _ _ #[.atom _ "(", inner, .atom _ ")"] => deriveHypBaseFromSyntax inner
  | .node _ _ #[lhs, .atom _ _, rhs] => match shortSyntaxTag? lhs, shortSyntaxTag? rhs with | some a, some b => s!"h{a}{b}" | some a, none => s!"h{a}" | _, _ => "h"
  | .node _ _ #[.atom _ "¬", inner] => (shortSyntaxTag? inner).map (s!"hn{·}") |>.getD "h"
  | stx => (shortSyntaxTag? stx).map (s!"h{·}") |>.getD "h"

private def freshHypName (base : String) (used : Array Name) : Name := Id.run do
  let n0 := Name.mkSimple base
  if base != "h" && !used.contains n0 then return n0
  let mut idx := 1; while used.contains (Name.mkSimple s!"{base}{idx}") do idx := idx + 1
  return Name.mkSimple s!"{base}{idx}"

private def lowerStatementLinesOpt (lines : Array Syntax) (explicitBinders : Bool := false) :
    CommandElabM (Array (TSyntax `Lean.Parser.Term.bracketedBinder) × Option (TSyntax `term)) := do
  let env ← getEnv
  let mut binders : Array (TSyntax `Lean.Parser.Term.bracketedBinder) := #[]
  let mut needsElemType := false
  let mut conclusion? : Option (TSyntax `term) := none
  let mut usedNames : Array Name := #[]
  let rec countLeadingTypeParams : Expr → Nat
    | .forallE _ dom body _ => if dom.isSort && !dom.isProp then 1 + countLeadingTypeParams body else 0
    | _ => 0
  let typeParamArity (declName : Name) : Nat :=
    match env.find? declName with | some info => countLeadingTypeParams info.type | none => 0
  for line in lines do
    if line.isOfKind ``dsLetType then
      let nounStr := extractTitlePhrase line[4]
      if nounStr.toLower == "element" || nounStr.toLower == "elements" then needsElemType := true
      else if let some entry := findByPhrase? env nounStr then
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
        binders := binders.push (← if explicitBinders then `(bracketedBinder| ($ids* : $alphaId)) else `(bracketedBinder| {$ids* : $alphaId}))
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
      let some entry := findByPhrase? env nounStr
        | throwErrorAt line[4] "unknown mathematical object type '{nounStr}' (register with @[distill_name])"
      let arity := typeParamArity entry.declName
      let tyTerm : TSyntax `term ←
        if arity == 0 then `($(mkIdent entry.declName))
        else
          let alphaId := mkIdent `α
          let mut t : TSyntax `term ← `($(mkIdent entry.declName) $alphaId)
          for _ in [1:arity] do t ← `($t _)
          pure t
      binders := binders.push (← if explicitBinders then `(bracketedBinder| ($ids* : $tyTerm)) else `(bracketedBinder| {$ids* : $tyTerm}))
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
    else if line.isOfKind ``dsThen then
      conclusion? := some (← stmtPropToTerm line[1])
    else throwErrorAt line "unsupported statement line in `distill` declaration"
  return (binders, conclusion?)

private def lowerStatementLines (lines : Array Syntax) :
    CommandElabM (Array (TSyntax `Lean.Parser.Term.bracketedBinder) × TSyntax `term) := do
  let (binders, concl?) ← lowerStatementLinesOpt lines
  let some concl := concl? | throwError "`distill` theorem/lemma/example is missing a conclusion (`Then ... .`)"
  return (binders, concl)

private def mkRpcSpan? (fm : FileMap) (startStx endStx : Syntax) : Option RpcSpan := do
  let s ← startStx.getPos? (canonicalOnly := true)
  let e ← endStx.getTailPos? (canonicalOnly := true)
  let (sp, ep) := (fm.toPosition s, fm.toPosition e)
  return { startLine := sp.line - 1, startChar := sp.column, endLine := ep.line - 1, endChar := ep.column }

private def elabCommandString (stx : Syntax) (src : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command src with
  | .error err => throwErrorAt stx "failed to elaborate generated Lean command `{src}`: {err}"
  | .ok cmdStx => elabCommand cmdStx

private def elabNotationClauses (shortName fullName : Name) (clauses : Array Syntax) : CommandElabM (Array String) := do
  let mut leanLines : Array String := #[]
  let emit (cl : Syntax) (sym fixity cmdSrc : String) (prec : Nat) (latex? : Option String) (acc : Array String) : CommandElabM (Array String) := do
    elabCommandString cl cmdSrc
    liftCoreM (registerDistillNotation fullName sym latex? fixity prec (some fullName))
    let acc := acc.push (cmdSrc.replace fullName.toString shortName.toString)
    return match latex? with
      | some tpl => acc.push s!"attribute [distill_latex \"{tpl.replace "\\" "\\\\"}\"] {shortName}"
      | none => acc
  for cl in clauses do
    if cl.isOfKind ``dncInfix then
      let sym := (⟨cl[1]⟩ : TSyntax `str).getString.trimAscii.toString
      let defaultPrec := if ["∈","∉","⊆","⊂","≤","≥","∣"].contains sym then 50 else if ["∩","*","×","\\"].contains sym then 70 else 65
      let prec := if cl[2].getNumArgs > 0 then (cl[2][2].isNatLit?).getD defaultPrec else defaultPrec
      let latex? := if cl[3].getNumArgs > 0 then some (⟨cl[3][2]⟩ : TSyntax `str).getString else none
      let escSym := sym.replace "\\" "\\\\"
      let expArity : Nat := match (← getEnv).find? fullName with
        | some ci => let rec go : Expr → Nat | .forallE _ _ b bi => (if bi.isExplicit then 1 else 0) + go b | _ => 0; go ci.type
        | none => 2
      let (cmdSrc, fixity) :=
        if expArity == 0 then (s!"notation \"{escSym}\" => {fullName}", "constant")
        else if expArity == 1 then (s!"prefix:{prec} \"{escSym}\" => {fullName}", "prefix")
        else (s!"infixl:{prec} \" {escSym} \" => {fullName}", "infix")
      leanLines ← emit cl sym fixity cmdSrc prec latex? leanLines
    else if cl.isOfKind ``dncPrefix || cl.isOfKind ``dncPostfix then
      let isPre := cl.isOfKind ``dncPrefix
      let sym := (⟨cl[2]⟩ : TSyntax `str).getString.trimAscii.toString
      let prec := if cl[3].getNumArgs > 0 then (cl[3][2].isNatLit?).getD (if isPre then 75 else 85) else (if isPre then 75 else 85)
      let latex? := if cl[4].getNumArgs > 0 then some (⟨cl[4][2]⟩ : TSyntax `str).getString else none
      let kw := if isPre then "prefix" else "postfix"
      leanLines ← emit cl sym kw s!"{kw}:{prec} \"{sym.replace "\\" "\\\\"}\" => {fullName}" prec latex? leanLines
    else if cl.isOfKind ``dncConst then
      let sym := (⟨cl[1]⟩ : TSyntax `str).getString.trimAscii.toString
      let latex? := if cl[2].getNumArgs > 0 then some (⟨cl[2][2]⟩ : TSyntax `str).getString else none
      leanLines ← emit cl sym "constant" s!"notation \"{sym.replace "\\" "\\\\"}\" => {fullName}" 100 latex? leanLines
    else if cl.isOfKind ``dncLatexOnly then
      let ls := (⟨cl[1]⟩ : TSyntax `str).getString
      liftCoreM (registerDistillLatex fullName ls)
      leanLines := leanLines.push s!"attribute [distill_latex \"{ls.replace "\\" "\\\\"}\"] {shortName}"
  return leanLines

private def mkByTerm (proofKw tacticSeqStx : Syntax) : TSyntax `term :=
  ⟨Syntax.node proofKw.getHeadInfo ``Lean.Parser.Term.byTactic #[Syntax.atom proofKw.getHeadInfo "by", tacticSeqStx]⟩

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

private def elabDistillTheoremLike (declTag : Name) (stx : Syntax) (role : String) (kind : ConceptKind) : CommandElabM Unit := do
  let titleWordsNode := stx[2]
  let title := extractTitlePhrase titleWordsNode
  let shortName := titleToDeclName title
  let fullName := (← getCurrNamespace) ++ shortName
  if let some existing := (nameRegistryExt.getState (← getEnv)).byPhrase[normalizePhrase title]? then
    throwErrorAt titleWordsNode "duplicate distill_name '{title}': already registered for '{existing.declName}'"
  let fm ← getFileMap
  if let some hSpan := mkRpcSpan? fm stx stx[4] then
    pushInfoLeaf (.ofCustomInfo {
      stx
      value := Dynamic.mk (DistillDeclMeta.mk fullName .english hSpan (mkRpcSpan? fm stx[5] stx[5]) (some role) none)
    })
  -- Anchor synthetic header tokens to `stx[0]` (`"distill "`) so edits inside the proof body
  -- do not perturb header `SourceInfo` and invalidate `MutualDef` tactic snapshot reuse.
  let cmd ← withRef stx[0] do
    let (binders, concl) ← lowerStatementLines stx[3].getArgs
    let declId := mkIdent shortName
    let byTerm := mkByTerm stx[4] stx[5]
    `(command| theorem $declId:ident $binders* : $concl := $byTerm)
  elabExpandedIncremental declTag cmd
  liftCoreM (registerDistillName fullName title (kind? := some kind))

@[command_elab distillTheoremCmd, incremental] def elabDistillTheorem : CommandElab := fun stx =>
  elabDistillTheoremLike ``distillTheoremCmd stx "theorem" .theorem

@[command_elab distillLemmaCmd, incremental] def elabDistillLemma : CommandElab := fun stx =>
  elabDistillTheoremLike ``distillLemmaCmd stx "lemma" .lemma_

@[command_elab distillExampleCmd, incremental] def elabDistillExample : CommandElab := fun stx => do
  let fm ← getFileMap
  if let some hSpan := mkRpcSpan? fm stx stx[3] then
    pushInfoLeaf (.ofCustomInfo {
      stx
      value := Dynamic.mk (DistillDeclMeta.mk `_example .english hSpan (mkRpcSpan? fm stx[4] stx[4]) (some "example") none)
    })
  let cmd ← withRef stx[0] do
    let (binders, concl) ← lowerStatementLines stx[2].getArgs
    let byTerm := mkByTerm stx[3] stx[4]
    `(command| example $binders* : $concl := $byTerm)
  elabExpandedIncremental ``distillExampleCmd cmd

@[command_elab distillDefCmd] def elabDistillDef : CommandElab := fun stx => do
  let title := extractTitlePhrase stx[2]
  let shortName := titleToDeclName title (preserveSingleCase := true)
  let fullName := (← getCurrNamespace) ++ shortName
  let rawBinders : Array (TSyntax `Lean.Parser.Term.bracketedBinder) := stx[3].getArgs.map (⟨·⟩)
  let (stmtBinders, _) ← lowerStatementLinesOpt stx[4].getArgs (explicitBinders := true)
  let allBinders := rawBinders ++ stmtBinders
  let notationClauses := stx[5].getArgs ++ stx[7].getArgs ++ stx[9].getArgs
  let retTy? : Option (TSyntax `term) := if stx[6].getNumArgs >= 2 then some ⟨stx[6][1]⟩ else none
  let bodyNode := stx[8]
  let declId := mkIdent shortName
  let cmd ←
    if bodyNode.isOfKind ``ddbTerm || bodyNode.isOfKind ``ddbDefinedAs then
      let rhs : TSyntax `term := ⟨if bodyNode.isOfKind ``ddbTerm then bodyNode[1] else bodyNode[2]⟩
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
    else throwErrorAt bodyNode "unsupported `distill def` body"
  elabCommand cmd
  liftCoreM (registerDistillName fullName title (kind? := some .definition))
  let notLines ← elabNotationClauses shortName fullName notationClauses
  if let some fullSpan := mkRpcSpan? (← getFileMap) stx stx then
    let rawDefStr := (cmd.raw.reprint.getD s!"def {shortName}").trimAscii.toString
    let leanDefStr := String.intercalate "\n" (rawDefStr.splitOn "\n" |>.map fun ln =>
      let trimmed := ln.trimAsciiStart.toString
      let indent := String.ofList (List.replicate (ln.length - trimmed.length) ' ')
      indent ++ String.intercalate " " (trimmed.splitOn " " |>.filter (!·.isEmpty)))
    let leanFull := String.intercalate "\n" ([s!"@[distill_name {title}]", leanDefStr] ++ notLines.toList)
    pushInfoLeaf (.ofCustomInfo {
      stx
      value := Dynamic.mk (DistillDeclMeta.mk fullName .english fullSpan none (some "definition") (some leanFull))
    })

@[command_elab distillStructureCmd] def elabDistillStructure : CommandElab := fun stx => do
  let title := extractTitlePhrase stx[2]
  let shortName := titleToDeclName title (preserveSingleCase := true)
  let fullName := (← getCurrNamespace) ++ shortName
  let rawBinders : Array (TSyntax `Lean.Parser.Term.bracketedBinder) := stx[3].getArgs.map (⟨·⟩)
  let (stmtBinders, _) ← lowerStatementLinesOpt stx[4].getArgs (explicitBinders := false)
  let allBinders := rawBinders ++ stmtBinders
  let fieldStrs := stx[7].getArgs.map fun f =>
    s!"  {(f[0].reprint.getD "").trimAscii.toString} : {(f[2].reprint.getD "").trimAscii.toString}"
  let binderStr := String.intercalate " " (allBinders.toList.map fun b => (b.raw.reprint.getD "").trimAscii.toString)
  let hdr := if binderStr.isEmpty then s!"structure {shortName} where" else s!"structure {shortName} {binderStr} where"
  let src := hdr ++ "\n" ++ String.intercalate "\n" fieldStrs.toList
  elabCommandString stx src
  liftCoreM (registerDistillName fullName title (kind? := some .structure_))
  let notLines ← elabNotationClauses shortName fullName stx[5].getArgs
  if let some fullSpan := mkRpcSpan? (← getFileMap) stx stx then
    let leanFull := String.intercalate "\n" ([s!"@[distill_name {title}]", src] ++ notLines.toList)
    pushInfoLeaf (.ofCustomInfo {
      stx
      value := Dynamic.mk (DistillDeclMeta.mk fullName .english fullSpan none (some "structure") (some leanFull))
    })

@[command_elab distillInductiveCmd] def elabDistillInductive : CommandElab := fun stx => do
  let title := extractTitlePhrase stx[2]
  let shortName := titleToDeclName title (preserveSingleCase := true)
  let fullName := (← getCurrNamespace) ++ shortName
  let rawBinders : Array (TSyntax `Lean.Parser.Term.bracketedBinder) := stx[3].getArgs.map (⟨·⟩)
  let (stmtBinders, _) ← lowerStatementLinesOpt stx[4].getArgs (explicitBinders := false)
  let allBinders := rawBinders ++ stmtBinders
  let binderStr := String.intercalate " " (allBinders.toList.map fun b => (b.raw.reprint.getD "").trimAscii.toString)
  let retStr := if stx[5].getNumArgs >= 2 then s!" : {(stx[5][1].reprint.getD "").trimAscii.toString}" else ""
  let mut ctorStrs : Array String := #[]
  let mut ctorNotations : Array (Name × Array Syntax) := #[]
  for c in stx[7].getArgs do
    if c.isOfKind ``dcdCtor then
      let ctorName := c[1].getId
      let bParts := c[2].getArgs.toList.map (fun b => (b.reprint.getD "").trimAscii.toString) |>.filter (!·.isEmpty)
      let cRet := if c[3].getNumArgs >= 2 then s!" : {(c[3][1].reprint.getD "").trimAscii.toString}" else ""
      let bStr := if bParts.isEmpty then "" else " " ++ String.intercalate " " bParts
      ctorStrs := ctorStrs.push s!"  | {ctorName}{bStr}{cRet}"
      if !c[4].getArgs.isEmpty then ctorNotations := ctorNotations.push (ctorName, c[4].getArgs)
    else
      let s := (c.reprint.getD "").trimAscii.toString
      if !s.isEmpty then ctorStrs := ctorStrs.push s!"  {s}"
  let hdr := if binderStr.isEmpty then s!"inductive {shortName}{retStr} where" else s!"inductive {shortName} {binderStr}{retStr} where"
  let src := hdr ++ "\n" ++ String.intercalate "\n" ctorStrs.toList
  elabCommandString stx src
  liftCoreM (registerDistillName fullName title (kind? := some .inductive_))
  let mut notLines : Array String := #[]
  for (ctorName, clauses) in ctorNotations do
    notLines := notLines ++ (← elabNotationClauses (shortName ++ ctorName) (fullName ++ ctorName) clauses)
  if let some fullSpan := mkRpcSpan? (← getFileMap) stx stx then
    let leanFull := String.intercalate "\n" ([s!"@[distill_name {title}]", src] ++ notLines.toList)
    pushInfoLeaf (.ofCustomInfo {
      stx
      value := Dynamic.mk (DistillDeclMeta.mk fullName .english fullSpan none (some "inductive") (some leanFull))
    })

end Distill.English
