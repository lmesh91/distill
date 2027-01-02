import Distill.Core.Document
import Distill.Core.RenderCache
import Distill.Informalize
import Distill.Informalize.Symbols

/-!
# Translating one command

`translateCommand` gives everything that the editor shows for one top-level command: its
declarations in both languages, highlighting, formulas and what their symbols mean. It depends on
nothing but the command's `InfoTree`, so the result can be kept for as long as the command is
unchanged. `Distill.Translation.Document` puts the commands of a file together.
-/

open Lean Server Elab Meta Distill.Core Distill.Informalize

namespace Distill

/-! ## InfoTree Semantic Tokens -/

/-- Classify a global constant name into a frontend semantic-highlight token category. -/
private def classifyConstM (decl : Name) : MetaM String := do
  if decl == ``sorryAx then return "sorry"
  let env ← getEnv
  match env.find? decl with
  | some (.thmInfo _) => return "theorem"
  | some (.ctorInfo _) => return "constructor"
  | some (.inductInfo _) => return "type"
  | some (.defnInfo info) => return if info.type.isSort then "type" else "definition"
  | some (.axiomInfo info) =>
    let isP ← try Meta.isProp info.type catch _ => pure false
    return if isP then "theorem" else "definition"
  | _ => return "definition"

/-- Extract deduplicated 0-based single-line semantic tokens from an `InfoTree` for variables,
hypotheses, definitions, theorems, constructors, types, and `sorry`/`admit`. -/
def extractSemanticTokens (tree : InfoTree) : IO (Array SemanticToken) := do
  let some ctx := commandContext? tree | return #[]
  let fm := ctx.fileMap
  let mut tokens : Array SemanticToken := #[]
  let mut seen : Std.HashSet (Nat × Nat × Nat) := {}
  let addTok (pos endPos : String.Pos.Raw) (tokType : String) (leanName? : Option String)
      (tokens : Array SemanticToken) (seen : Std.HashSet (Nat × Nat × Nat)) :
      Array SemanticToken × Std.HashSet (Nat × Nat × Nat) :=
    let start := editorPosition fm pos
    let stop := editorPosition fm endPos
    if start.line != stop.line || stop.column ≤ start.column then (tokens, seen)
    else
      let key := (start.line - 1, start.column, stop.column - start.column)
      if seen.contains key then (tokens, seen)
      else
        let tok : SemanticToken := {
          line := key.1
          startChar := key.2.1
          length := key.2.2
          tokenType := tokType
          leanName?
        }
        (tokens.push tok, seen.insert key)
  let infos := tree.deepestNodes fun _ info _ =>
    match info with
    | .ofTermInfo ti =>
      if ti.stx.isIdent then some (Sum.inl ti) else none
    | .ofTacticInfo ti =>
      if (ti.stx.getPos? (canonicalOnly := true)).isSome then some (Sum.inr ti) else none
    | _ => none
  for item in infos do
    match item with
    | .inl ti =>
      let pos? := ti.stx.getPos? (canonicalOnly := true)
      let endPos? := ti.stx.getTailPos? (canonicalOnly := true)
      if let (some pos, some endPos) := (pos?, endPos?) then
        match ti.expr.consumeMData with
        | .const c _ =>
          let tokType ←
            try ctx.runMetaM ti.lctx (classifyConstM c) catch _ => pure "definition"
          let (t', s') := addTok pos endPos tokType (some (toString c)) tokens seen
          tokens := t'
          seen := s'
        | .fvar fv =>
          let isPropVar ←
            match ti.lctx.find? fv with
            | some ldecl =>
              try ctx.runMetaM ti.lctx (Meta.isProp ldecl.type) catch _ => pure false
            | none => pure false
          let tokType := if isPropVar then "hypothesis" else "variable"
          let name? := (ti.lctx.find? fv).map (fun d => toString d.userName.eraseMacroScopes)
          let (t', s') := addTok pos endPos tokType name? tokens seen
          tokens := t'
          seen := s'
        | _ => pure ()
    | .inr ti =>
      if let some head := ti.stx.getHead? then
        let pos? := head.getPos? (canonicalOnly := true)
        let endPos? := head.getTailPos? (canonicalOnly := true)
        if let (some pos, some endPos) := (pos?, endPos?) then
          let raw := (head.reprint.getD "").trimAscii.toString
          if raw == "sorry" || raw == "admit" then
            let (t', s') := addTok pos endPos "sorry" (some raw) tokens seen
            tokens := t'
            seen := s'
  return tokens

/-- True when `raw` has only words and names, such as `Nat.succ` or `well-founded`. Every other sign makes it a formula, whoever has declared it. -/
private def isPlainProseOrIdent (raw : String) : Bool :=
  raw.all fun c => c.isWhitespace || c.isAlphanum || isLetterLike c || isSubScriptAlnum c || "-._',\"`".contains c

/-- True when `raw` is a single-letter math variable optionally followed by subscript digits,
underscores, or primes (e.g. `x`, `x₁`, `x'`, `a_0`). -/
private def isShortMathVar (raw : String) : Bool :=
  raw != "." && raw != "-" && raw.length == 1 || isOneLetter raw

/-- The words of two letters or more and the commas of `raw`, except for what is between braces: `{n ∈ ℤ | n is even}` is read as a whole -/
private def wordsAndCommas (raw : String) : Array String := Id.run do
  let mut found := #[]
  let mut word := ""
  let mut (braces, brackets) := (0, 0)
  for c in raw.toList ++ [' '] do
    if c.isAlpha then word := word.push c; continue
    if word.length > 1 && braces == 0 then found := found.push word
    word := ""
    if c == '{' then braces := braces + 1
    if c == '}' then braces := braces - 1
    if c == '(' || c == '[' || c == '⟨' then brackets := brackets + 1
    if c == ')' || c == ']' || c == '⟩' then brackets := brackets - 1
    if c == ',' && braces == 0 && brackets == 0 then found := found.push ","
  return found

/-- What the author has written in a formula, without the English in it. Some formulas on paper belong to the grammar of sentences, such as `2xy`. They
have no words of their own. -/
private partial def leavesOf (stx : Syntax) : Array String := match stx with
  | .ident _ raw x _ => #[raw.toString, toString x.eraseMacroScopes]
  | .atom _ s => #[s]
  | .node _ kind args =>
    let isWord (s : Syntax) := s.isAtom && s.getAtomVal.trimAscii.toString.length > 1 && s.getAtomVal.trimAscii.all Char.isAlpha
    if kind.toString.startsWith "Distill.English." && (stx.find? isWord).isSome then #[] else args.flatMap leavesOf
  | .missing => #[]

/-- Whether `stx` has every word and every comma of its text. If not, it has been made of a sentence: "x, y ∈ A" is not the formula `x ∈ A`, and "the
union of A and B is A ∪ B" is not `A ∪ B = A ∪ B`. -/
private def saysAllOf (stx : Syntax) (raw : String) : Bool :=
  let parts := wordsAndCommas raw
  parts.isEmpty || (let leaves := leavesOf stx; parts.all fun part =>
    leaves.any (fun leaf => (leaf.splitOn part).length > 1) ||
      -- `ab` is a product.
      part != "," && part.toList.all fun c => leaves.contains c.toString)

private def hasOpenParts (ctx : ContextInfo) (ti : TermInfo) : IO Bool := do
  try ctx.runMetaM ti.lctx (return (← instantiateMVars ti.expr).hasExprMVar) catch _ => return true

/-- Extract maximal non-overlapping elaborated term/prop math spans from an `InfoTree`, rendering
each expression to LaTeX directly from Lean's elaborated `Expr` and the active notation registry.
Line numbers in the returned `MathSpan`s are 0-based (matching LSP positions). -/
def extractMathSpans (tree : InfoTree) (symbolTable : SymbolTable := {}) :
    IO (Array MathSpan × SymbolTable) := do
  let some topCtx := commandContext? tree | return (#[], symbolTable)
  let mut table := { symbolTable with types := {} }
  -- Long proofs repeat the same formulas, and rendering one is the slow part.
  let mut rendered : Std.HashMap Expr (String × Array SymbolRef) := {}
  let fm := topCtx.fileMap
  let rawNodes := tree.collectNodesBottomUp fun ctx info _ acc =>
    match info with
    | .ofTermInfo ti =>
      let pos? := ti.stx.getPos? (canonicalOnly := true)
      let endPos? := ti.stx.getTailPos? (canonicalOnly := true)
      match pos?, endPos? with
      | some pos, some endPos =>
        let start := editorPosition fm pos
        let stop := editorPosition fm endPos
        let rawSrc := (String.Pos.Raw.extract fm.source pos endPos).trimAscii.toString
        let entry := (ctx, ti, start.line - 1, start.column, stop.line - 1, stop.column, rawSrc)
        if ti.isBinder then
          let okVar :=
            ti.stx.isIdent && start.line == stop.line && stop.column > start.column &&
            !rawSrc.isEmpty && isShortMathVar rawSrc
          if okVar then entry :: acc else acc
        else if start.line == stop.line && stop.column > start.column && !rawSrc.isEmpty then
          let stxKind := ti.stx.getKind.toString
          if stxKind == "Lean.Parser.Command.declId" || stxKind.startsWith "Distill.English." then
            acc
          else if ti.stx.isIdent then
            match ti.expr.consumeMData with
            | .const c _ =>
              if c == ``EmptyCollection.emptyCollection || (numbersToLatex? c).isSome then entry :: acc else acc
            | .fvar _ =>
              if isShortMathVar rawSrc then entry :: acc else acc
            | _ => acc
          else if !isPlainProseOrIdent rawSrc then
            entry :: acc
          -- `R a x` looks like words, but is a formula.
          else if ti.stx.isOfKind ``Lean.Parser.Term.app && ti.expr.getAppFn.isFVar then
            entry :: acc
          else acc
        else acc
      | _, _ => acc
    | _ => acc
  -- What has been made of a sentence, such as "the union of A and B is A ∪ B", is no formula, and its sides can be.
  let mut found := rawNodes.filter fun (_, ti, _, _, _, _, raw) => saysAllOf ti.stx raw
  for (ctx, ti, _, _, _, _, raw) in rawNodes do
    if saysAllOf ti.stx raw then continue
    let #[l, .atom .., r] := ti.stx.getArgs | continue
    let e ← try ctx.runMetaM ti.lctx (return (← instantiateMVars ti.expr).consumeMData) catch _ => pure ti.expr
    if e.getAppNumArgs < 2 then continue
    for (side, value) in [(l, e.appFn!.appArg!), (r, e.appArg!)] do
      let some range := side.getRange? (canonicalOnly := true) | continue
      let (start, stop) := (editorPosition fm range.start, editorPosition fm range.stop)
      let raw := (String.Pos.Raw.extract fm.source range.start range.stop).trimAscii.toString
      if start.line == stop.line && !side.getKind.toString.startsWith "Distill.English." && !isPlainProseOrIdent raw && saysAllOf side raw then
        found := (ctx, { ti with stx := side, expr := value }, start.line - 1, start.column, stop.line - 1, stop.column, raw) :: found
  -- Sort by (startLine asc, startCol asc, spanLen desc) and keep maximal non-overlapping spans
  -- per line so sub-expressions are absorbed by their enclosing formula.
  let sorted := found.mergeSort fun a b =>
    let (_, _, al, ac, _, ae, _) := a
    let (_, _, bl, bc, _, be, _) := b
    if al != bl then al < bl
    else if ac != bc then ac < bc
    else (ae - ac) > (be - bc)
  let mut kept : Array (ContextInfo × TermInfo × Nat × Nat × Nat × Nat × String) := #[]
  for item in sorted do
    let (_, _, ln, sc, _, ec, _) := item
    -- Kept spans on a line end further and further right, so only the last one can cover this.
    let covered := kept.back?.any fun (_, _, kln, ksc, _, kec, _) =>
      kln == ln && ksc <= sc && ec <= kec
    if !covered then
      kept := kept.push item
    -- A sentence can have been read more than once, and then not each reading knows what a number in it is.
    else if let some (ctx, ti, kln, ksc, _, kec, _) := kept.back? then
      if kln == ln && ksc == sc && kec == ec && (← hasOpenParts ctx ti) then
        if !(← hasOpenParts item.1 item.2.1) then kept := kept.pop.push item
  let mut spans : Array MathSpan := #[]
  for (ctx, ti, sl, sc, el, ec, raw) in kept do
    let e ← try ctx.runMetaM ti.lctx (return (← instantiateMVars ti.expr).consumeMData) catch _ => pure ti.expr.consumeMData
    if !e.hasSorry && !e.getUsedConstants.contains ``sorryAx then
      let (latex, symbols) ← match rendered[e]? with
        | some r => pure r
        | none => do
          let latex ← try ctx.runMetaM ti.lctx (exprToLatex e) catch _ => pure raw
          let (symbols, table') ←
            try ctx.runMetaM ti.lctx (collectSymbols e table) catch _ => pure (#[], table)
          table := table'
          rendered := rendered.insert e (latex, symbols)
          pure (latex, symbols)
      -- Lean's name for what it does not know is `?m.3`.
      if (latex.splitOn "sorry").length <= 1 && (latex.splitOn "?m.").length <= 1 && (latex.splitOn "? \\mathrm{m").length <= 1 then
        spans := spans.push {
          startLine := sl
          startCol := sc
          endLine := el
          endCol := ec
          raw
          latex
          symbols
        }
  return (spans, table)

/-- The words of concepts in the English that the command was written in. -/
def extractWordSpans (tree : InfoTree) (table : SymbolTable) : IO (Array WordSpan × SymbolTable) := do
  let some ctx := commandContext? tree | return (#[], table)
  let fm := ctx.fileMap
  let uses := tree.collectNodesBottomUp fun _ info _ acc => Id.run do
    let .ofCustomInfo { stx, value } := info | return acc
    let some use := value.get? ConceptUse | return acc
    let some range := stx.getRange? (canonicalOnly := true) | return acc
    return (range, use.id) :: acc
  let uses := uses.eraseDupsBy (·.1 == ·.1) |>.mergeSort (·.1.start ≤ ·.1.start)
  -- "subset of" is one name. Lean has a token for each word.
  let mut names : Array (Syntax.Range × Name) := #[]
  for (range, id) in uses do
    if let some (before, id') := names.back? then
      let between := String.Pos.Raw.extract fm.source before.stop range.start
      if id == id' && between.all (· == ' ') then
        names := names.pop.push ({ before with stop := range.stop }, id)
        continue
    names := names.push (range, id)
  let mut spans := #[]
  let mut table := table
  for (range, id) in names do
    let some c := conceptById? ctx.env id | continue
    let (start, stop) := (editorPosition fm range.start, editorPosition fm range.stop)
    let raw := String.Pos.Raw.extract fm.source range.start range.stop
    unless areTelling (raw.splitOn " ") do continue
    let (atom, table') ← ctx.runMetaM {} (table.intern s!"{id} as {raw}" (c.hoverInfo raw))
    table := table'
    spans := spans.push { line := start.line - 1, startCol := start.column
                          endCol := stop.column, raw, atom : WordSpan }
  -- "By the Corollary to Lemma 2": a theorem has a card wherever a sentence names it, and not only where Lean would say the same words.
  let cited := tree.collectNodesBottomUp fun _ info _ acc => Id.run do
    let .ofTermInfo ti := info | return acc
    let .const c _ := ti.expr | return acc
    unless ti.stx.getKind.toString.startsWith "Distill.English." || ti.stx.isOfKind nullKind do return acc
    let some range := ti.stx.getRange? (canonicalOnly := true) | return acc
    return (range, c) :: acc
  for (range, c) in cited.eraseDupsBy (·.1 == ·.1) do
    if names.any fun (r, _) => r.start < range.stop && range.start < r.stop then continue
    let (start, stop) := (editorPosition fm range.start, editorPosition fm range.stop)
    unless start.line == stop.line do continue
    let written := String.Pos.Raw.extract fm.source range.start range.stop
    -- "by the definition of congruence"
    let raw := ["by ", "By ", "the "].foldl (init := written) fun raw word => ((raw.dropPrefix? word).map (·.toString)).getD raw
    if raw.isEmpty then continue
    let (atom, table') ← ctx.runMetaM {} <| table.intern s!"{c} as {raw}" do
      let isTheorem := (← getEnv).find? c matches some (.thmInfo _)
      constHoverInfo (← if isTheorem then thmAtomKind c else pure .definition) raw c
    table := table'
    spans := spans.push { line := start.line - 1, startCol := start.column + (written.length - raw.length), endCol := stop.column, raw, atom : WordSpan }
  return (spans, table)

/-- What a command such as `distill phrase` declares: words, with what they mean. It is shown like a
definition, with `others` that mean the same right below it, in the environment after them. Words that sentences cannot introduce, or several at once, stay as they are written. -/
def wordsDeclaration? (tree : InfoTree) (hasErrors : Bool) (after? : Option Environment := none) (others : Array Concept := #[]) : IO (Option InteractiveDecl) := do
  let some ctx := commandContext? tree | return none
  let made := tree.collectNodesBottomUp fun _ info _ acc => match info with
    | .ofCustomInfo { value, .. } => (value.get? ConceptMade).toList ++ acc
    | _ => acc
  let [{ id }] := made | return none
  let some c := (getConcepts ctx.env).byId.get? id | return none
  let some stx := (tree.collectNodesBottomUp fun _ info _ acc => match info with
    | .ofCommandInfo { stx, .. } => acc ++ [stx]
    | _ => acc).getLast? | return none
  let some range := stx.getRange? (canonicalOnly := true) | return none
  let some (sentences, leanHeader?) ← try ctx.runMetaM {} (withEnv (after?.getD ctx.env) (sayConceptMade? c others)) catch _ => pure none | return none
  let start := editorPosition ctx.fileMap range.start
  let stop := editorPosition ctx.fileMap range.stop
  let span : RpcSpan :=
    { startLine := start.line - 1, startChar := start.column, endLine := stop.line - 1, endChar := stop.column }
  let english := "\n".intercalate ("distill phrase" :: sentences.toList.map ("  " ++ ·.source))
  return some {
    -- "{m} and {n} have the same parity"
    id := makeDocumentId (toString id) [], declName := toString id, title? := some (c.words.dropPrefix "and ").toString, role := "definition"
    span, headerSpan? := some span, headerOrigin := if stx.isOfKind ``conceptCmd then .lean else .english
    isTermProof := true, meaning? := meaningOf? ctx.env .anonymous c.value
    statement? := some (joinSentences sentences.toList).text
    englishHeader? := ← if stx.isOfKind ``conceptCmd then some <$> English.readWordsAgain { ctx with env := after?.getD ctx.env } c.value english else pure none
    leanHeader?, fullEnglish? := some english
    verification := .fromCheck (stmtOk := !hasErrors) (proofOk := !hasErrors) (hasSorry := false)
      (hasGaps := false) (hasDisallowedAxiom := false) (disallowedAxioms := #[])
    steps := #[] }

/-- A `notation` command or an instance gives a symbol to a definition, which can be anywhere else in
the file. `true` if `target`, as written there, is the definition `declName`. -/
def notationIsFor (target declName : Name) : Bool :=
  target == declName || s!"{declName}".endsWith s!".{target}" || s!"{target}".endsWith s!".{declName}"

/-- The notation in `fileNotations` that belongs to `declName`. -/
def notationsFor (fileNotations : Array (Name × NotationEntry)) (declName : Name) :
    Array NotationEntry :=
  fileNotations.filterMap fun (target, entry) =>
    if notationIsFor target declName then some entry else none

/-- What a command says, and the facts that decide when that can change. -/
structure CommandResult where
  translation : CommandTranslation
  /-- The declarations that were translated, as Lean has them. -/
  extracted : Array ExtractedDecl
  /-- Notation that this command gives to definitions of the file. -/
  notations : Array (Name × NotationEntry)
  /-- The Lean for some step is not confirmed yet: see `shownLean?`. -/
  isDraft : Bool

/-- The command that a tree is about. -/
def commandOf? (tree : InfoTree) : Option Syntax :=
  (tree.collectNodesBottomUp fun _ info _ acc => match info with
    | .ofCommandInfo ci => acc ++ [ci.stx]
    | _ => acc).getLast?

/-- Translate the command `tree`, whose first line is `line`. `extraNotations` is the notation that
other commands of the file give to a definition, and `before?` is Lean's environment above the command. With `isOnlyChecked`, nobody
reads it: there are no formulas and no steps. `atEnd?` is the environment at the end of the file, which has the words that commands below give to a definition. With `isDraft`, nobody waits for what `shownLean?` has to look at. `details`
says which steps have their details. -/
def translateCommand (cache : RenderCache) (tree : InfoTree) (hasErrors : Bool)
    (extraNotations : Name → Array NotationEntry := fun _ => #[]) (line : Nat := 0) (before? : Option Environment := none)
    (above : Array CommandAbove := #[]) (environmentAbove? : Nat → Option Environment := fun _ => none) (isOnlyChecked : Bool := false)
    (isDraft : Bool := false) (details : Details := .ofAll) (atEnd? : Option Environment := none) : IO CommandResult := do
  let notations := extractFileNotations tree
  let unconfirmed ← IO.mkRef false
  let tree ← cache.attach tree
  let semanticTokens ← if isOnlyChecked then pure #[] else try extractSemanticTokens tree catch _ => pure #[]
  let (mathSpans, symbols) ← if isOnlyChecked then pure (#[], {}) else try extractMathSpans tree catch _ => pure (#[], {})
  let (wordSpans, symbols) ← if isOnlyChecked then pure (#[], symbols) else try extractWordSpans tree symbols catch _ => pure (#[], symbols)
  let extracted ← extractTree tree (if isDraft then some unconfirmed else none) (if isOnlyChecked then .ofNone else details)
  let declarations ← extracted.filterMapM fun d => do
    -- A program that works with Lean's syntax is Lean, as other commands are.
    if d.headerOrigin != .english && isProgram d.ctx.env d.declName then return none
    let said ← informalizeDecl d (hasErrors := hasErrors) (isOnlyChecked := isOnlyChecked) (extraNotations := extraNotations d.declName) (before? := before?) (below? := atEnd?)
    -- Any other instance is Lean, too.
    let isSaid := d.role != "instance" || d.headerOrigin == .english || said.englishHeader?.any (· matches .exact ..)
    return if isSaid then some said else none
  let declarations := declarations ++ (← if extracted.isEmpty then wordsDeclaration? tree hasErrors else pure none).toArray
  -- What a reader would have to know from above: a name of Lean in the text, or in what it says.
  let kinds := above.flatMap fun c => if c.stx[1].isOfKind ``Lean.Parser.Command.structure then c.names else #[]
  let named := if kinds.isEmpty then #[] else
    let stx := (commandOf? tree).getD .missing
    kinds.filter fun kind =>
      (stx.find? fun | .ident _ _ x _ => x.components.contains (.mkSimple kind.getString!) | _ => false).isSome ||
        extracted.any fun d => (d.declType.find? fun
          -- With its operations by their names: `Ops.add a b`
          | .const c _ => c == kind || (c.getPrefix == kind && d.ctx.env.isProjectionFn c)
          | _ => false).isSome
  -- With the commands above it, it can be one definition.
  let group? ← do
    let #[d] := extracted | pure none
    if hasErrors || d.headerOrigin == .english then pure none else
      let some group ← (try d.ctx.runMetaM {} (groupOf? d.declName ((commandOf? tree).getD .missing) above environmentAbove?) catch _ => pure none) | pure none
      let said ← informalizeDecl d (extraNotations := extraNotations d.declName) (group? := some group) (below? := atEnd?)
      let leanHeader? := (commandOf? tree).bind fun stx => Faithful.ofAuthors (group.written.push stx)
      pure <| if said.englishHeader?.any (· matches .exact ..) then some { above := group.written.size, whole := { said with leanHeader? }, hidden := group.operations.name } else none
  let translation : CommandTranslation :=
    { group?, named, declarations, semanticTokens, mathSpans, wordSpans, symbolAtoms := symbols.atoms }
  return { translation := translation.shift (-line), extracted, notations, isDraft := ← unconfirmed.get }

end Distill
