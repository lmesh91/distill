import Lean.Data.Json
import Distill.Informalizer.Invariants

/-!
# Bidirectional Representation: `NodeId`, `DocumentRevision`, `MathIntent`, & Conflicts

Implements the core bidirectional types specified in `docs/bidirectional/SPECIFICATION.md`
(without an AI proposal layer):

* **`NodeId` (Spec I-2.1):** Stable semantic document identity across structural edits,
  kept separate from `StructuralPath` (`makeDocumentId`) and `ElaborationId` (`MVarId`/`FVarId`).
* **`DocumentRevision` (Spec I-2.4):** Composite revision vector tracking authored English,
  authored Lean, semantic IR, and elaboration revisions independently.
* **Four Orthogonal Dimensions (Spec I-1.2):** `Origin`, `InterpretationStatus`,
  `VerificationStatus`, and `CorrespondenceStatus` — none may substitute for another.
* **`MathIntent` (Spec §1):** Algebraic representation of authored mathematical intent
  with explicit `unresolved | ambiguous | elaborated | rejected` states and candidate
  interpretations.
* **`ConflictKind` & `Conflict` (Spec I-3.3):** Typed taxonomy (`semantic`, `interpretation`,
  `synchronization`, `verification`) so divergences are surfaced rather than silently overwritten.
-/

namespace Distill.Bidirectional

open Lean Distill.Informalizer

/-! ## Stable Semantic Identity (`NodeId`) -/

/-- Stable semantic identity for a document node, preserved across structural edits via
reconciliation (distinct from `StructuralPath` and Lean's ephemeral `MVarId`/`FVarId`). -/
structure NodeId where
  id : Nat
  deriving Inhabited, Repr, BEq, DecidableEq, Hashable, FromJson, ToJson

def NodeId.toString (n : NodeId) : String := s!"node:{n.id}"

/-! ## Composite Revision Tracking (`DocumentRevision`) -/

/-- Composite revision vector for bidirectional English↔Lean editing (Spec I-2.4). -/
structure DocumentRevision where
  revisionId : Nat := 0
  authoredEnglishRevision : Nat := 0
  authoredLeanRevision : Nat := 0
  semanticRevision : Nat := 0
  elaborationRevision : Nat := 0
  deriving Inhabited, Repr, BEq, DecidableEq, FromJson, ToJson

/-- Advances the English authored revision and overall revision ID. -/
def DocumentRevision.bumpEnglish (r : DocumentRevision) : DocumentRevision :=
  { r with
    revisionId := r.revisionId + 1
    authoredEnglishRevision := r.authoredEnglishRevision + 1 }

/-- Advances the Lean authored revision and overall revision ID. -/
def DocumentRevision.bumpLean (r : DocumentRevision) : DocumentRevision :=
  { r with
    revisionId := r.revisionId + 1
    authoredLeanRevision := r.authoredLeanRevision + 1 }

/-- Advances the semantic and elaboration revisions after a synchronized check. -/
def DocumentRevision.syncBoth (r : DocumentRevision) : DocumentRevision :=
  { r with
    revisionId := r.revisionId + 1
    semanticRevision := r.semanticRevision + 1
    elaborationRevision := r.elaborationRevision + 1 }

/-! ## Four Orthogonal Status Dimensions (Spec I-1.2) -/

/-- Where a mathematical statement or step originated. -/
inductive Origin where
  | userAuthored
  | imported
  | synthesized
  deriving Inhabited, Repr, BEq, DecidableEq

instance : ToJson Origin where
  toJson
    | .userAuthored => "userAuthored"
    | .imported => "imported"
    | .synthesized => "synthesized"

instance : FromJson Origin where
  fromJson? j := do
    match ← j.getStr? with
    | "userAuthored" => pure .userAuthored
    | "imported" => pure .imported
    | "synthesized" => pure .synthesized
    | other => throw s!"unknown origin: {other}"

/-- Whether the formal interpretation matches the author's mathematical intent. -/
inductive InterpretationStatus where
  | confirmed
  | unconfirmed
  | disputed
  deriving Inhabited, Repr, BEq, DecidableEq

instance : ToJson InterpretationStatus where
  toJson
    | .confirmed => "confirmed"
    | .unconfirmed => "unconfirmed"
    | .disputed => "disputed"

instance : FromJson InterpretationStatus where
  fromJson? j := do
    match ← j.getStr? with
    | "confirmed" => pure .confirmed
    | "unconfirmed" => pure .unconfirmed
    | "disputed" => pure .disputed
    | other => throw s!"unknown interpretation status: {other}"

/-- Whether alignment between the authored English and Lean source has been established. -/
inductive CorrespondenceStatus where
  | verified
  | unknown
  | disputed
  deriving Inhabited, Repr, BEq, DecidableEq

instance : ToJson CorrespondenceStatus where
  toJson
    | .verified => "verified"
    | .unknown => "unknown"
    | .disputed => "disputed"

instance : FromJson CorrespondenceStatus where
  fromJson? j := do
    match ← j.getStr? with
    | "verified" => pure .verified
    | "unknown" => pure .unknown
    | "disputed" => pure .disputed
    | other => throw s!"unknown correspondence status: {other}"

/-- Four independent status dimensions for any bidirectional claim or proof step (Spec I-1.2). -/
structure ClaimStatus where
  origin : Origin := .userAuthored
  interpretation : InterpretationStatus := .unconfirmed
  verification : VerificationStatus := .unverified
  correspondence : CorrespondenceStatus := .unknown
  deriving Inhabited, Repr, BEq, DecidableEq, FromJson, ToJson

/-- A claim is fully trusted if and only if Lean verified it, the author confirmed the
interpretation, and source correspondence is verified. None of the three substitutes for another. -/
def ClaimStatus.isFullyTrusted (s : ClaimStatus) : Bool :=
  s.verification == .verified &&
  s.interpretation == .confirmed &&
  s.correspondence == .verified

/-! ## `MathIntent` (Unresolved, Ambiguous, Elaborated, Rejected) -/

/-- One candidate formalization of an authored English statement or proof step. -/
structure SemanticInterpretation where
  id : String
  label : String
  leanCode : String
  explanation : String := ""
  deriving Inhabited, Repr, BEq, DecidableEq, FromJson, ToJson

/-- Algebraic elaboration state of a `MathIntent` (Spec §1). -/
inductive ElaborationState where
  | unresolved (hint : String)
  | ambiguous
  | elaborated (leanCode : String)
  | rejected (diagnostics : Array String)
  deriving Inhabited, Repr, BEq, DecidableEq

instance : ToJson ElaborationState where
  toJson
    | .unresolved hint => Json.mkObj [("kind", "unresolved"), ("hint", hint)]
    | .ambiguous => Json.mkObj [("kind", "ambiguous")]
    | .elaborated code => Json.mkObj [("kind", "elaborated"), ("leanCode", code)]
    | .rejected diags => Json.mkObj [("kind", "rejected"), ("diagnostics", toJson diags)]

instance : FromJson ElaborationState where
  fromJson? j := do
    match ← j.getObjValAs? String "kind" with
    | "unresolved" => pure (.unresolved ((j.getObjValAs? String "hint").toOption.getD ""))
    | "ambiguous" => pure .ambiguous
    | "elaborated" => pure (.elaborated (← j.getObjValAs? String "leanCode"))
    | "rejected" => pure (.rejected ((j.getObjValAs? (Array String) "diagnostics").toOption.getD #[]))
    | other => throw s!"unknown elaboration state: {other}"

/-- Preserves authored English text alongside candidate formalizations, user disambiguation,
elaboration outcome, and orthogonal status dimensions. -/
structure MathIntent where
  nodeId : NodeId
  surface : String
  candidates : Array SemanticInterpretation := #[]
  selected? : Option SemanticInterpretation := none
  elaboration : ElaborationState := .unresolved ""
  status : ClaimStatus := {}
  deriving Inhabited, Repr, BEq, FromJson, ToJson

/-- Computes the honest `VerificationStatus` permitted for a `MathIntent` given whether Lean
accepted the resulting proof without `sorry` or gaps. -/
def MathIntent.effectiveVerification (intent : MathIntent) (kernelAccepted : Bool)
    (hasSorry hasGaps : Bool) : VerificationStatus :=
  match intent.elaboration with
  | .unresolved _ => .unverified
  | .ambiguous => .unverified
  | .rejected _ => .error
  | .elaborated _ =>
    (VerificationSummary.fromCheck true kernelAccepted hasSorry hasGaps #[]).status

/-! ## Typed Conflict Taxonomy (Spec I-3.3) -/

/-- The four distinct conflict categories required by Specification I-3.3. -/
inductive ConflictKind where
  | semantic
  | interpretation
  | synchronization
  | verification
  deriving Inhabited, Repr, BEq, DecidableEq

instance : ToJson ConflictKind where
  toJson
    | .semantic => "semantic"
    | .interpretation => "interpretation"
    | .synchronization => "synchronization"
    | .verification => "verification"

instance : FromJson ConflictKind where
  fromJson? j := do
    match ← j.getStr? with
    | "semantic" => pure .semantic
    | "interpretation" => pure .interpretation
    | "synchronization" => pure .synchronization
    | "verification" => pure .verification
    | other => throw s!"unknown conflict kind: {other}"

/-- A surfaced conflict between authored English, authored Lean, and formal elaboration. -/
structure Conflict where
  kind : ConflictKind
  nodeId? : Option NodeId := none
  message : String
  resolutions : Array String := #[]
  deriving Inhabited, Repr, BEq, FromJson, ToJson

/-- Detects a synchronization conflict when both authored English and authored Lean have
advanced since the last shared `base` revision (Spec I-3.3). -/
def detectSyncConflict (base current : DocumentRevision) : Option Conflict :=
  if current.authoredEnglishRevision > base.authoredEnglishRevision &&
     current.authoredLeanRevision > base.authoredLeanRevision then
    some {
      kind := .synchronization
      message := "Both English and Lean were edited since the last sync."
      resolutions := #["Keep English edit and update Lean", "Keep Lean edit and refresh English"]
    }
  else none

/-! ## NodeId Edit Reconciliation -/

/-- One anchor record mapping a stable `NodeId` to its current `StructuralPath` and content key. -/
structure NodeAnchor where
  nodeId : NodeId
  structuralPath : String
  contentKey : String
  deriving Inhabited, Repr, BEq, FromJson, ToJson

/-- Reconciles `newPathsAndKeys` against `previous` anchors so existing steps retain their
stable `NodeId` across sibling insertions/deletions, while newly inserted steps receive fresh
monotonic `NodeId`s starting at `nextId`. -/
def reconcileNodeIds (previous : Array NodeAnchor) (newPathsAndKeys : Array (String × String))
    (nextId : Nat) : Array NodeAnchor × Nat := Id.run do
  let mut used : Std.HashSet Nat := {}
  let mut out : Array NodeAnchor := #[]
  let mut curNext := nextId
  for (path, key) in newPathsAndKeys do
    -- 1. Prefer exact (path, key) match
    let exact? := previous.find? fun a =>
      !used.contains a.nodeId.id && a.structuralPath == path && a.contentKey == key
    -- 2. Otherwise match by contentKey (survives sibling insertion/deletion)
    let byKey? := previous.find? fun a =>
      !used.contains a.nodeId.id && !key.isEmpty && a.contentKey == key
    -- 3. Otherwise allocate a fresh monotonic NodeId
    match exact? <|> byKey? with
    | some matched =>
      used := used.insert matched.nodeId.id
      out := out.push { nodeId := matched.nodeId, structuralPath := path, contentKey := key }
    | none =>
      let nid : NodeId := { id := curNext }
      used := used.insert curNext
      curNext := curNext + 1
      out := out.push { nodeId := nid, structuralPath := path, contentKey := key }
  return (out, curNext)


/-! ## Correspondence & Provenance (`ProvenanceRecord`) -/

/-- Tracks exact authored-to-Lean correspondence and verification provenance for a step or declaration. -/
structure ProvenanceRecord where
  nodeId : String
  documentRevision : Nat := 0
  authoredSpanStart : Nat := 0
  authoredSpanEnd : Nat := 0
  parsedKind : String := ""
  leanStartLine : Nat := 0
  leanEndLine : Nat := 0
  verified : Bool := false
  status : String := ""
  deriving Inhabited, Repr, BEq, DecidableEq, FromJson, ToJson

/-! ## Declaration Kinds, Context-Aware Suggestions & Source Splicing -/

/-- Kind of top-level item composed from English. -/
inductive ComposedDeclKind where
  | theorem
  | lemma
  | definition
  | concept
  | note
  deriving Inhabited, Repr, BEq, DecidableEq

instance : ToJson ComposedDeclKind where
  toJson
    | .theorem => "theorem"
    | .lemma => "lemma"
    | .definition => "definition"
    | .concept => "concept"
    | .note => "note"

instance : FromJson ComposedDeclKind where
  fromJson? j := do
    match ← j.getStr? with
    | "theorem" => pure .theorem
    | "lemma" => pure .lemma
    | "definition" => pure .definition
    | "concept" => pure .concept
    | "note" => pure .note
    | other => throw s!"unknown decl kind: {other}"

/-- One context-aware English proof step suggestion. -/
structure EnglishSuggestion where
  id : String
  label : String
  english : String
  leanPreview : String
  category : String
  detail : String
  deriving Inhabited, Repr, BEq, FromJson, ToJson

private def leadingIndent (line : String) : String :=
  String.ofList (line.toList.takeWhile (fun c => c == ' ' || c == '\t'))

private def stripLineComment (line : String) : String :=
  match line.splitOn "--" with
  | head :: _ => head.trimAscii.toString
  | [] => ""

/-- Detects whether `line` is a `sorry` placeholder (`sorry`, `· sorry`, `. sorry`, or
`| <pat> => sorry`), returning `(linePrefix?, bodyIndent)` when so. -/
def detectSorryLine (line : String) : Option (Option String × String) :=
  let ind := leadingIndent line
  let code := stripLineComment line
  if code == "sorry" then
    some (none, if ind.isEmpty then "  " else ind)
  else if code.startsWith "·" then
    let rest := (code.drop 1).trimAscii.toString
    if rest == "sorry" then
      some (some (ind ++ "· "), ind ++ "  ")
    else none
  else if code.startsWith "." then
    let rest := (code.drop 1).trimAscii.toString
    if rest == "sorry" then
      some (some (ind ++ ". "), ind ++ "  ")
    else none
  else if code.startsWith "|" then
    match code.splitOn "=>" with
    | [lhs, rhs] =>
      if rhs.trimAscii.toString == "sorry" then
        some (some (ind ++ lhs.trimAsciiEnd.toString ++ " => "), ind ++ "  ")
      else none
    | _ => none
  else none

/-- Splices `tacticCode` into `leanSource` at 0-based `targetLine..endLine`, preserving all
surrounding lines, comments, bullet prefixes (`·`), match arms (`| pat =>`), and formatting. -/
def spliceLeanStep (leanSource : String) (targetLine : Nat) (endLine : Nat)
    (tacticCode : String) (mode : String := "insert") : String := Id.run do
  let lines := (leanSource.splitOn "\n").toArray
  if lines.isEmpty then return tacticCode
  let idx := min targetLine (lines.size - 1)
  let endIdx := max idx (min endLine (lines.size - 1))
  let curLine := lines[idx]!
  let ind := leadingIndent curLine
  let trimmed := stripLineComment curLine
  let bulletIndent :=
    if trimmed.startsWith "·" || trimmed.startsWith "." || trimmed.startsWith "|" then ind ++ "  "
    else if ind.isEmpty then "  "
    else ind
  let indentWith (firstPrefix : String) (contIndent : String) : Array String :=
    let rawLines := (tacticCode.splitOn "\n").toArray
    if firstPrefix.endsWith "=> " && rawLines.size > 1 then
      let header := firstPrefix.trimAsciiEnd.toString
      let body := rawLines.map fun l =>
        if l.trimAscii.toString.isEmpty then "" else contIndent ++ l
      #[header] ++ body
    else
      rawLines.mapIdx fun i l =>
        if l.trimAscii.toString.isEmpty then ""
        else if i == 0 then firstPrefix ++ l
        else contIndent ++ l
  let before := lines.extract 0 idx
  let after := lines.extract (endIdx + 1) lines.size
  if mode == "delete" then
    return "\n".intercalate (before ++ after).toList
  else if mode == "replace" then
    let replacement :=
      if trimmed.startsWith "·" then indentWith (ind ++ "· ") (ind ++ "  ")
      else if trimmed.startsWith "." then indentWith (ind ++ ". ") (ind ++ "  ")
      else if trimmed.startsWith "|" then
        match trimmed.splitOn "=>" with
        | lhs :: _ => indentWith (ind ++ lhs.trimAsciiEnd.toString ++ " => ") (ind ++ "  ")
        | [] => indentWith bulletIndent bulletIndent
      else indentWith bulletIndent bulletIndent
    return "\n".intercalate (before ++ replacement ++ after).toList
  else
    match detectSorryLine curLine with
    | some (some bPrefix, bodyInd) =>
      let replacement := indentWith bPrefix bodyInd
      return "\n".intercalate (before ++ replacement ++ after).toList
    | some (none, bodyInd) =>
      let replacement := indentWith bodyInd bodyInd
      return "\n".intercalate (before ++ replacement ++ after).toList
    | none =>
      let inserted := indentWith bulletIndent bulletIndent
      let upto := lines.extract 0 (idx + 1)
      let rest := lines.extract (idx + 1) lines.size
      return "\n".intercalate (upto ++ inserted ++ rest).toList

end Distill.Bidirectional

