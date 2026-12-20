import Lean

/-!
# Distill Core Document Model

Single source of truth for Distill's bidirectional document representation shared between
`Distill.Informalize`, `Distill.English`, `Distill.Translate` (RPC), and the frontend.

All structures derive `ToJson` / `FromJson` with wire compatibility for the interactive RPC
protocol (`Distill.inspect`, `Distill.goalAt`, `Distill.resolveAtom`, `Distill.expandStep`,
and `Distill.convertStep`).
-/

namespace Distill.Core

open Lean

/-! ## Rich Text & Hoverable Semantic Atoms -/

inductive AtomKind where
  | definition
  | theorem
  | axiom
  | tactic
  | hypothesis
  | variable
  deriving Inhabited, Repr, BEq, DecidableEq

instance : ToJson AtomKind where
  toJson
    | .definition => "definition"
    | .theorem => "theorem"
    | .axiom => "axiom"
    | .tactic => "tactic"
    | .hypothesis => "hypothesis"
    | .variable => "variable"

instance : FromJson AtomKind where
  fromJson? j := do
    match ← j.getStr? with
    | "definition" => return .definition
    | "theorem" => return .theorem
    | "axiom" => return .axiom
    | "tactic" => return .tactic
    | "hypothesis" => return .hypothesis
    | "variable" => return .variable
    | other => throw s!"unknown AtomKind: {other}"

structure AtomInfo where
  kind : AtomKind
  title : String
  leanName? : Option String := none
  summary? : Option String := none
  leanSignature? : Option String := none
  module? : Option String := none
  sourceLine? : Option Nat := none
  doc? : Option String := none
  deriving Inhabited, Repr, BEq, FromJson, ToJson

inductive TextPart where
  | text (val : String)
  | math (val : String)
  | code (val : String)
  | atom (info : AtomInfo) (children : Array TextPart)
  deriving Inhabited, Repr

partial def textPartToJson : TextPart → Json
  | .text s => Json.mkObj [("kind", "text"), ("text", s)]
  | .math s => Json.mkObj [("kind", "math"), ("text", s)]
  | .code s => Json.mkObj [("kind", "code"), ("text", s)]
  | .atom info children =>
    Json.mkObj [
      ("kind", "atom"),
      ("atom", toJson info),
      ("children", Json.arr (children.map textPartToJson))
    ]

partial def textPartFromJson? (j : Json) : Except String TextPart := do
  let kind ← j.getObjValAs? String "kind"
  match kind with
  | "text" => return .text (← j.getObjValAs? String "text")
  | "math" => return .math (← j.getObjValAs? String "text")
  | "code" => return .code (← j.getObjValAs? String "text")
  | "atom" =>
    let info ← j.getObjValAs? AtomInfo "atom"
    let rawChildren ← j.getObjValAs? (Array Json) "children"
    let children ← rawChildren.mapM textPartFromJson?
    return .atom info children
  | other => throw s!"unknown TextPart kind: {other}"

instance : ToJson TextPart := ⟨textPartToJson⟩
instance : FromJson TextPart := ⟨textPartFromJson?⟩

abbrev RichText := Array TextPart

namespace RichText

def plain (s : String) : RichText := #[.text s]
def math (s : String) : RichText := #[.math s]
def code (s : String) : RichText := #[.code s]
def atom (info : AtomInfo) (children : RichText) : RichText := #[.atom info children]

/-- Flatten `RichText` to plain text / markup for logging, testing, and hashing. -/
partial def toPlainString (rt : RichText) : String :=
  String.join (rt.toList.map partToStr)
where
  partToStr : TextPart → String
    | .text s => s
    | .math s => s!"${s}$"
    | .code s => s!"`{s}`"
    | .atom _ children => String.join (children.toList.map partToStr)

end RichText

/-! ## Source Spans, Provenance & Structural Identities -/

/-- 0-based line/character range for RPC wire serialization. -/
structure RpcSpan where
  startLine : Nat
  startChar : Nat
  endLine : Nat
  endChar : Nat
  deriving Inhabited, Repr, BEq, DecidableEq, FromJson, ToJson

/-- Which language authored a given proof step. -/
inductive StepSourceMode where
  | lean
  | english
  | mixed
  deriving Inhabited, Repr, BEq, DecidableEq

instance : ToJson StepSourceMode where
  toJson
    | .lean => "lean"
    | .english => "english"
    | .mixed => "mixed"

instance : FromJson StepSourceMode where
  fromJson? j := do
    match ← j.getStr? with
    | "lean" => return .lean
    | "english" => return .english
    | "mixed" => return .mixed
    | other => throw s!"unknown StepSourceMode: {other}"

/-! ## Verification Summary -/

inductive VerificationStatus where
  | verified
  | partial_
  | unverified
  | error
  deriving Inhabited, Repr, BEq, DecidableEq

instance : ToJson VerificationStatus where
  toJson
    | .verified => "verified"
    | .partial_ => "partial"
    | .unverified => "unverified"
    | .error => "error"

instance : FromJson VerificationStatus where
  fromJson? j := do
    match ← j.getStr? with
    | "verified" => return .verified
    | "partial" => return .partial_
    | "unverified" => return .unverified
    | "error" => return .error
    | other => throw s!"unknown VerificationStatus: {other}"

/-- Only the three standard Lean kernel axioms are permitted for full verification. -/
def isAllowedAxiom (n : Name) : Bool :=
  n == ``propext || n == ``Classical.choice || n == ``Quot.sound

structure VerificationSummary where
  status : VerificationStatus
  statementVerified : Bool
  proofVerified : Bool
  hasSorry : Bool
  hasGaps : Bool
  hasDisallowedAxiom : Bool := false
  disallowedAxioms : Array String := #[]
  skippedPasses : Array String := #[]
  deriving Inhabited, Repr, BEq, FromJson, ToJson

def VerificationSummary.fromCheck
    (stmtOk proofOk hasSorry hasGaps : Bool)
    (hasDisallowedAxiom : Bool := false)
    (disallowedAxioms : Array String := #[])
    (skippedPasses : Array String := #[]) : VerificationSummary :=
  let status :=
    if !stmtOk || !proofOk then .error
    else if hasDisallowedAxiom then .unverified
    else if hasSorry || hasGaps then .partial_
    else .verified
  { status, statementVerified := stmtOk,
    proofVerified := proofOk && !hasSorry && !hasGaps && !hasDisallowedAxiom,
    hasSorry, hasGaps, hasDisallowedAxiom, disallowedAxioms, skippedPasses }

/-! ## Structural Document IDs & Anchor Hashes (Condition 5) -/

/-- Build a canonical structural document ID from declaration name and path indices. -/
def makeDocumentId (declName : String) (path : List Nat) : String :=
  if path.isEmpty then s!"decl:{declName}"
  else
    let suffix := String.intercalate "." (path.map toString)
    s!"step:{declName}:{suffix}"

/-- Deterministic 64-bit FNV-1a-style anchor hash for step reconciliation across edits. -/
def computeAnchorHash (kind roleOrSource goalFingerprint : String) : String :=
  let payload := s!"{kind}|{roleOrSource.trimAscii.toString}|{goalFingerprint.trimAscii.toString}"
  let h : UInt64 := payload.foldl (init := 14695981039346656037) fun acc c =>
    (acc ^^^ c.toNat.toUInt64) * 1099511628211
  s!"a{h.toNat}"

/-! ## Proof Context & Interactive Document Tree -/

structure HypContext where
  name : String
  leanType : String
  english : RichText
  isProp : Bool
  value? : Option String := none
  deriving Inhabited, Repr, FromJson, ToJson

structure EnglishContextItem where
  id : String
  text : RichText
  isProp : Bool
  leanNames : Array String
  deriving Inhabited, Repr, FromJson, ToJson

structure GoalContext where
  tag : String
  hypotheses : Array HypContext
  englishItems : Array EnglishContextItem
  targetLean : String
  targetEnglish : RichText
  englishSummary : RichText
  deriving Inhabited, Repr, FromJson, ToJson

/-- Expandable implicit detail recorded inside Lean's `InfoTree` via `CustomInfo`
whenever Distill automation performs an implicit step (unfolding a definition,
introducing an implicit binder, applying extensionality, or closing via Lean tactics). -/
structure ImplicitDetail where
  kind : String
  summary : String
  leanTactic : String
  depth : Nat := 0
  deriving Inhabited, Repr, BEq, TypeName, FromJson, ToJson

/-- Lean tactic syntax actually executed during elaboration of an English proof step,
stored in Lean's `InfoTree` via `CustomInfo` so the Lean view is built by recording
rather than post-hoc candidate search. -/
structure RecordedLeanTactic where
  tactics : Array String
  deriving Inhabited, Repr, BEq, TypeName, FromJson, ToJson

/-- Registered notation and LaTeX rendering rule attached to a Lean declaration. -/
structure NotationEntry where
  declName : String
  symbol : String
  latex : String
  fixity : String := "infix"
  precedence : Nat := 65
  headConst? : Option String := none
  isTemplate : Bool := false
  deriving Inhabited, Repr, BEq, FromJson, ToJson

structure AdmittedDependency where
  stepIndices : Array Nat
  deriving Inhabited, Repr, BEq, TypeName, FromJson, ToJson

structure CitationWarning where
  deriving Inhabited, Repr, BEq, TypeName

structure DistillDeclMeta where
  declName : Name
  headerOrigin : StepSourceMode
  headerSpan : RpcSpan
  bodySpan? : Option RpcSpan := none
  role? : Option String := none
  leanText? : Option String := none
  deriving Inhabited, Repr, BEq, TypeName, FromJson, ToJson

structure InteractiveStep where
  id : String
  anchorHash : String := ""
  kind : String
  text : RichText
  leanSpans : Array RpcSpan
  originRelation : String := "1:1"
  nodeIds : Array Nat := #[]
  nestingDepth : Nat := 0
  tactic? : Option String := none
  sourceMode : StepSourceMode := .lean
  origin : String := "authored"
  englishSource? : Option String := none
  leanSource? : Option String := none
  children : Array InteractiveStep := #[]
  hasExpansion : Bool := false
  implicitDetails : Array ImplicitDetail := #[]
  admitted : Bool := false
  verifiedGivenAdmitted : Array Nat := #[]
  deriving Inhabited, Repr, FromJson, ToJson

structure InteractiveDecl where
  id : String
  declName : String
  title? : Option String := none
  role : String
  span : RpcSpan
  headerSpan? : Option RpcSpan := none
  bodySpan? : Option RpcSpan := none
  headerOrigin : StepSourceMode := .lean
  isTermProof : Bool := false
  statement? : Option RichText := none
  englishHeader? : Option String := none
  leanHeader? : Option String := none
  verification : VerificationSummary
  steps : Array InteractiveStep
  attachedNotations : Array NotationEntry := #[]
  deriving Inhabited, Repr, FromJson, ToJson

structure LineTranslation where
  line : Nat
  english : RichText
  deriving Inhabited, Repr, FromJson, ToJson

structure SemanticToken where
  line : Nat
  startChar : Nat
  length : Nat
  tokenType : String
  leanName? : Option String := none
  deriving Inhabited, Repr, BEq, FromJson, ToJson

structure MathSpan where
  startLine : Nat
  startCol : Nat
  endLine : Nat
  endCol : Nat
  raw : String
  latex : String
  deriving Inhabited, Repr, BEq, FromJson, ToJson

structure DocumentInspection where
  schemaVersion : Nat := 2
  declarations : Array InteractiveDecl
  semanticTokens : Array SemanticToken
  lines : Array LineTranslation
  notations : Array NotationEntry := #[]
  mathSpans : Array MathSpan := #[]
  deriving Inhabited, Repr, FromJson, ToJson

end Distill.Core
