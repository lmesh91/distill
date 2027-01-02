import Lean
import Distill.Core.Faithful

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

/-- Semantic category of a hoverable atom in rendered English proof text. -/
inductive AtomKind where
  | definition
  | theorem
  | axiom
  | tactic
  | hypothesis
  | variable
  deriving Inhabited, Repr, BEq, Hashable, DecidableEq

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

/-- Hover-popup metadata attached to a semantic atom (definition, theorem, variable, etc.). -/
structure AtomInfo where
  kind : AtomKind
  title : String
  leanName? : Option String := none
  summary? : Option String := none
  leanSignature? : Option String := none
  module? : Option String := none
  sourceLine? : Option Nat := none
  doc? : Option String := none
  deriving Inhabited, Repr, BEq, Hashable, FromJson, ToJson

/-- Structured rich-text segment: plain prose, inline math, inline Lean code, or a hoverable
semantic atom wrapping child segments. -/
inductive TextPart where
  | text (val : String)
  /-- A formula as Lean writes it, and how it is typeset. -/
  | math (val : String) (latex : Option String := none)
  | code (val : String)
  | atom (info : AtomInfo) (children : Array TextPart)
  deriving Inhabited, Repr

/-- Serialize a `TextPart` recursively to the RPC JSON wire format. -/
partial def textPartToJson : TextPart → Json
  | .text s => Json.mkObj [("kind", "text"), ("text", s)]
  | .math s latex? => Json.mkObj <| [("kind", Json.str "math"), ("text", Json.str s)] ++
    (latex?.map fun l => ("latex", Json.str l)).toList
  | .code s => Json.mkObj [("kind", "code"), ("text", s)]
  | .atom info children =>
    Json.mkObj [
      ("kind", "atom"),
      ("atom", toJson info),
      ("children", Json.arr (children.map textPartToJson))
    ]

/-- Deserialize a `TextPart` recursively from the RPC JSON wire format. -/
partial def textPartFromJson? (j : Json) : Except String TextPart := do
  let kind ← j.getObjValAs? String "kind"
  match kind with
  | "text" => return .text (← j.getObjValAs? String "text")
  | "math" => return .math (← j.getObjValAs? String "text") (j.getObjValAs? String "latex").toOption
  | "code" => return .code (← j.getObjValAs? String "text")
  | "atom" =>
    let info ← j.getObjValAs? AtomInfo "atom"
    let rawChildren ← j.getObjValAs? (Array Json) "children"
    let children ← rawChildren.mapM textPartFromJson?
    return .atom info children
  | other => throw s!"unknown TextPart kind: {other}"

instance : ToJson TextPart := ⟨textPartToJson⟩
instance : FromJson TextPart := ⟨textPartFromJson?⟩

/-- Sequence of `TextPart` segments forming a rendered sentence, statement, or goal summary. -/
abbrev RichText := Array TextPart

/-- The characters of `part`, without saying which of them are mathematics. -/
partial def TextPart.plain : TextPart → String
  | .text s | .math s .. | .code s => s
  | .atom _ children => String.join (children.toList.map TextPart.plain)

/-- Change the words, and leave formulas, code and hovers as they are. -/
def RichText.mapWords {m : Type → Type} [Monad m] (text : Array TextPart)
    (f : String → m (Array TextPart)) : m (Array TextPart) :=
  text.foldlM (init := #[]) fun out part => return out ++ (← match part with
    | .text s => f s
    | part => pure #[part])

/-! ## Source Spans, Provenance & Structural Identities -/

/-- Where `p` is for an editor: the line counts from 1, and the column is in UTF-16 units, as JavaScript and the
language server protocol count. `FileMap.toPosition` counts characters, so it is one short after each `𝒜`. Everything
that leaves Lean has columns from here. -/
def editorPosition (fm : Lean.FileMap) (p : String.Pos.Raw) : Lean.Position :=
  let p := fm.utf8PosToLspPos p
  { line := p.line + 1, column := p.character }

/-- 0-based line/character range for RPC wire serialization. -/
structure RpcSpan where
  startLine : Nat
  startChar : Nat
  endLine : Nat
  endChar : Nat
  deriving Inhabited, Repr, BEq, DecidableEq, FromJson, ToJson

/-- Convert a `Syntax` node's canonical byte range into a 0-based `RpcSpan`. -/
def syntaxRpcSpan? (fm : Lean.FileMap) (stx : Lean.Syntax) : Option RpcSpan := do
  let s ← stx.getPos? (canonicalOnly := true)
  let e ← stx.getTailPos? (canonicalOnly := true)
  let sp := editorPosition fm s
  let ep := editorPosition fm e
  return {
    startLine := sp.line - 1
    startChar := sp.column
    endLine := ep.line - 1
    endChar := ep.column
  }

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

/-- Soundness status of a declaration, formally governed by `Distill.Core.Invariants`. -/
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

/-- Full verification audit summary for one declaration. -/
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

/-- Construct a `VerificationSummary` from check outcomes. Kernel-checked theorems in
`Distill.Core.Invariants` guarantee that `sorry`, open gaps, or disallowed axioms can never
produce `.verified`. -/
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

/-- Something in a document that Lean was asked to accept, and that does not count as checked. -/
structure Unchecked where
  /-- "theorem missing", or "an example" -/
  what : String
  /-- The 0-based line of the command that it is in. -/
  line : Nat
  status : VerificationStatus
  reason : String
  deriving Inhabited, Repr, BEq, FromJson, ToJson

/-- What a document asks Lean to accept, whether or not Distill shows it. It is counted from what Lean added to
the environment and from the bodies of examples, and never from what is displayed. See
`Distill.Translation.Accounting`. -/
structure Accounting where
  /-- Everything that the document claims or defines was looked for. -/
  isComplete : Bool := false
  /-- How much there is. -/
  obligations : Nat := 0
  unchecked : Array Unchecked := #[]
  /-- Everything was found, and all of it is checked. -/
  isVerified : Bool := false
  deriving Inhabited, Repr, BEq, FromJson, ToJson

/-- The only way that an account is made. Without all obligations, nothing is verified. -/
def Accounting.of (isComplete : Bool) (obligations : Nat) (unchecked : Array Unchecked) : Accounting :=
  { isComplete, obligations, unchecked, isVerified := isComplete && obligations > 0 && unchecked.isEmpty }

/-! ## Structural Document IDs & Anchor Hashes -/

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

/-- One local variable or hypothesis in a Lean goal state, with both Lean and English views. -/
structure HypContext where
  name : String
  leanType : String
  english : RichText
  isProp : Bool
  value? : Option String := none
  deriving Inhabited, Repr, FromJson, ToJson

/-- Grouped English presentation of one or more local variables/hypotheses in a goal context. -/
structure EnglishContextItem where
  id : String
  text : RichText
  isProp : Bool
  leanNames : Array String
  /-- Later facts say it, too, so a list in English alone can leave it out: see `superseded`. -/
  isSuperseded : Bool := false
  deriving Inhabited, Repr, FromJson, ToJson

/-- Rendered Lean and English proof state for a single tactic goal (`MVarId`). -/
structure GoalContext where
  tag : String
  hypotheses : Array HypContext
  englishItems : Array EnglishContextItem
  targetLean : String
  targetEnglish : RichText
  englishSummary : RichText
  deriving Inhabited, Repr, FromJson, ToJson

/-- Where a tactic of an indented English section goes in its Lean block. -/
inductive TacticPlace where
  /-- Before the block. -/
  | above
  /-- In the block, before the steps of the section. -/
  | first
  /-- In the block, after them. -/
  | last
  /-- After the block. -/
  | below
  deriving Inhabited, Repr, BEq, FromJson, ToJson

/-- Lean tactic syntax actually executed during elaboration of an English proof step,
stored in Lean's `InfoTree` via `CustomInfo` so the Lean view is built by recording
rather than post-hoc candidate search. -/
structure RecordedLeanTactic where
  tactics : Array String
  place : TacticPlace := .first
  deriving Inhabited, Repr, BEq, TypeName, FromJson, ToJson

/-- Structural Lean wrapper recorded on an indented English section (`We show that P.`)
so `Extract` can assemble the parent's Lean block from its children's per-step recorded
tactics without diverting child recording into a mutable buffer. -/
inductive RecordedSectionWrapper where
  | cdot
  | haveDecl (hypName : String) (propStr : String)
  | custom (kind : Name) (args : Array String := #[])
  deriving Inhabited, Repr, BEq, TypeName

/-- Formatter for a custom `RecordedSectionWrapper.custom kind args`, given `args` and the
assembled child+own Lean tactic lines. -/
abbrev SectionExtractFn := Array String → List String → Array String

unsafe def mkDistillSectionExtractAttr : IO (KeyedDeclsAttribute SectionExtractFn) :=
  KeyedDeclsAttribute.init {
    builtinName := .anonymous
    name := `distill_section_extract
    descr := "Distill custom section wrapper Lean tactic formatter"
    valueTypeName := ``Distill.Core.SectionExtractFn
    evalKey := fun _ stx => return (← Attribute.Builtin.getIdent stx).getId
  }

@[implemented_by mkDistillSectionExtractAttr]
opaque mkDistillSectionExtractAttrSafe : IO (KeyedDeclsAttribute SectionExtractFn)

initialize distillSectionExtractAttr : KeyedDeclsAttribute SectionExtractFn ←
  mkDistillSectionExtractAttrSafe

/-- The Lean around the steps of an indented English section, line by line. Code view shows it with
the steps in between, so each step can be edited on its own. -/
structure SectionFrame where
  /-- The lines above the first step (`have h : P := by`). -/
  opener : Array String
  /-- The first step is on the line of a `·`. -/
  bullet : Bool
  /-- The lines below the last step: a `sorry` for each goal that is still open. -/
  closer : Array String
  deriving Inhabited, Repr, BEq, FromJson, ToJson

/-- The Lean block of a section around the Lean tactics in it. -/
def RecordedSectionWrapper.wrap (env : Environment) (wrapper : RecordedSectionWrapper)
    (tactics : List String) : Array String :=
  match wrapper with
  | .cdot =>
    match tactics.map (·.replace "\n" "\n  ") with
    | [] => #["· skip"]
    | first :: more => #[String.intercalate "\n" (("· " ++ first) :: more.map ("  " ++ ·))]
  | .haveDecl hypName pStr =>
    let indented := tactics.map fun l => "  " ++ l.replace "\n" "\n  "
    #[s!"have {hypName} : {pStr} := by\n" ++ String.intercalate "\n" indented]
  | .custom kind args =>
    match (distillSectionExtractAttr.getValues env kind).head? with
    | some fn => fn args tactics
    | none => tactics.toArray

/-- What `wrap` puts around the steps, found by wrapping a mark in their place. There is none when
the wrapper does more with a step than indent it. -/
def RecordedSectionWrapper.frame? (env : Environment) (wrapper : RecordedSectionWrapper)
    (before after : Array String) : Option SectionFrame := do
  let mark := "⟨the steps⟩"
  let block := wrapper.wrap env (before.toList ++ mark :: after.toList)
  let lines := (String.intercalate "\n" block.toList).splitOn "\n" |>.toArray
  let at_ ← lines.findIdx? fun line => (line.splitOn mark).length > 1
  let line := lines[at_]!.trimAscii.toString
  guard (line == mark || line == "· " ++ mark)
  return { opener := lines.take at_, bullet := line != mark, closer := lines.drop (at_ + 1) }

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

/-- `CustomInfo` marker recording 1-based step indices of admitted (`sorry`/gap) hypotheses
that a downstream step's proof term depends on. -/
structure AdmittedDependency where
  stepIndices : Array Nat
  deriving Inhabited, Repr, BEq, TypeName, FromJson, ToJson

/-- `CustomInfo` marker of a sentence that says which case comes next, such as "Case 1: n = 2." -/
structure CaseHeading where
  deriving Inhabited, Repr, BEq, TypeName

/-- `CustomInfo` marker of a case that its author supposes in other words than the split has left: "n = 2", where `n` is at least 2 and not at least 3. -/
structure CaseInOtherWords where
  said : Expr
  deriving Inhabited, TypeName

/-- `CustomInfo` marker of a sentence that explains another one: the proof that Lean found when it read `sentence`. That can be put into words as well. -/
structure DetailProof where
  sentence : String
  lctx : LocalContext
  found : Expr
  /-- What it claims -/
  claims : Array Expr := #[]
  /-- It is a sentence of a passage, which can take the place of the author's own. -/
  isOfPassage := true
  deriving Inhabited, TypeName

/-- `CustomInfo` marker of a detail that Distill writes itself and that nobody has read as a sentence, such as "This says that P." These are its claims. -/
structure SaidClaims where
  claims : Array Expr
  deriving Inhabited, TypeName

/-- `CustomInfo` marker of a sentence of the author that claims something and does nothing else: it gives no reason, and names nothing. These are its claims. -/
structure OnlyClaims where
  claims : Array Expr
  deriving Inhabited, TypeName

/-- `CustomInfo` marker recording an unused-citation warning inside an English proof step. -/
structure CitationWarning where
  deriving Inhabited, Repr, BEq, TypeName

/-- `CustomInfo` metadata emitted by `distill theorem`/`lemma`/`example`/`def`/`structure`/`inductive`
elaborators so `Extract.lean` recovers exact header/body spans and origin without re-parsing. -/
structure DistillDeclMeta where
  declName : Name
  headerOrigin : StepSourceMode
  headerSpan : RpcSpan
  bodySpan? : Option RpcSpan := none
  role? : Option String := none
  leanText : Later (Option Faithful) := ⟨.pure none⟩
  /-- Its documentation, attributes and modifiers, as they are written. -/
  modifiers? : Option WrittenModifiers := none
  deriving Inhabited, Repr, BEq, TypeName, FromJson, ToJson

/-- Structural or derivation classification of an `InteractiveStep`. -/
inductive StepKind where
  | intro
  | «have»
  | goal
  | split
  | branch
  | unfold
  | close
  | gap
  | opaque
  | remark
  | step
  | apply
  | justification
  | projection
  | inferredFact
  | unpack
  | lemma
  | substep
  | explanationUnavailable
  | detail
  /-- "Either n = 2 or n ≥ 3": what the cases rest on. It is about all of them. -/
  | cases
  deriving Repr, BEq

instance : Inhabited StepKind := ⟨.step⟩

/-- Canonical JSON wire string for a `StepKind`. -/
def StepKind.toWire : StepKind → String
  | .intro => "intro"
  | .«have» => "have"
  | .goal => "goal"
  | .split => "split"
  | .branch => "branch"
  | .unfold => "unfold"
  | .close => "close"
  | .gap => "gap"
  | .opaque => "opaque"
  | .remark => "remark"
  | .step => "step"
  | .apply => "apply"
  | .justification => "justification"
  | .projection => "projection"
  | .inferredFact => "inferred_fact"
  | .unpack => "unpack"
  | .lemma => "lemma"
  | .substep => "substep"
  | .explanationUnavailable => "explanation_unavailable"
  | .detail => "detail"
  | .cases => "cases"

/-- Parse a `StepKind` from its JSON wire string. -/
def StepKind.fromWire? : String → Option StepKind
  | "intro" => some .intro
  | "have" => some .«have»
  | "goal" => some .goal
  | "split" => some .split
  | "branch" => some .branch
  | "unfold" => some .unfold
  | "close" => some .close
  | "gap" => some .gap
  | "opaque" => some .opaque
  | "remark" => some .remark
  | "step" => some .step
  | "apply" => some .apply
  | "justification" => some .justification
  | "projection" => some .projection
  | "inferred_fact" => some .inferredFact
  | "unpack" => some .unpack
  | "lemma" => some .lemma
  | "substep" => some .substep
  | "explanation_unavailable" => some .explanationUnavailable
  | "detail" => some .detail
  | "cases" => some .cases
  | _ => none

/-- True when a child step kind is concrete enough to inline under a parent `have` summary. -/
def StepKind.isInlinableChild : StepKind → Bool
  | .opaque | .gap | .step => false
  | .intro | .«have» | .goal | .split | .branch | .unfold | .close | .remark
  | .apply | .justification | .projection | .inferredFact | .unpack | .lemma
  | .substep | .explanationUnavailable | .detail | .cases => true

instance : ToString StepKind := ⟨StepKind.toWire⟩
instance : ToJson StepKind := ⟨fun k => toJson k.toWire⟩
instance : FromJson StepKind where
  fromJson? j := do
    let s ← fromJson? (α := String) j
    match StepKind.fromWire? s with
    | some k => return k
    | none => throw s!"unknown StepKind: {s}"

/-- Whether a step was directly authored in source or generated as a folded derivation detail. -/
inductive StepOrigin where
  | authored
  | generated
  deriving Repr, BEq, Inhabited

/-- Canonical JSON wire string for a `StepOrigin`. -/
def StepOrigin.toWire : StepOrigin → String
  | .authored => "authored"
  | .generated => "generated"

/-- Parse a `StepOrigin` from its JSON wire string. -/
def StepOrigin.fromWire? : String → Option StepOrigin
  | "authored" => some .authored
  | "generated" => some .generated
  | _ => none

instance : ToString StepOrigin := ⟨StepOrigin.toWire⟩
instance : ToJson StepOrigin := ⟨fun o => toJson o.toWire⟩
instance : FromJson StepOrigin where
  fromJson? j := do
    let s ← fromJson? (α := String) j
    match StepOrigin.fromWire? s with
    | some o => return o
    | none => throw s!"unknown StepOrigin: {s}"

/-- Recursive interactive proof step node shared by both authored sub-proofs and folded
generated derivation details. -/
structure InteractiveStep where
  id : String
  anchorHash : String := ""
  kind : StepKind
  text : RichText
  /-- For a detail: the sentence that it is about. That is not always the one where Lean has found it: what ends a case is found when the next one begins. -/
  leanSpans : Array RpcSpan
  originRelation : String := "1:1"
  nodeIds : Array Nat := #[]
  nestingDepth : Nat := 0
  tactic? : Option String := none
  sourceMode : StepSourceMode := .lean
  origin : StepOrigin := .authored
  folded : Bool := false
  /-- For a detail: Lean has read `englishSource?` in the place of the sentence, so the author could write it there. -/
  isRead : Bool := false
  /-- For a detail: the explanation that it belongs to claims everything that the sentence of the author does, and names everything that it names. So it can take its place. -/
  isCovering : Bool := false
  englishSource? : Option String := none
  /-- The words of `englishSource?`, if `text` says it in another way. -/
  sourceText? : Option RichText := none
  leanSource? : Option String := none
  leanFrame? : Option SectionFrame := none
  children : Array InteractiveStep := #[]
  hasExpansion : Bool := false
  admitted : Bool := false
  verifiedGivenAdmitted : Array Nat := #[]
  deriving Inhabited, Repr, TypeName, FromJson, ToJson

/-- The steps, with those inside them. -/
partial def allSteps (steps : Array InteractiveStep) : Array InteractiveStep :=
  steps.flatMap fun s => #[s] ++ allSteps s.children

/-- Steps next to each other that show one of several goals, such as a direction or a case. The author has written them below each other, and what they
have in common is only in the goals of Lean. See `Distill.Informalize.Parts`. -/
structure ProofPart where
  /-- The ids of its steps, in order, with those of `children`. -/
  steps : Array String
  /-- The first step says what the part is about, as "Case 1: n = 2." does. Then `shown` and `announced` say only what follows. -/
  hasHeading : Bool := false
  /-- What the step says that has made the parts, if its author has not: "We show both directions." It is in the first part. -/
  lead : RichText := #[]
  /-- What the part has shown. Only a part without anything open can say this. -/
  shown : RichText
  /-- What the part is there to show, which is true in any case. -/
  announced : RichText
  /-- Its last step leaves nothing to show. -/
  isFinished : Bool
  children : Array ProofPart := #[]
  deriving Inhabited, Repr, FromJson, ToJson

/-- The step is shown as Lean, because Distill cannot explain it. -/
def InteractiveStep.isUnexplained (s : InteractiveStep) : Bool :=
  s.kind == .opaque || s.kind == .explanationUnavailable

/-- What the reader sees in place of a line of a structure or an inductive type, as in "a natural number
n," for `n : Nat`. The line is counted from the first line of the English header. -/
structure MemberLine where
  line : Nat
  text : RichText
  deriving Inhabited, Repr, FromJson, ToJson

/-- A place in the source, counted from 0. -/
structure SourcePlace where
  line : Nat
  character : Nat
  deriving Inhabited, BEq, Repr, FromJson, ToJson

/-- Structured representation of one top-level declaration (`theorem`, `lemma`, `example`, `def`,
`structure`, `inductive`, `axiom`, `opaque`) returned by `Distill.inspect`. -/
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
  /-- Where a step can be parted from what is before it on its line: that can end there, and the step can
  go on in a line of its own. -/
  stepStarts : Array SourcePlace := #[]
  /-- Comments that follow something on its line. -/
  comments : Array SourcePlace := #[]
  /-- What Lean takes the declaration to say, to compare it with that of another document: see `Core/Meaning.lean`.
  Nothing if that is not known. -/
  meaning? : Option String := none
  statement? : Option RichText := none
  /-- The words of `englishHeader?`, if `statement?` says it in another way. -/
  statementSource? : Option RichText := none
  /-- Nothing if its author wrote it in English, or if Distill has no English that says the same. Then what the author
  wrote is shown. -/
  englishHeader? : Option Sentences := none
  /-- Nothing if Distill has no Lean that says the same. Then what the author wrote is shown. -/
  leanHeader? : Option Faithful := none
  /-- What a declaration in Lean has that its English does not say: documentation, attributes, its name, which
  arguments are implicit and what the assumptions are called. These are the lines to put before the English, if that
  takes the place of the Lean. -/
  leanDetails? : Option String := none
  fullEnglish? : Option String := none
  verification : VerificationSummary
  steps : Array InteractiveStep
  /-- The directions and cases that `steps` go through, if the author has not indented them. -/
  parts : Array ProofPart := #[]
  members : Array MemberLine := #[]
  attachedNotations : Array NotationEntry := #[]
  /-- The English proof stops with goals still open, so its Lean rendering needs a final `sorry`. -/
  endsUnfinished : Bool := false
  deriving Inhabited, Repr, FromJson, ToJson

/-- The header in English, whichever language the author used. -/
def InteractiveDecl.englishText (d : InteractiveDecl) : String :=
  (d.englishHeader?.map (·.text)).getD (((d.fullEnglish?.getD "").splitOn "\nproof\n").headD "")

/-- Legacy line-indexed English translation entry returned by `Distill.translate`. -/
structure LineTranslation where
  line : Nat
  english : RichText
  deriving Inhabited, Repr, FromJson, ToJson

/-- 0-based single-line semantic highlight token derived from Lean's `InfoTree`. -/
structure SemanticToken where
  line : Nat
  startChar : Nat
  length : Nat
  tokenType : String
  leanName? : Option String := none
  deriving Inhabited, Repr, BEq, FromJson, ToJson

/-- A symbol or variable shown in a formula, with the index of its explanation in
`DocumentInspection.symbolAtoms`. -/
structure SymbolRef where
  symbol : String
  atom : Nat
  deriving Inhabited, Repr, BEq, FromJson, ToJson

/-- 0-based elaborated math expression span with its registry-rendered LaTeX string. -/
structure MathSpan where
  startLine : Nat
  startCol : Nat
  endLine : Nat
  endCol : Nat
  raw : String
  latex : String
  symbols : Array SymbolRef := #[]
  deriving Inhabited, Repr, BEq, FromJson, ToJson

/-- Words of an English sentence that name something, with the index of its explanation in
`DocumentInspection.symbolAtoms`. The line and the columns are 0-based. -/
structure WordSpan where
  line : Nat
  startCol : Nat
  endCol : Nat
  raw : String
  atom : Nat
  deriving Inhabited, Repr, BEq, FromJson, ToJson

/-- Its Lean, up to the proof, or nothing. -/
def InteractiveDecl.leanText (d : InteractiveDecl) : String := (d.leanHeader?.map (·.source)).getD ""

/-- English for a declaration's statement and each of its steps, by line. -/
def InteractiveDecl.lines (d : InteractiveDecl) : Array LineTranslation :=
  #[{ line := d.span.startLine, english := d.statement?.getD #[] }] ++
    d.steps.filterMap fun s =>
      s.leanSpans[0]?.map fun span => { line := span.startLine, english := s.text }

/-! ## One command at a time

A document is translated command by command. The lines in a `CommandTranslation` count from the first
line of the command, so that it stays the same when the text above the command changes. -/

/-- The definition of a command together with the commands above it, which are no definitions of their own for a reader. -/
structure GroupTranslation where
  /-- How many commands above it belong to it. -/
  above : Nat
  whole : InteractiveDecl
  /-- The class of operations that nothing in the text mentions. If something below it does, a reader has to see it. -/
  hidden : Name
  deriving Inhabited, Repr, FromJson, ToJson

/-- Everything that the editor shows for one top-level command. -/
structure CommandTranslation where
  declarations : Array InteractiveDecl := #[]
  semanticTokens : Array SemanticToken := #[]
  mathSpans : Array MathSpan := #[]
  wordSpans : Array WordSpan := #[]
  /-- Hover explanations shared by this command's `wordSpans` and the `symbols` of its math spans. -/
  symbolAtoms : Array AtomInfo := #[]
  group? : Option GroupTranslation := none
  /-- The structures of the file that this command names. -/
  named : Array Name := #[]
  deriving Inhabited, Repr, FromJson, ToJson

/-- Move a line down by `by_`, or up if it is negative. -/
def shiftLine (by_ : Int) (line : Nat) : Nat := (line + by_).toNat

def RpcSpan.contains (outer inner : RpcSpan) : Bool :=
  let before (l c l' c' : Nat) := l < l' || (l == l' && c ≤ c')
  before outer.startLine outer.startChar inner.startLine inner.startChar &&
    before inner.endLine inner.endChar outer.endLine outer.endChar

def RpcSpan.shift (by_ : Int) (s : RpcSpan) : RpcSpan :=
  { s with startLine := shiftLine by_ s.startLine, endLine := shiftLine by_ s.endLine }

def SourcePlace.shift (by_ : Int) (p : SourcePlace) : SourcePlace := { p with line := shiftLine by_ p.line }

partial def InteractiveStep.shift (by_ : Int) (s : InteractiveStep) : InteractiveStep :=
  { s with leanSpans := s.leanSpans.map (·.shift by_), children := s.children.map (·.shift by_) }

def InteractiveDecl.shift (by_ : Int) (d : InteractiveDecl) : InteractiveDecl :=
  { d with
    span := d.span.shift by_
    headerSpan? := d.headerSpan?.map (·.shift by_)
    bodySpan? := d.bodySpan?.map (·.shift by_)
    stepStarts := d.stepStarts.map (·.shift by_)
    comments := d.comments.map (·.shift by_)
    steps := d.steps.map (·.shift by_) }

/-- Every `example` has the same name, and so do two theorems when Lean rejects the second. The editor keeps what
it knows of a declaration and of its steps by their ids, so in a document each needs its own. -/
partial def withOwnIds (ds : Array InteractiveDecl) : Array InteractiveDecl := Id.run do
  let mut seen : Std.HashMap String Nat := {}
  let mut out := #[]
  for d in ds do
    let n := seen.getD d.declName 0 + 1
    seen := seen.insert d.declName n
    out := out.push <| if n == 1 then d else
      let name := s!"{d.declName}#{n}"
      { d with
        id := makeDocumentId name [], steps := d.steps.map (renamed d.declName name)
        parts := d.parts.map (renamedPart d.declName name) }
  return out
where
  renamedId (old new id : String) : String :=
    let before := s!"step:{old}:"
    if id.startsWith before then s!"step:{new}:{id.drop before.length}" else id
  renamed (old new : String) (s : InteractiveStep) : InteractiveStep :=
    { s with id := renamedId old new s.id, children := s.children.map (renamed old new) }
  renamedPart (old new : String) (p : ProofPart) : ProofPart :=
    { p with steps := p.steps.map (renamedId old new), children := p.children.map (renamedPart old new) }

def CommandTranslation.shift (by_ : Int) (t : CommandTranslation) : CommandTranslation :=
  if by_ == 0 then t else { t with
    declarations := t.declarations.map (·.shift by_)
    semanticTokens := t.semanticTokens.map fun k => { k with line := shiftLine by_ k.line }
    mathSpans := t.mathSpans.map fun m =>
      { m with startLine := shiftLine by_ m.startLine, endLine := shiftLine by_ m.endLine }
    wordSpans := t.wordSpans.map fun w => { w with line := shiftLine by_ w.line }
    group? := t.group?.map fun g => { g with whole := g.whole.shift by_ } }

/-- Top-level RPC response payload returned by `Distill.inspect` (`schemaVersion := 2`). -/
structure DocumentInspection where
  schemaVersion : Nat := 2
  declarations : Array InteractiveDecl
  semanticTokens : Array SemanticToken
  lines : Array LineTranslation
  notations : Array NotationEntry := #[]
  mathSpans : Array MathSpan := #[]
  wordSpans : Array WordSpan := #[]
  /-- Hover explanations shared by `wordSpans` and the `symbols` of every math span. -/
  symbolAtoms : Array AtomInfo := #[]
  /-- What a command can start with at the end of this file, also the author's own ones. Other words between the declarations are no code. -/
  commandWords : Array String := #[]
  /-- Without it, nothing is known about what is not in `declarations`, so nothing is verified. -/
  accounting : Accounting := {}
  /-- Whether the document is done: the badge says "Verified" if so, and the survey counts it then. -/
  isVerified : Bool := false
  deriving Inhabited, Repr, FromJson, ToJson

/-- What keeps a document that Lean accepts from being verified. This is the only place that decides it: Lean has to
have checked everything, and every reason and every statement has to be what the author said. -/
def DocumentInspection.unfinished? (d : DocumentInspection) : Option String :=
  if !d.accounting.isVerified then
    some <| (d.accounting.unchecked[0]?.map fun u => s!"{u.what}: {u.reason}").getD "not everything was checked"
  else d.declarations.findSome? fun decl =>
    let v := decl.verification
    if v.status == .verified then none
    else if v.hasSorry then some s!"{decl.declName} depends on something that is not proved"
    else if v.hasGaps then some s!"{decl.declName} has a step or a statement that is not justified as it is written"
    else some s!"{decl.declName} is not verified"

def DocumentInspection.withVerdict (d : DocumentInspection) : DocumentInspection :=
  { d with isVerified := d.unfinished?.isNone }

end Distill.Core
