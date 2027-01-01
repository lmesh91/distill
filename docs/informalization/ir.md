# How a proof is represented

The informalizer turns a proof into English in stages, and each stage has its own representation:

- An **`ExtractedDecl`** holds what Lean did: the steps that were run, the goals before and after each, and the proof terms.
- A **`PlannedStep`** holds what a step means: "introduce x", "derive this from that". One Lean tactic can become several, or the other way around.
- An **`InteractiveDecl`** holds the result: the wording in both languages with everything the editor needs. This is what is sent to the browser.

They are rebuilt from scratch every time Lean checks the document, and never stored. The document's source text is the only thing that is saved.

For this document, I will use this proof as an example:

```lean
theorem intersection_subset {α : Type}
    (A B C : α → Prop)
    (hAB : ∀ x, A x → B x) :
    ∀ x, (A x ∧ C x) → (B x ∧ C x) := by
  intro x hx
  have hBx : B x := hAB x hx.1
  exact ⟨hBx, hx.2⟩
```

It proves that for any sets $A,B,C$, if $A \subseteq B$, then $A \cap C \subseteq B \cap C$. Note that in this proof, sets are represented by functions that map every element of a type to a proposition whose truth value determines whether the element is in the set. For instance $A=\{x \in \mathbb{N} \mid x>5 \}$ could be represented in Lean as
`def A (x : Nat) : Prop := x > 5`.

## Background - How Tactics Work

Before explaining the representations, it is important to understand the basics of how mathematical proofs work inside of Lean.

Everything inside of Lean has a type, including propositions. We can prove a proposition by constructing an object whose type is the statement we want to prove. For example, within the example proof, `hAB x hx.1` is a term of type `B x` (aka $x \in B$), and `⟨hBx, hx.2⟩` is a term of type `B x ∧ C x` (aka $x \in B \text{ and } x \in C$).

However, for more complicated proofs, a term may end up becoming very long and difficult to understand. Therefore, proofs in Lean can be created using _tactics_, which are commands that tell the program how to construct a proof term and are designed to add a layer of abstraction which makes proofs easier to write. At each stage of a proof, there is a list of _goals_ that we need to prove in order to complete the proof. These goals are _holes_ in the proof term, which are the remaining things that need to be proved in order to fully create the term. Tactics are designed to fill in these holes with a term that may contain new holes, which create new goals. Our example proof starts with a single goal:

```
α : Type
A B C : α → Prop
hAB : ∀ (x : α), A x → B x
⊢ ∀ (x : α), A x ∧ C x → B x ∧ C x
```

The term next to the `⊢` is the _target_: we want to prove that $A\cap C\subseteq B\cap C$. The other terms are the _hypotheses_: that $\alpha$ is a type, $A,B,C$ are sets on that type, and $A\subseteq B$. Note that these are not all mathematical hypotheses; they also include objects such as the sets themselves and the type of their elements.

Let's look at the tactics used in our example:

- The `intro` tactic introduces new hypotheses based on the goal's type. In Lean, universal quantifiers and implications correspond to functions, so `intro x hx` creates a hypothesis `x` of type `α` and a hypothesis `hx` of `A x ∧ C x`. In an English proof, this would be analogous to saying something like "Let $x$ be an arbitrary element such that $x\in A\cap C$." After this tactic, `x` and `hx` were added as hypotheses, and the goal is now `B x ∧ C x`:

```
α : Type
A B C : α → Prop
hAB : ∀ (x : α), A x → B x
x : α
hx : A x ∧ C x
⊢ B x ∧ C x
```

- The `have` tactic constructs a proof term for a given type that is added as a hypothesis. In this example we create a hypothesis `hBx` of type `B x`, and prove it using `hAB x hx.1`. We use `hx.1` to get the first element of the conjunction `A x ∧ C x`, and apply `x` and this element to `hAB` to construct a term of type `B x`. In an English proof, this would be analogous to saying something like "Since $A\subseteq B$ and $x\in A$, we have that $x\in B$." After this tactic, `hBx` was added as a hypothesis:

```
α : Type
A B C : α → Prop
hAB : ∀ (x : α), A x → B x
x : α
hx : A x ∧ C x
hBx : B x
⊢ B x ∧ C x
```

- The `exact` tactic constructs a proof term for the goal itself. It uses the term `⟨hBx, hx.2⟩`, which uses `hBx` for the left side of the conjunction and the second element of `hx` for the right side of the conjunction. In an English proof, this would be analogous to saying something like "Since $x\in B$ and $x\in C$ (because $x\in A\cap C$), we have that $x\in B\cap C$ as desired. Thus $A\cap C\subseteq B\cap C$."

There are powerful tactics in Lean besides those used in this proof. For instance, some tactics can split a goal into multiple goals (such as `induction`), apply combinations of other tactics (such as `repeat`), or use an advanced algorithm to try constructing a proof term (such as `grind`).

## Extracted steps

Defined in `Distill/Informalize/Extract.lean`. These are the main fields:

```lean
structure ExtractedStep where
  rawSource : String
  span : RpcSpan
  sourceMode : StepSourceMode
  mctxBefore : MetavarContext
  mctxAfter : MetavarContext
  goalsBefore : List MVarId
  goalsAfter : List MVarId
  assignedExpr? : Option Expr
  usedConstants : Array Name
  hasSorry : Bool
  children : Array ExtractedStep
  recordedLeanTactics : Array String
```

An `MVarId` is an identifier Lean gives to holes, so it is what goals are called. A `MetavarContext` says what each goal is and what has been filled in for it.

`assignedExpr?` is the part of the proof term this step built. In our example:

| Step                           | Proof term                    |
| ------------------------------ | ----------------------------- |
| `intro x hx`                   | `fun x hx => ?g1`             |
| `have hBx : B x := hAB x hx.1` | `have hBx := hAB x hx.1; ?g2` |
| `exact ⟨hBx, hx.2⟩`            | `And.intro hBx hx.2`          |

where `?g1` and `?g2` are the goals left after the step.

`sourceMode` says whether the step was written in Lean or English. For an English step, `recordedLeanTactics` holds the Lean that does the same thing.

[extraction.md](extraction.md) explains how these are found.

## Planned steps

Defined in `Distill/Informalize/Plan.lean`. A `PlannedStep` has an `action` along with the extracted step it came from, its children, and any unproved facts it relies on. The action is usually a `Move`, which is defined in `Distill/Core/Moves.lean`. Some of the moves:

```lean
inductive Move (φ ρ : Type) where
  | introduce (items : Array (Intro φ))
  | claim (claims facts : Array φ) (reason : ρ) (manner : Manner) (closes : Bool)
  | reduce (goal : φ) (reason : ρ)
  | prove (goal : φ) (reason : ρ)
  …
```

`φ` is the type of formulas and `ρ` the type of reasons, because both directions use moves. The informalizer plans a `Move Formula Reason`, and an English sentence is read as a `Move Syntax SaidReason`.

A `Formula` is a Lean expression with what is in scope where it occurs. It is only printed when the step is put into words. A `Reason` has the theorems that a step uses, or else the definition that it unfolds.

For our example, the plan is to introduce `x` with `A x ∧ C x`, to claim `B x`, and to claim `B x ∧ C x`, which closes the goal. [pipeline.md](pipeline.md#plan) lists all the moves.

## The result

Defined in `Distill/Core/Document.lean`, which the English side uses too. An `InteractiveDecl` has the statement in both languages, a `VerificationSummary`, and the steps:

```lean
structure InteractiveStep where
  id : String
  anchorHash : String
  kind : StepKind
  text : RichText
  leanSpans : Array RpcSpan
  sourceMode : StepSourceMode
  origin : StepOrigin
  englishSource? : Option String
  leanSource? : Option String
  children : Array InteractiveStep
  admitted : Bool
  verifiedGivenAdmitted : Array Nat
```

- `text` is a `RichText`: a list of plain text, formulas, Lean code, and _atoms_. An atom is a piece of text with the explanation shown when hovering over it.
- `id` is the step's place in the proof, such as `step:my_theorem:2.0`. It stays the same when Lean checks the proof again, unlike an `MVarId`.
- `origin` is `authored` for a step someone wrote and `generated` for a detail that was filled in.
- `admitted` marks a step without a proof, and `verifiedGivenAdmitted` lists the unproved steps that this one relies on.

`Distill.inspect` returns a `DocumentInspection` with every declaration of the file, along with highlighting, formulas and notation. `src/lib/lean/client.ts` has the matching TypeScript types.
