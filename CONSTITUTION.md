# Distill Constitution

## Mission

Distill exists to bridge informal and formal mathematics. It should enable mathematicians across all fields to write formalized mathematics in English without knowing Lean, and to understand existing Lean developments through faithful, interactive mathematical exposition.

English and Lean should be interchangeable authoring interfaces, allowing users to move freely between them throughout a mathematical development.

## Principles

### 1. Mathematical integrity

Mathematical correctness takes precedence over coverage, readability, performance, and convenience.

* Lean is the authority on formal correctness.
* Every verified assertion and justification must have appropriate formal evidence.
* Distill must never silently change mathematical meaning to facilitate translation or proof construction.
* Proofs with unresolved obligations or disallowed axioms, including transitive dependencies, must not be marked fully verified.
* Formal verification of an interpretation does not establish that it matches the author’s intent.

### 2. Bidirectionality

English and Lean must operate on shared mathematical semantics rather than independent translation systems.

* Users should be able to create, edit, and continue mathematical developments in either language.
* Supported canonical translations must preserve mathematical meaning under round trips.
* Translation must preserve authored English and Lean. Disagreements must be exposed rather than silently resolved.
* Changes should be localized, and verification results must remain consistent with the current mathematical context.

### 3. Honest partiality

Incomplete and unsupported mathematics are valid states.

* Preserve content that cannot be faithfully translated or understood.
* Explicitly represent ambiguity, missing information, unresolved obligations, and verification failures.
* Provide actionable guidance whenever possible.
* Never fabricate reasoning, conceal gaps, or confuse unsuccessful proof search with mathematical disproof.

### 4. Accessibility and interactivity

Distill should make formal mathematics accessible without requiring knowledge of formalization.

* English authoring should approach ordinary mathematical writing.
* Users should be able to inspect definitions, theorem applications, proof contexts, and supporting evidence.
* Proofs should support expandable levels of detail and takeover in either language.
* Interaction and exposition must preserve mathematical meaning.

### 5. Generality and extensibility

Distill must be designed for mathematics as a whole, not a particular curriculum, field, library, or proof style.

* Prefer general mathematical abstractions over specialized workarounds.
* New concepts should be supported through composable extensions rather than changes throughout the core.
* Share translation rules between directions wherever practical.
* Support user-defined mathematical concepts and notation.
* Preserve compatibility with ordinary Lean projects and independently checkable Lean exports.

### 6. Deterministic foundations

Core mathematical representation, canonical translation, verification, and editing must function without an LLM.

AI and other automated systems may propose interpretations, proofs, and transformations, but must satisfy the same correctness requirements as every other component. They must not bypass verification or silently modify authorial intent.

### 7. Formal assurance

Critical correctness properties should be formally verified in Lean where practical and proportionate.

* Prefer correctness by construction and reusable correctness theorems.
* Prefer independently checkable certificates for complex mathematical transformations.
* Formal guarantees must constrain actual production behavior, not disconnected models.
* Complement formal verification with adversarial, property-based, regression, and integration testing.
* Never claim stronger guarantees than have actually been established.

### 8. Engineering integrity

Distill should remain maintainable, secure, responsive, and scalable.

* Prefer coherent abstractions, clear responsibilities, and minimal unnecessary complexity.
* Preserve appropriate execution isolation, trust boundaries, and user data protections.
* Measure correctness, coverage, usability, and performance independently.
* Never improve reported results by weakening verification, suppressing failures, manipulating benchmarks, or special-casing evaluation examples.

## Development governance

This constitution takes precedence over implementation plans, architectural preferences, benchmark targets, and agent instructions.

Developers and agents are free to redesign implementations provided that the constitutional guarantees remain satisfied.

Every significant change must provide appropriate evidence of correctness and preserve previously established guarantees. Tests, formal specifications, and verification policies must not be weakened merely to accommodate an implementation.

Distill may develop incrementally toward its full vision, but unsupported or incomplete functionality must be represented honestly.

When requirements cannot all be satisfied, preserve mathematical integrity and authorial intent, expose the limitation, and seek maintainer resolution where necessary.

Only the project maintainers may authorize constitutional amendments.
