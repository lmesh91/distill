# Specification of the two-way editor

The rules that the English and Lean views must keep. [`CONSTITUTION.md`](../../CONSTITUTION.md) takes precedence, and [ARCHITECTURE.md](ARCHITECTURE.md) explains how they are met.

`MUST`, `MUST NOT` and `SHOULD` are used as in RFC 2119.

## 1. Verification

- **1.1** Only Lean decides whether a proof is valid. No parser, frontend code or AI may report `verified`.
- **1.2** A declaration MUST NOT be `verified` if it has an error, `sorry`, an open goal, or a disallowed axiom, including through a theorem it uses. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
- **1.3** The editor MUST NOT say Verified unless its inspection is of the current text and every declaration in it is verified.
- **1.4** Verified means that the statement _as written in Lean_ was proved. It does not mean that the statement is what the author had in mind, and MUST NOT be presented that way.
- **1.5** Submissions are checked by the server on their own (see the [API docs](../api/README.md)), and MUST NOT rely on anything the editor reports.

## 2. Source and views

- **2.1** The source text is the only stored state. It MUST stay a Lean file that checks without Distill's editor.
- **2.2** Editing a step in one view MUST NOT change the source of any other step, comment or paragraph.
- **2.3** Text that cannot be parsed MUST be kept as it was written.
- **2.4** When a document is verified, the Lean shown in Code view MUST verify on its own.
- **2.5** English produced from Lean SHOULD be valid Distill English that proves the same statement. Steps shown as opaque are the exception.
- **2.6** A `sorry` that the Lean view adds to close an unfinished proof MUST NOT be saved.
- **2.7** Text that was typed in a view MUST stay in that view as it was typed, also while Lean cannot read it. The other view keeps its last translation until then.
- **2.8** The indentation of a line MUST be the writer's choice. Lines that are indented below a step are its proof.
- **2.9** In Document view, only formulas are set as mathematics. The words between them MUST be text.

## 3. Identity and versions

- **3.1** Step and declaration IDs MUST depend only on the declaration's name and the step's place in it. Lean's `MVarId` and `FVarId` MUST NOT be used outside the check that made them.
- **3.2** Answers about an earlier version of the text MUST be thrown away.

## 4. Explanations

- **4.1** Hover data, citations and links MUST come from Lean, never from searching the rendered text.
- **4.2** A step that cannot be explained MUST be shown as Lean. Distill MUST NOT make up reasoning.
- **4.3** Anything a check filled in by itself MUST be visible, as a citation or an expandable detail.
- **4.4** A step that relies on an unproved step MUST say so.

## 5. Unfinished proofs

- **5.1** An unfinished or wrong step MUST NOT hide the rest of the document. Other steps are still checked and translated.
- **5.2** Unfinished work is a warning at the step where it stops. A mistake is an error at the step that made it.

## 6. Extensions

- **6.1** New subjects, notation and sentences MUST be possible from outside `lean/Distill/`, through the [attributes](../informalization/pipeline.md#extending).

## How the rules are enforced

| Rules    | Checked by                                                                                               |
| -------- | -------------------------------------------------------------------------------------------------------- |
| 1.2      | Proofs in `Distill.Core.Invariants`; `Tests.Regression`, `Tests.UnfinishedProofs`                        |
| 1.3      | `src/lib/document/status.test.ts`, `scripts/test-view-agreement.py`                                      |
| 1.5      | `npm run test:submissions`, `npm run test:levels`                                                        |
| 2.2, 2.3 | `src/lib/document/*.test.ts`, `scripts/test-block-edits-browser.py`, `scripts/test-hybrid-browser.py`    |
| 2.4      | `scripts/test-view-agreement.py`, `Tests.RecordedLeanSuite`                                              |
| 2.5      | `Tests.DemoLevels`, `Tests.SetsRoundTrip`, `Tests.CaseSplitsSuite`, `Tests.SayAndRead`, `Tests.ReadBack` |
| 2.6, 5.2 | `Tests.UnfinishedProofs`, `scripts/test-block-edits-browser.py`                                          |
| 2.7, 2.8 | `scripts/test-typing-browser.py`, `Tests.IndentedProofs`                                                 |
| 2.9      | `Tests.WordsAndFormulas`, `Tests.Typesetting`, `scripts/test-display.py`, `lake exe survey proofread`    |
| 3.1      | `Tests.RpcSuite`                                                                                         |
| 3.2      | `src/lib/lean/client.test.ts`, `src/lib/editor/editorState.test.ts`                                      |
| 4.1      | `Tests.HoverableWords`, `src/lib/editor/livePreview.test.ts`                                             |
| 4.2, 5.1 | `Tests.Regression`                                                                                       |
| 4.3      | `Tests.NoHiddenReasoning`                                                                                |
| 6.1      | `Tests.ConstructExtensibility`, `Tests.DomainExtensibility`, `Tests.ExtensibilityCheck`                  |
