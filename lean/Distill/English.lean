import Distill.English.Notation
import Distill.English.Errors
import Distill.English.Tactics
import Distill.English.RoundTrip
import Distill.English.Compose

/-!
# Distill.English

Umbrella module for **English as Lean syntax** in Distill:
- `Distill.English.Notation` — LaTeX math as real Lean 4 terms (`latex[...]`, `latexTerm`,
  `normalizeLatexToLeanTerm`, `supportedLatexCommands`, native `∖` and `∅` set notation).
- `Distill.English.Errors` — Plain-English error translator (`PlainEnglishError`,
  `translateLeanError`, `translateException`).
- `Distill.English.Tactics` — Controlled English tactic syntax (Verbose-Lean style) with bounded,
  kernel-checked justification search.
- `Distill.English.RoundTrip` — Informalizer → `Distill.English` syntax printer and fresh-env
  round-trip verifier (`printProofAsEnglishSyntax`, `verifyRoundTrip`).
- `Distill.English.Compose` — Lean-native declaration composer and inline MathLive delimiter
  normalizer (`composeEnglishDeclCore`, `normalizeEnglishStepMath`).
-/
