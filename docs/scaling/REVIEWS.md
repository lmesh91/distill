# What reviews found

See "Review before a push" in `AGENTS.md`. "Missed" is filled in when somebody finds something later.

| Change | Role | Real findings | Not real | Missed, by whom it was found, and why |
| --- | --- | --- | --- | --- |
| Textbook definitions (e6dbc7b, 6e24709) | none | | | By Astra: laws that were printed and read again; numerals such as 2 taken for natural numbers; `∀` dropped over a set that can be empty; a type as a law; `S(n)` and `0` cannot be used after the definition |
| What a sentence claims, names as words, groups (8351f22..99da61c) | mathematical fidelity | 10. The worst: "If a = 0, then 1 + 1 = 0", and every other sentence with a part, was about natural numbers after the top level had been fixed, and `verify` said that a false theorem was verified. Also: letters that stand for two things, two operations with one symbol on one set, a definition of a word that means something else | 3 suspicions | |
| The same | adversary, architecture, a beginner | 14, the first of them the same as above. A word with two meanings was taken for one of them. "By the definition of field" did not know a word that "Let K be a field" knew. Combined definitions hid a class that the text below names, lost comments, and lost text that Lean cannot read. Raw messages of Lean for the likely mistakes of a beginner. Four mutations that no test noticed | 6 mutations without an effect | |

## What that changed

- The first list of attacks is made from what Astra found: numerals, the empty type, types where a claim belongs, and using a definition right after it.
- Both reviews found the numerals, independently, in sentences with parts. The fix for what Astra had found was tested with the sentences that Astra had written. So a fix is now tried in every kind of sentence: `Tests/Models.lean` has a list of them (`around`), and a new kind of sentence belongs in it.
- Three findings were one thing that is decided in two places: what a word means, which operations a kind of set has, how a formula is grouped. The architect asks for each new rule which other code has to know it.
- "Nothing is hidden" was tested by looking at the definition. It has to be tested by what comes after it, too: does anything below name what is hidden?
