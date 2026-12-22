# Known issues

- **Titles:** a `distill theorem` title cannot contain a Lean keyword (`open`, `end`, `where`, ...). The parse error names the word but does not say why it is not allowed.
- **Case splits:** English can state two to six cases, and a case can introduce facts but not new objects. `rcases h with ⟨x, hx⟩ | h` on an existential stays an opaque step.
- **Mixed sections:** when an unfinished section mixes English and Lean steps, Code view shows and edits it as one block. Editing it there turns the whole section into Lean.
