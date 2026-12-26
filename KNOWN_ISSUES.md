# Known issues

- **Obtaining an object:** `obtain ⟨x, hx⟩ := h` is only explained as part of a case split. By itself it is shown as Lean, although English can do the same with `Suppose there exists x such that x ∈ A.`
- **Case splits:** English can state two to six cases. A case can be taken apart into objects and facts, but no further: `rcases h with ⟨x, hx | hx⟩` is shown as Lean.
- **Titles:** the title of a theorem can use any word, but no punctuation other than hyphens and apostrophes.
- **Functions without a name:** "The composition of two injective functions is injective" is not read as a statement, because it does not say between which sets the functions go. Write `Let f : α → β and g : β → γ.` first.
- **Elements of a set that the same sentence introduces:** "For every ring R, for all a ∈ R, …" is not read. Write `Let R be a ring.` first.
- **Differences and quotients of whole numbers:** `n - 1` and `n / 2` are asked about unless Distill sees that nothing is taken from something smaller, or that there is no rest. It knows the facts at that place, what is always so for remainders (`n * (n + 1) / 2`), and that `a ^ n ≥ 1` for a number `a ≥ 1`. For another reason, say it before the formula, as in `Since n + 1 ≤ 2 ^ n, …`.
- **Sets that nobody has named:** in `Let f : A → B. If g ∘ f is injective, then f is injective.`, nothing says where `g` goes to, and Distill takes `g : B → A`. So the theorem is about fewer functions than its author may think. The Lean beside it shows that. Write `Let g : B → C.` first.
- **Numbers that nobody has named:** Distill asks which numbers a statement is about if only its claim says so: `If 2 * n = 3, then n is even.` It does not ask where nothing is supposed of them, as in `For every x there is an integer k with x = k.`, and not for everything that is inside of "there is", "there is no … such that" and "it is not the case that". There it takes integers without a word, and the Lean beside it says so. Write `For every integer x`.
