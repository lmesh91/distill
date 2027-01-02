# The sentences that Distill reads

<!-- Made by scripts/make-reference.py. Change lean/Distill/English/Wordings.lean and run it again. -->

A file that is written in English begins with

```lean
import Distill
open Distill Distill.Set Distill.English
```

A theorem has a title, its statement, `proof`, and the sentences of the proof. Each sentence ends with a full stop. What
belongs to a case or to a part of the proof is indented under its first sentence. To see whether a file is verified, run
`lake exe distill verify FILE.lean`: see [the command line](command-line.md).

## Examples

Each of these is checked by a test. Words such as "even" are not built in: a file or one that it imports defines them. See
[a project of your own](new-project.md), and `scripts/survey/corpus/Preliminaries.lean` for many more.

A direct proof:

```
distill theorem sum of evens
  Let m and n be integers.
  Suppose that m and n are even.
  Then m + n is even.
proof
  Since m is even, there exists an integer a such that m = 2a.
  Since n is even, there exists an integer b such that n = 2b.
  Then m + n = 2a + 2b = 2(a + b).
  Since a + b is an integer, m + n is even.
```

The contrapositive:

```
distill theorem square even
  Let n be an integer.
  If n^2 is even, then n is even.
proof
  We prove the contrapositive.
  Suppose n is odd.
  Then n = 2k + 1 for some integer k.
  Then n^2 = 4k^2 + 4k + 1 = 2(2k^2 + 2k) + 1, so n^2 is odd.
```

Cases:

```
distill theorem n squared plus n
  Let n be an integer.
  Then n^2 + n is even.
proof
  We consider two cases.
  Case 1: n is even.
    Then n = 2k for some integer k.
    So n^2 + n = 4k^2 + 2k = 2(2k^2 + k).
    Thus n^2 + n is even.
  Case 2: n is odd.
    Then n = 2k + 1 for some integer k.
    So n^2 + n = 4k^2 + 6k + 2 = 2(2k^2 + 3k + 1).
    Thus n^2 + n is even.
```

Two sets are equal:

```
distill theorem distributive sets
  Let A, B, and C be sets.
  Then A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C).
proof
  First, we show A ∩ (B ∪ C) ⊆ (A ∩ B) ∪ (A ∩ C).
    Let x ∈ A ∩ (B ∪ C).
    Then x ∈ A and x ∈ B ∪ C.
    So x ∈ B or x ∈ C.
    If x ∈ B, then x ∈ A ∩ B, so x ∈ (A ∩ B) ∪ (A ∩ C).
    If x ∈ C, then x ∈ A ∩ C, so x ∈ (A ∩ B) ∪ (A ∩ C).
  Next, we show (A ∩ B) ∪ (A ∩ C) ⊆ A ∩ (B ∪ C).
    Let x ∈ (A ∩ B) ∪ (A ∩ C).
    Then x ∈ A ∩ B or x ∈ A ∩ C.
    In both cases, x ∈ A and x ∈ B ∪ C.
    Hence x ∈ A ∩ (B ∪ C).
```

Sets that are listed:

```
distill theorem two element subset
  Let A be a set.
  Let a, b ∈ A.
  Then {a, b} ⊆ A.
proof
  Let x ∈ {a, b}.
  Then x = a or x = b.
  If x = a, then x ∈ A.
  If x = b, then x ∈ A.
```

## Text between the declarations

Everything outside of a declaration that no command starts is a comment, written in Markdown: headings, **bold** and _italic_ words, lists, quotations, links, `code`, blocks of code, and formulas in LaTeX between `$` or `$$`. The Document shows it as rich text, and the signs come back where the cursor is. Code view shows it as it is written.

- In the file, plain text is `-- …`, line by line. Text with a heading, a list, code or a formula of its own is `/- … -/`. Lean reads neither, so text can stand anywhere, also above the imports. A comment that you wrote yourself keeps its form.
- Lean says what a command can start with, so commands that you have made with `syntax` or `macro` are no text. To write a comment that starts with such a word, put `-- ` before it. A comment stays one, whatever you change in it. Under a declaration in Lean, leave an empty line first, since a line right below can still be a part of it.
- A formula in a comment is LaTeX, so `\inf` stays as it is there. In sentences and in proofs, it becomes the symbol.
- Comments inside of a proof are shown as they are written.

## Statements

- `Let x ∈ A.`, `Let n be an integer.`, `Let A, B, and C be sets.`, `Let f : ℤ → ℤ be given by f(n) = 2n + 1.`
- `Let m be n^2.`, `Let X be the range of f.` give a name to a value. So does `Let m = n^2.`
- `Let A be a set of even integers.`, `Let A be the set of all integers n such that n is even.`
- With `import Distill.Course`: `f(X)` and `f⁻¹(Y)` are the image and the preimage of a set, and `Aᶜ` is everything that is not in `A`.
- `Suppose that P.`, `Suppose P and Q.`
- `Then P.`, or only `P.` The last sentence is what the theorem says.

## Definitions, structures and inductive types

```
distill def even
  Let n be an integer.
  We say that n is even if there exists k such that n = 2 * k.

distill def interval
  An interval consists of integers lo and hi such that lo ≤ hi.

distill def group
  A group is a set G with a binary operation *, an element 1 and a unary operation ⁻¹ such that for all a, b, c ∈ G:
  - (a * b) * c = a * (b * c).
  - a * 1 = a and 1 * a = a.
  - a * a⁻¹ = 1 and a⁻¹ * a = 1.

distill def natural numbers
  The natural numbers are defined inductively by the following rules:
  - 0 is a natural number.
  - If n is a natural number, then its successor S(n) is a natural number.
  These are the only natural numbers.

distill instance
  Let I and J be elements of Interval.
  We define I ≤ J to mean that J.lo ≤ I.lo and I.hi ≤ J.hi.
```

An instance gives a type an operation or a relation that it does not have yet: "We define p + q to be …", "We define the element 0 of Point to be …".

A definition can also say "We define the square of n to be n * n.", "We define Big n to mean that n > 100.", "A subset of B is a set A such that
A ⊆ B." and "We define a function f from ℕ to ℕ by f 0 = 1 and f (n + 1) = (n + 1) * f n."

The notation and other words for the same thing belong to the definition:

```
distill def proper subset
  Let A and B be sets.
  We say that A is a proper subset of B, and write A ⊊ B, if A ⊆ B and A ≠ B.
  We may also say that A is a strict subset of B, or that A is strictly contained in B.

distill def common part
  Let A and B be sets.
  We define the common part of A and B, written A ⊓ B, to be {x | x ∈ A and x ∈ B}.
  We may also call it the meeting of A and B.
```

"We write A ⊏ B if …" and "We write A ⊓ B for …" give only a notation. A sign that Lean knows, such as ∪, gets its meaning for these objects. In a file of Lean, a definition
is shown in this way if its `notation`, its instance and its `distill noun`, `adjective`, `phrase` or `operation` stand right below it, without a comment in between.

## Sentences of a proof

In a form, `(a|b)` is one of the two, and `[a]` can be left out. A sentence can also begin with a small letter after another
one, as in `Then P, so Q.`, and have an adverb, such as `clearly`. In braces is what the writer fills in:

- `{claim}`: a statement: `x ∈ A`, `n is even`, `there is an integer k such that n = 2k`
- `{goal}`: a statement that is left to show
- `{facts}`: one or more statements: `P`, `P and Q`, `P, Q, and R`
- `{reason}`: `by` and a name: `by the definition of subset`, `by arithmetic`, `by sum of evens`
- `{notes}`: remarks in parentheses: `(by arithmetic)`, `(since x ∈ A)`
- `{described}`: an object and what it is: `x ∈ A`, `an even integer n`, `a set A such that A ⊆ B`
- `{description}`: what something is: `an integer`, `an odd natural number`
- `{objects}`: names: `x`, `x and y`
- `{object}`: a name
- `{calculation}`: a chain: `a = b (since P) = c`, `a < b ≤ c`

### Introducing objects and assumptions

- `(Let|Take|Fix|Consider|Given) [{article}] {described} [be (arbitrary|given)]`
- `(Let|Take|Fix) {objects} (be|to be|denote) [(any|two|three|four)] {description}`
- `(Let|Take|Fix) {described} (be|denote) [any] {description}`
- `(Suppose|Assume|We assume|Let us (suppose|assume)) [first] [that] {claim}`
- `(For|To (show|prove)|By [way of]) ([the] contrapositive|contraposition) [,] (suppose|assume) [that] {claim}`

### Claims

- `[(Then|Thus|So|Hence|Therefore|Also|Now) [,]] (Because|Since|As|Given [that]|From|Combining|Together with) {facts} [,] [(we (have|get|obtain|conclude|deduce|know|see|find) [that]|we (can|may) write|it follows [that]|[(this|it)] {link})] {claim} [{reason}] {notes}`
- `(Because|Since|As) {facts}, {reason}, [(we (have|get|obtain|conclude|see) [that])] {claim} {notes}`
- `(Then|Thus|So|Hence|Therefore|Consequently|(Note|Notice|Observe|Recall|Claim) [that] |We [can] (have|conclude|obtain|get|know|see|note|observe|deduce) [that] |This (means|implies|gives|shows|yields) [that]|(In other words|That is),) [(,|:)] {claim} [{reason}] [[,] (since|because|as ) {facts}] {notes}`
- `[(Then|Thus|So|Hence|Also|Now) [,]] [(Because|Since|As) {facts} [,]] {property} (gives|yields|implies|shows) [that] {claim} {notes}`
- `(Substituting|Plugging|Putting) {sources} into {facts} [,] [(we (have|get|obtain|conclude|deduce|see|find) [that]|{link})] {claim} {notes}`
- `{opening} {claim} [{reason}] [[,] (since|because|as ) {facts}] {notes}`
- `We have [(now|thus|therefore)] (shown|proved|proven|established|seen) that {claim} {notes}`
- `(Simplifying|Rearranging|Expanding|Factoring|Combining|Solving for {object}|(Adding|Subtracting|Combining|Comparing) (these|the) [two] (equations|equalities|inequalities)) [,] [(this|both sides) [,]] (we (have|get|obtain|conclude|deduce|see|find) [that]|{link}) {claim} {notes}`
- `It follows [that] {claim} [{reason}] {notes}`
- `It follows from {facts} that {claim} {notes}`
- `(Using|But) {facts} [,] (we (have|get|obtain|conclude|deduce|see) [that]|[and] (so|therefore|hence|thus)) {claim} {notes}`
- `We (have|get|know|see) [that] {claim} [,] (since|because|as) {facts} {notes}`
- `(Since|Because|As|Given [that]) {object} was arbitrary, [we (conclude|have) [that]] {claim} {notes}`

### Calculations

- `[(Then|Thus|So|Hence|Therefore|Consequently|(Note|Observe) [that] |We [can] (have|conclude|obtain|get|know|see|note|observe|deduce|compute|calculate) [that] |This (means|implies|gives|shows|yields) [that]|(In other words|That is),) [(,|:)] ] {calculation} [{reason}]`
- `(Since|Because|As) {facts}, [we (have|get|obtain|see) [that]] {calculation} [{reason}]`
- `Applying (this|the) [(inclusion|lemma|result|fact|claim)] to {terms} {link} {claim} {notes}`

### What is left to show

- `It (suffices|is (enough|sufficient)) to (show|prove|establish) [that] {goal} {notes}`
- `(Since|Because|As) {facts} [,] it (suffices|is (enough|sufficient)) to (show|prove|establish) [that] {goal} {notes}`
- `We (only|just) need [to (show|prove) [that]] {goal} {notes}`
- `It (suffices|is (enough|sufficient)) to (find|give|exhibit) (a|an|some) {described} {notes}`
- `We (need|want|have) to (find|give|exhibit) (a|an|some) {described} {notes}`
- `We [(will|shall)] (show|prove|establish|claim) that {goal} {notes}`
- `We (derive|reach|show) a contradiction`
- `We [(will|shall)] (show|prove|establish) {relation} {notes}`
- `It remains to (show|prove|establish) [that] {goal} {notes}`
- `(We (need|have|want|wish)|(Our|The) goal is) to (show|prove|establish) [that] {goal} {notes}`
- `We (show|prove|establish|check) both (directions|direction)`
- `There are two (directions|implications) to (show|prove)`
- `We (show|prove|establish|check|apply) !(that|both (directions|direction)|the contrapositive) {parts}`

### Objects that exist

- `(Choose|Pick) [{article}] {described} [be (arbitrary|given)]`
- `[(Since|Because|As|From) {sources},] We [(can|may|now)] (choose|pick|take|fix) [{article}] {described}`
- `[(Since|Because|As|From) {sources},] We [(can|may|now)] (obtain|get|find) (an|a|some|two) {described}`
- `[(Since|Because|As|From) {sources},] We [(can|may|now)] (obtain|get|find) {objects} (such that|with|so that) {facts}`
- `(Choose|Pick|Take|Fix|Let) {objects} [be] (such that|with|so that) {facts}`
- `(Choose|Pick|Fix) (a|an|some) [element] {objects} (with|such that) {facts}`
- `(Choose|Pick|Take|Fix) such (a|an) [element] {object}`
- `(Let|Take|Fix) {object} be such an element`
- `(Let|Write|Say) {claim}`
- `We (can|may) write {claim}`
- `(Let|Write|Say) {claim} (for|with) [{article}] {described}`
- `[We (can|may) ] (Write|Say) {claim} [,] where {facts}`
- `(Take|Choose|Consider) {values}`
- `(Let|Set|Put|Define|Where) {values}`
- `(Let|Take) {object} (be|denote) {itsValue}`
- `(For|As) a counterexample, (let|take|consider|choose|set|suppose) {values}`
- `(This|The (statement|claim)) (fails|is (false|not true)|does not hold) (for|when|if) {values}`
- `[The {kind}] {values} is a counterexample`
- `The {kind} {value} is a counterexample [[,] (since|because|as) {facts}]`
- `{value} is a counterexample [[,] (since|because|as) {facts}]`
- `[(We claim that|We show that|Setting|(Then|So|Now|Here|Indeed) [,])] [the {kind}] {values} {works} [[,] (since|because|as) {facts}]`
- `[(Then|So|Now|Here) [,]] we (can|may) (take|choose|use) {values} [[,] (since|because|as) {facts}]`

### Contradiction and contraposition

- `(Suppose|Assume) [,] (for [the sake of] [a] contradiction|(to|on) the contrary|by way of contradiction) [,] [that] {claim}`
- `(For [the sake of] [a] contradiction|(To|On) the contrary|By way of contradiction |Aiming for a contradiction) [,] (suppose|assume) [that] {claim}`
- `((This|Which) is (a contradiction|absurd|impossible|not possible)|Which is (false|not true)|(A contradiction|Contradiction|Contradicting) |We [would] (have|get|obtain) a contradiction|We have (reached|obtained|derived|found) a contradiction) [[,] (with|to|since|because|as)] [{facts}] [{reason}] {notes}`
- `(This|It|Which) leads to a contradiction`
- `(This|Which) (proves|shows|establishes) the contrapositive`
- `((This|It|Which) contradicts|Contradicting) [the fact that|(the|our) (assumption|hypothesis) that|that] {facts} [{reason}] {notes}`
- `((This|It|Which) contradicts|Contradicting) {minimality} {notes}`
- `((This|It|Which) contradicts|Contradicting) (the|our) (assumption|hypothesis|assumptions|hypotheses)`
- `(Since|Because|As) {facts}, (we (have|get|obtain|reach)|this is) a contradiction [{reason}] {notes}`
- `(We [(will|shall)] (prove|show|establish|use)|It suffices to (prove|show|establish)) the contrapositive [(: |,) [that]] [{goal}]`
- `We (argue|proceed|prove (this|it)) by (contraposition|contrapositive)`
- `We use proof by (contraposition|contrapositive)`
- `(By|Proof by) [the] (contraposition|contrapositive)`

### Cases

- `We (consider|have) {count} cases`
- `There are {count} cases [to consider]`
- `We (argue|proceed|split) by cases`
- `We (consider|check) the possible cases`
- `(Since|Because|As) {claim}, (we (consider|have)|there are) ({count}|the possible) cases`
- `Either {claim}`
- `We (consider|check) (the|{count}) [possible] cases [(of|for)] {about}`
- `We (argue|proceed|split) by cases on {about}`
- `We (consider|check) the cases {facts} [(separately|in turn)]`
- `We (consider|split into) [{count}] cases, [according to] whether {claim}`
- `Case {number} ( {claim} ) [:]`
- `[In] [the] Case [({number}:)] [(where|(Suppose|Assume) [that])] {claim}`
- `The same (argument|logic|reasoning|proof) (applies|works|holds) (if|when|for the case (that|where)) {claim}`
- `Case {facts} hold`
- `Case {facts} [hold] for some {objects}`

### Without loss of generality

- `(Without loss of generality|WLOG) [,] [we (may|can)] (suppose|assume|let) [that] {claim}`
- `(Without loss of generality|WLOG) [,] {claim}`
- `[We (may|can)] (Suppose|Assume) [,] without loss of generality [,] that {claim}`
- `We (may|can) (suppose|assume), by symmetry, [that] {claim}`
- `[(By symmetry|(Dividing [({numbers}|{objects})]|After dividing [({numbers}|{objects})]) by (their|the|a|any) [greatest] common (divisor|factor|divisors|factors) [of {terms}]),] We (may|can) (suppose|assume) [that] {claim}`
- `(Among|Of) all [the] [(such|these|possible)] {solution} [{tuple}] [,] [(we|let us)] [(can|may)] (choose|pick|take|fix|consider) [the] one (with|for which|such that|where) {measure} [is] {minimal}`
- `[We [(can|may)] ] (Choose|Pick|Take|Fix|Consider) [such] [(a|an|the)] {solution} [{tuple}] (with|for which|such that|where) {measure} [is] {minimal}`
- `(Let|Take|Fix) ({tuple}|{object}) (be|to be) [such] (a|the) {solution} (with|for which|such that|where) {measure} [is] {minimal}`
- `(Let|Take|Fix) {object} (be|to be) (a|the) {minimal} [such] {solution}`
- `(Choose|Pick|Take|Fix|Consider) (a|the) {minimal} [such] {solution} {object}`
- `We (may|can) (suppose|assume|choose them so) that {measure} is {minimal} [among all such {solution}]`

### Induction

- `We (proceed|argue|prove (this|it|the claim)) by [(mathematical|{strong})] induction [on {about}]`
- `We (use [{strong}] induction|induct) [on {about}]`
- `(The proof is by|Proof by|By) [(mathematical|{strong})] induction [on {about}]`
- `[The] (Base case|{inductive}) [{closes}]`
- `(Suppose|Assume) [that] the (claim|statement|result|formula) (holds|is true) for [some] {object}`

### Finishing

- `We are done`
- `(So|Thus|Hence|Therefore|Then|Now) [,] we are done`
- `As (desired|required|claimed|needed|wanted)`
- `(This|Which) (completes|finishes|concludes) the (proof|argument|induction)`
- `This proves the (claim|theorem|lemma|proposition|result)`
- `The (claim|theorem|lemma|proposition|result|statement) is (proved|proven)`
- `(This|Which) is what we (wanted|needed|had) to (show|prove)`
- `(This|The (claim|result|statement)) (is (clear|immediate|true|obvious)|holds|follows) [by (assumption|hypothesis|definition)]`
- `Which (is (clear|immediate|true|obvious|trivial)|holds)`
- `There is nothing left to (show|prove)`
- `Proof omitted`
