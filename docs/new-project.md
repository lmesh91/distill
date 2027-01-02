# A project of your own

A project that uses Distill is an ordinary Lean project. Its files can have English, Lean, or both, and what one file defines or proves has the same name in the files that import it.

`lean-toolchain` has the version of Lean that Distill has:

```
leanprover/lean4:v4.36.0
```

`lakefile.toml` says where Distill is. The first `lake build` compiles it, which takes a few minutes, and only once:

```toml
name = "Homework"
defaultTargets = ["Homework"]

[[require]]
name = "Distill"
git = "https://github.com/lmesh91/distill"
rev = "main"
subDir = "lean"

[[lean_lib]]
name = "Homework"
```

`Homework.lean` imports the files of the project. `Homework/Basic.lean` defines a word and proves something with it:

```lean
import Distill
open Distill Distill.Set Distill.English

/-- A number is even if it is twice an integer. -/
def Even (n : Int) : Prop := ∃ k, n = 2 * k
distill adjective Even "even"

distill theorem sum of evens
  Let m and n be integers.
  Suppose that m and n are even.
  Then m + n is even.
proof
  Since m is even, m = 2a for some integer a.
  Since n is even, n = 2b for some integer b.
  Then m + n = 2(a + b).
  Thus m + n is even.
```

A file that does not import Distill can be opened, too, such as one of a library: the page gives Lean the same text with `import Distill.Engine` behind the last import, which changes nothing in the document. The words for its definitions come from commands such as `distill adjective` in it or in what it imports. A definition is shown with what the commands below it say: `Distill/Course.lean` and `Distill/Library/Sets.lean` are examples.

`import Distill.Course` instead of `import Distill` brings the usual words of a first course: even, odd, prime, congruent, power set, image, disjoint, bijective, reflexive, symmetric, transitive and a few more. Then a file does not define them itself.

`Homework/Sums.lean` uses the word and the theorem:

```lean
import Homework.Basic
open Distill Distill.Set Distill.English

distill theorem sum of three evens
  Let a, b, and c be integers.
  Suppose that a, b, and c are even.
  Then a + b + c is even.
proof
  By sum of evens, a + b is even.
  Since a + b and c are even, a + b + c is even by sum of evens.
```

`lake build` checks the project. To ask what is verified, and why something is not:

```sh
lake build && lake exe distill verify Homework/Basic.lean Homework/Sums.lean
```

An agent can use `--json` and apply the sentences that are offered: see [the command line](command-line.md#is-it-verified). `scripts/test-command-line.py` builds the project on this page, so what is here works.
