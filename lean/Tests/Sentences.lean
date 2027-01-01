import Distill

/-!
# What sentences mean

Each sentence is read and compared with what an undergraduate would take it to mean. What can be
understood in two ways, or is a beginner's mistake, has to give one short message that says so.
-/

namespace Distill.Tests.Sentences

open Lean Meta Elab Command Distill Distill.Core Distill.English

private def objects := "(α β : Type) (A B C : Set α) (f : α → β) (P Q R S : Prop) (m n k a b : Nat) (x y z : α)"

private def withObjects (act : TermElabM Unit) : CommandElabM Unit := do
  let .ok stx := Parser.runParserCategory (← getEnv) `command s!"example {objects} : True := trivial"
    | throwError "the objects cannot be read"
  liftTermElabM <| Term.elabBinders stx[1][1][0].getArgs fun _ => act

private def parse (category : Name) (s : String) : TermElabM Syntax := do
  match Parser.runParserCategory (← getEnv) category s with
  | .ok stx => return stx
  -- Leave out the place, which is at the start of the message.
  | .error e => throwError (": ".intercalate ((e.splitOn ": ").drop 1))

private def read (sentence : String) : TermElabM Expr := do
  let stx ← parse `distill_prop sentence
  instantiateMVars (← Term.withoutErrToSorry <| Term.withSynthesize <| Term.elabType (← distillPropToTerm stx))

private def means : List (String × String) := [
  ("P implies Q and Q implies R", "(P → Q) ∧ (Q → R)"),
  ("if P implies Q and R, then S", "(P → Q ∧ R) → S"),
  ("if u is a natural number, then u is nonnegative", "∀ (u : Nat), 0 ≤ u"),
  ("x and y are elements of A with x ≠ y", "x ∈ A ∧ y ∈ A ∧ x ≠ y"),
  ("the square of m = 9", "m * m = 9"),
  ("the square of m + 1 ≤ 9 and P", "(m + 1) * (m + 1) ≤ 9 ∧ P"),
  ("the sum of m and n = k", "m + n = k"),
  ("P and not P", "P ∧ ¬P"),
  ("the sum of m and n is not 5", "¬m + n = 5"),
  ("every element of the union of A and B is in C", "∀ (w : α), w ∈ A ∪ B → w ∈ C"),
  ("x cannot be in A", "¬x ∈ A"),
  ("the sets A and B are subsets of C", "A ⊆ C ∧ B ⊆ C"),
  ("the function f is injective", "Function.Injective f"),
  ("m < n < k and P", "m < n ∧ n < k ∧ P"),
  ("Q, provided that P", "P → Q"),
  ("given u ∈ A, u ∈ B", "∀ (u : α), u ∈ A → u ∈ B"),
  ("there exists u such that v < m whenever v > u", "∃ u, ∀ (v : Nat), v > u → v < m"),
  ("there exists a natural number u dividing n", "∃ u, u ∣ n"),
  ("every set containing A contains B", "∀ (w : Set α), A ⊆ w → B ⊆ w"),
  ("if P, if Q, then R", "P → Q → R"),
  ("B contains A", "A ⊆ B"),
  ("every x in A is not in B", "∀ (x : α), x ∈ A → ¬x ∈ B"),
  ("no element of A is in B", "¬∃ w, w ∈ A ∧ w ∈ B"),
  ("all elements of A are not in B", "∀ (w : α), w ∈ A → ¬w ∈ B"),
  ("x is in A and B", "x ∈ A ∧ x ∈ B"),
  ("x is in A or B", "x ∈ A ∨ x ∈ B"),
  ("x is not in A or B", "¬(x ∈ A ∨ x ∈ B)"),
  ("x is not in A and P", "¬x ∈ A ∧ P"),
  ("x is not in A and x is in B", "¬x ∈ A ∧ x ∈ B"),
  ("x is in neither A nor B", "¬(x ∈ A ∨ x ∈ B)"),
  ("x is in both A and B", "x ∈ A ∧ x ∈ B"),
  ("x is in either A or B", "x ∈ A ∨ x ∈ B"),
  ("x is not in both A and B", "¬(x ∈ A ∧ x ∈ B)"),
  ("A and B are subsets of C", "A ⊆ C ∧ B ⊆ C"),
  ("A, B, and C are subsets of C", "A ⊆ C ∧ B ⊆ C ∧ C ⊆ C"),
  ("f is not injective or surjective", "¬(Function.Injective f ∨ Function.Surjective f)"),
  ("f is neither injective nor surjective", "¬Function.Injective f ∧ ¬Function.Surjective f"),
  ("f is injective but not surjective", "Function.Injective f ∧ ¬Function.Surjective f"),
  ("for every x, there exists y such that f x = f y and x = y",
    "∀ (x : α), ∃ y, f x = f y ∧ x = y"),
  ("there exists x such that f x = f y for every y", "∃ x, ∀ (y : α), f x = f y"),
  ("if P then Q if R", "P → R → Q"),
  ("P only if Q", "P → Q"),
  ("P if and only if Q and R", "P ↔ Q ∧ R"),
  ("P or Q implies R", "P ∨ Q → R"),
  ("P and Q implies R", "P ∧ Q → R"),
  ("P, Q, and R implies S", "P ∧ Q ∧ R → S"),
  ("if P, Q and R", "P → Q ∧ R"),
  ("if P, Q, and R", "P → Q ∧ R"),
  ("if P, Q, and R, then S", "P ∧ Q ∧ R → S"),
  ("P unless Q", "¬Q → P"),
  ("P but not Q", "P ∧ ¬Q"),
  ("not P", "¬P"),
  ("P and not Q", "P ∧ ¬Q"),
  ("if P or Q, then R and S", "P ∨ Q → R ∧ S"),
  ("if P then Q and if R then S", "(P → Q) ∧ (R → S)"),
  ("if P then Q, and if R then S", "(P → Q) ∧ (R → S)"),
  ("for every x ∈ A, x ∈ B, and for every x ∈ B, x ∈ A",
    "(∀ (x : α), x ∈ A → x ∈ B) ∧ ∀ (x : α), x ∈ B → x ∈ A"),
  ("for every x, if x ∈ A then x ∈ B, and if x ∈ B then x ∈ C",
    "∀ (x : α), (x ∈ A → x ∈ B) ∧ (x ∈ B → x ∈ C)"),
  ("for every x, if x ∈ A then x ∈ B, and for every x, if x ∈ B then x ∈ A",
    "(∀ (x : α), x ∈ A → x ∈ B) ∧ ∀ (x : α), x ∈ B → x ∈ A"),
  ("for every x ∈ A, x ∈ B and there exists y such that f y = f x",
    "∀ (x : α), x ∈ A → x ∈ B ∧ ∃ y, f y = f x"),
  ("for every x ∈ A, x ∈ B, and P", "(∀ (x : α), x ∈ A → x ∈ B) ∧ P"),
  ("if some element of A is in B, then P", "(∃ w, w ∈ A ∧ w ∈ B) → P"),
  ("there is no x in A such that x is in B", "¬∃ x, x ∈ A ∧ x ∈ B"),
  ("there is no x such that x is in B", "¬∃ x, x ∈ B"),
  ("x is an element of A and B", "x ∈ A ∧ x ∈ B"),
  ("2 and 3 divide n", "2 ∣ n ∧ 3 ∣ n"),
  ("2 and 3 do not divide n", "¬2 ∣ n ∧ ¬3 ∣ n"),
  ("m is divisible by 2 and 3", "2 ∣ m ∧ 3 ∣ m"),
  ("m is divisible by 2 or 3", "2 ∣ m ∨ 3 ∣ m"),
  ("m is not divisible by 2 or 3", "¬(2 ∣ m ∨ 3 ∣ m)"),
  ("either P or Q", "P ∨ Q"),
  ("both P and Q", "P ∧ Q"),
  ("for all m, n > 5, m + n > 10", "∀ (m n : Nat), m > 5 → n > 5 → m + n > 10"),
  ("for all m and n > 5, m + n > 10", "∀ (m n : Nat), m > 5 → n > 5 → m + n > 10"),
  ("for every m < n, m < n + 1", "∀ (m : Nat), m < n → m < n + 1"),
  ("there exists a unique n such that n = 2", "∃ n, n = 2 ∧ ∀ (n' : Nat), n' = 2 → n' = n"),
  ("there is exactly one element of A", "∃ w, w ∈ A ∧ ∀ (u : α), u ∈ A → u = w"),
  ("A has an element", "∃ w, w ∈ A"),
  ("A has no elements", "¬∃ w, w ∈ A"),
  ("for all u, v ∈ A, u = v", "∀ (u v : α), u ∈ A → v ∈ A → u = v"),
  ("for all u and v in A, u = v", "∀ (u v : α), u ∈ A → v ∈ A → u = v"),
  ("u = v for all u, v ∈ A", "∀ (u v : α), u ∈ A → v ∈ A → u = v"),
  ("for all m, n, k < 5, m = n", "∀ (m n k : Nat), m < 5 → n < 5 → k < 5 → m = n"),
  ("for every m and every n > m, n > 0", "∀ (m n : Nat), n > m → n > 0"),
  ("for every m and n > m, n > 0", "∀ (m n : Nat), n > m → n > 0"),
  ("for every m > 0 and n > 0, m + n > 0", "∀ (m : Nat), m > 0 → ∀ (n : Nat), n > 0 → m + n > 0"),
  ("P or Q, and R", "(P ∨ Q) ∧ R"),
  ("P implies Q, and Q implies R", "(P → Q) ∧ (Q → R)"),
  ("P implies Q, and Q implies R, and R implies S", "(P → Q) ∧ (Q → R) ∧ (R → S)"),
  ("it is not the case that P and Q", "¬(P ∧ Q)"),
  ("there exists u such that u > 3, and P", "∃ u, u > 3 ∧ P"),
  ("if m > 3 for every m, then P", "(∀ (m : Nat), m > 3) → P"),
  ("some element of A is in B and in C", "∃ w, w ∈ A ∧ w ∈ B ∧ w ∈ C"),
  ("every element of A is in B or C", "∀ (w : α), w ∈ A → w ∈ B ∨ w ∈ C"),
  ("every element of A or B is in C", "∀ (w : α), w ∈ A ∨ w ∈ B → w ∈ C"),
  ("P and Q are false", "¬P ∧ ¬Q"),
  ("P and Q do not hold", "¬P ∧ ¬Q"),
  ("neither P nor Q holds", "¬P ∧ ¬Q"),
  ("both P and Q imply R", "P ∧ Q → R"),
  ("P and Q imply R", "P ∧ Q → R"),
  ("either P or Q implies R", "P ∨ Q → R"),
  ("m and n are not positive", "¬0 < m ∧ ¬0 < n"),
  ("m and n are not equal", "¬m = n"),
  ("m and n are not both positive", "¬(0 < m ∧ 0 < n)"),
  ("m or n is positive", "0 < m ∨ 0 < n"),
  ("x and y are in A or B", "(x ∈ A ∨ x ∈ B) ∧ (y ∈ A ∨ y ∈ B)"),
  ("A contains x and y", "x ∈ A ∧ y ∈ A"),
  ("A does not contain x", "¬x ∈ A"),
  ("A does not contain x or y", "¬(x ∈ A ∨ y ∈ A)"),
  ("A or B contains x", "x ∈ A ∨ x ∈ B"),
  ("x belongs to both A and B", "x ∈ A ∧ x ∈ B"),
  ("P if and only if m = 2 * u for some u", "P ↔ ∃ u, m = 2 * u"),
  ("x ∈ A if and only if f x = f u for every u", "x ∈ A ↔ ∀ (u : α), f x = f u"),
  ("u ∈ A if and only if f x = f u for every u", "∀ (u : α), u ∈ A ↔ f x = f u"),
  ("there exists u ∈ A and v ∈ B such that u = v", "∃ u, u ∈ A ∧ ∃ v, v ∈ B ∧ u = v"),
  ("there exist u ∈ A and v ∈ B such that u = v", "∃ u, u ∈ A ∧ ∃ v, v ∈ B ∧ u = v"),
  ("if P, Q and R then S", "P ∧ Q ∧ R → S"),
  ("if P, Q or R, then S", "P ∨ Q ∨ R → S"),
  ("f is not both injective and surjective", "¬(Function.Injective f ∧ Function.Surjective f)"),
  ("there exist u ∈ A and v ∈ B with f u = f v and P", "∃ u, u ∈ A ∧ ∃ v, v ∈ B ∧ f u = f v ∧ P"),
  ("there exist an element u of A and an element v of B such that u = v",
    "∃ u, u ∈ A ∧ ∃ v, v ∈ B ∧ u = v"),
  ("there exist m > 3 and n > 4", "∃ m, m > 3 ∧ ∃ n, n > 4"),
  ("if m > 0 and there exists x ∈ A such that x ∈ B, then P", "(m > 0 ∧ ∃ x, x ∈ A ∧ x ∈ B) → P"),
  ("for every a in A, a is in B", "∀ (a : α), a ∈ A → a ∈ B"),
  ("for every a ∈ A, a ∈ B", "∀ (a : α), a ∈ A → a ∈ B"),
  ("for all a, b ∈ A, a = b", "∀ (a b : α), a ∈ A → b ∈ A → a = b"),
  ("there is a in A such that a ∈ B", "∃ a, a ∈ A ∧ a ∈ B"),
  ("there is an a in A such that a ∈ B", "∃ a, a ∈ A ∧ a ∈ B"),
  ("there exists a in A", "∃ a, a ∈ A"),
  ("there exists a natural number a", "∃ a, True"),
  ("there exists a natural number a such that a > 2", "∃ a, a > 2"),
  ("a is positive", "0 < a"),
  ("a divides b", "a ∣ b"),
  ("a is a divisor of b", "a ∣ b"),
  ("a and b are divisors of n", "a ∣ n ∧ b ∣ n"),
  ("if a is positive, then a > 0", "0 < a → a > 0"),
  ("for every natural number a and every natural number b, a = b", "∀ (a b : Nat), a = b"),
  ("there exists a set A such that x is in A", "∃ A : Set α, x ∈ A"),
  ("for every set A, A ⊆ A", "∀ (A : Set α), A ⊆ A"),
  ("for every subset D of A, D ⊆ B", "∀ (D : Set α), D ⊆ A → D ⊆ B"),
  ("for every subset D of A and B, D ⊆ B", "∀ (D : Set α), D ⊆ A ∧ D ⊆ B → D ⊆ B"),
  ("for every function g from α to β, g = f", "∀ (g : α → β), g = f"),
  ("for every function g : α → β, g = f", "∀ (g : α → β), g = f"),
  ("for every g : α → β, g = f", "∀ (g : α → β), g = f"),
  ("for every injective function g from α to β, g = f",
    "∀ (g : α → β), Function.Injective g → g = f"),
  ("there is an injective function from α to β", "∃ w, Function.Injective w"),
  ("there exist a, b such that a = b", "∃ a b, a = b"),
  ("there exist a and b such that a = b", "∃ a b, a = b"),
  ("there exist a and b with a = b and b = a", "∃ a b, a = b ∧ b = a"),
  ("there is a natural number that is positive", "∃ w, 0 < w"),
  ("every natural number that is positive is nonzero", "∀ (w : Nat), 0 < w → w ≠ 0"),
  ("there exists a natural number n which is positive", "∃ n, 0 < n"),
  ("for every positive n, n > 0", "∀ (n : Nat), 0 < n → n > 0"),
  ("for all positive natural numbers m, n, m + n > 0", "∀ (m n : Nat), 0 < m → 0 < n → m + n > 0"),
  ("for every nonzero natural number n, n > 0", "∀ (n : Nat), n ≠ 0 → n > 0"),
  ("every natural number is nonnegative", "∀ (w : Nat), 0 ≤ w"),
  ("every natural number divides 0", "∀ (w : Nat), w ∣ 0"),
  ("P and Q together imply R", "P ∧ Q → R"),
  ("P implies not Q", "P → ¬Q"),
  ("P implies that Q", "P → Q"),
  ("A = B if A ⊆ B and B ⊆ A", "A ⊆ B ∧ B ⊆ A → A = B"),
  ("x ∈ A only when x ∈ B", "x ∈ A → x ∈ B"),
  ("x ∈ A unless x ∈ B", "¬x ∈ B → x ∈ A"),
  ("f is an injective", "Function.Injective f"),
  ("if W ⊆ A then W ⊆ B", "∀ (W : Set α), W ⊆ A → W ⊆ B"),
  ("for every x in Q, x = x", "∀ (x : Q), x = x"),
  ("there exists natural number n such that n = 2", "∃ n, n = 2"),
  ("f(x) = f(y)", "f x = f y"),
  ("f (x) = f (y)", "f x = f y"),
  ("m < n implies m < n + 1 for all m, n", "∀ (m n : Nat), m < n → m < n + 1"),
  ("for every subset D of A and B, D = D", "∀ (D : Set α), D ⊆ A ∧ D ⊆ B → D = D"),
  ("there exist u, v, and w in A such that u = v", "∃ u v w, u ∈ A ∧ v ∈ A ∧ w ∈ A ∧ u = v")]

private def mistakes : List (String × String) := [
  ("x is not in A and B",
    "'not … and …' can be read in two ways. Say 'not … both … and …', or say 'not' again"),
  ("P if Q if R",
    "this can be read in two ways. Use parentheses to say which is meant"),
  ("P implies Q implies R",
    "this can be read in two ways. Use parentheses to say which is meant"),
  ("P, and Q implies R",
    "this can be read in two ways. Use parentheses to say which is meant"),
  ("P implies Q, and R",
    "this can be read in two ways. Use parentheses to say which is meant"),
  ("not P and Q",
    "'not P and Q' can be read in two ways. Say 'it is not the case that …', or put 'not' last"),
  ("if any element of A is in B, then P",
    "'any' can mean 'every' or 'some'. Say which one"),
  ("m is in A", "'in' does not fit here, where m : Nat and A : Distill.Set α"),
  ("f(x) is in A", "'in' does not fit here, where f x : β and A : Distill.Set α"),
  ("A is positive", "'positive' does not fit here, where A : Distill.Set α"),
  ("P implies Q and R and S implies P",
    "this can be read in two ways. Use parentheses to say which is meant"),
  ("P is equivalent to Q and R",
    "This can mean (P ↔ Q) ∧ (P ↔ R) or (P ↔ Q) ∧ R. Say which one is meant"),
  ("x ∈ A and B",
    "'B' is not a statement. Its type is Distill.Set α"),
  ("m is positive and even",
    "'even' is not known here. If it is a word, this sentence cannot be read"),
  ("m < n and k",
    "'k' is not a statement. Its type is Nat"),
  ("if P and Q or R then S",
    "'and' and 'or' together can be read in two ways. Add a comma or parentheses, as in 'P and Q, or R'"),
  ("P if and only if Q if and only if R",
    "this can be read in two ways. Use parentheses to say which is meant"),
  ("P implies Q if and only if R",
    "this can be read in two ways. Use parentheses to say which is meant"),
  ("for every m, m > 0 or m = 0 and P",
    "'and' and 'or' together can be read in two ways. Add a comma or parentheses, as in 'P and Q, or R'"),
  ("m = u for some u and m > 3",
    "'m' is known already, so it is not clear whether this is about a new object"),
  ("m = u + 1 for some u, and m > 3",
    "'m' is known already, so it is not clear whether this is about a new object"),
  ("for every m there is n with n > m and P",
    "Distill cannot tell what kind of object 'm' is. Say it, as in 'natural number m'"),
  ("for every m there is an n with n > m",
    "Distill cannot tell what kind of object 'm' is. Say it, as in 'natural number m'"),
  ("P or Q is false",
    "it is not clear whether all of this is false, or only the last part"),
  ("neither P nor Q implies R",
    "this can be read in two ways. Use parentheses to say which is meant"),
  ("m and n is positive",
    "'m' is not a statement. Its type is Nat"),
  ("P, Q, and R are equivalent",
    "'equivalent' is about 2 objects"),
  ("A does not contain x and y",
    "'not … and …' can be read in two ways. Say 'not … both … and …', or say 'not' again"),
  ("f is not injective and surjective",
    "'not … and …' can be read in two ways. Say 'not … both … and …', or say 'not' again"),
  ("there exists u ∈ A and x ∈ B",
    "'x' is known already, so it is not clear whether this is about a new object"),
  ("a is a natural number",
    "this only says what kind of object it is, which is known already"),
  ("some a is positive",
    "'a' is an object, and no kind of object. If it gets another name here, write 'x = a'"),
  ("every a is positive",
    "'a' is an object, and no kind of object. If it gets another name here, write 'x = a'"),
  ("no a is positive",
    "'a' is an object, and no kind of object. If it gets another name here, write 'x = a'"),
  ("For every x in A, X = X",
    "nothing above says what 'X' is"),
  ("m divides every natural number",
    "'divides' is not known here. If it is a word, this sentence cannot be read"),
  ("m divides some natural number",
    "'divides' is not known here. If it is a word, this sentence cannot be read"),
  ("x is in every set",
    "'in every set' is not a word that is known here. Did you mean 'in …'?"),
  ("x is in some subset of A",
    "'in some subset of A' is not a word that is known here. Did you mean 'in …'?"),
  ("f is injectve",
    "'injectve' is not a word that is known here. Did you mean 'injective'?"),
  ("A is subset of B",
    "'subset of B' needs an article: write 'a subset of …'"),
  ("A is a subste of B",
    "'subste of' is not a kind of object that is known here. Did you mean 'subset of …'?"),
  ("A is a subset B",
    "'subset' is not a kind of object that is known here. Did you mean 'subset of …'?"),
  ("w ∈ A",
    "nothing above says what 'w' is"),
  ("W ⊆ A",
    "nothing above says what 'W' is"),
  ("for every elephant e, e = e",
    "'elephant' is not a kind of object that is known here"),
  ("f is even",
    "'even' is not a word that is known here. Write 'import Distill.Course' instead of 'import Distill' at the top, or define it"),
  ("there exists x such P",
    "write 'such that' here"),
  ("m is greater than",
    "'greater than' is not a word that is known here. Did you mean 'greater than or equal to …' or 'greater than …'?"),
  ("m is less n",
    "'less n' is not a word that is known here. Did you mean 'less than or equal to …' or 'less than …'?"),
  ("m is odd",
    "'odd' is not a word that is known here. Write 'import Distill.Course' instead of 'import Distill' at the top, or define it"),
  ("n is not a even number",
    "'even number' is not a kind of object that is known here. Write 'import Distill.Course' instead of 'import Distill' at the top, or define it")]


run_cmd withObjects do
  for (sentence, meaning) in means do
    let e ← try read sentence catch e => throwError "'{sentence}' is not read: {e.toMessageData}"
    let expected ← Term.withSynthesize <| Term.elabType (← parse `term meaning)
    unless ← isDefEq e expected do throwError "'{sentence}' is read as {e}, and not as {expected}"

run_cmd withObjects do
  for (sentence, message) in mistakes do
    let said ← try pure s!"it means {← ppExpr (← read sentence)}" catch e => e.toMessageData.toString
    unless said == message do throwError "'{sentence}' should say:\n  {message}\nand not:\n  {said}"

/-! ## Statements -/

run_cmd do
  for (statement, meaning) in [
      ("Suppose A, B and C are sets with A ⊆ B and B ⊆ C. Then A ⊆ C.",
        "∀ {α : Type} {A B C : Set α}, A ⊆ B ∧ B ⊆ C → A ⊆ C"),
      ("For any sets A and B, A ∩ B ⊆ A.", "∀ {α : Type} (A B : Set α), A ∩ B ⊆ A"),
      ("If n is a natural number, then n is nonnegative.", "∀ n : Nat, 0 ≤ n")] do
    let saved ← get
    let .ok stx := Parser.runParserCategory (← getEnv) `command
        s!"distill theorem said\n  {statement}\nproof\n  Proof omitted." | throwError "'{statement}' cannot be read"
    elabCommand stx
    if let some m := (← get).messages.toList.find? (·.severity == .error) then
      throwError "'{statement}' is not understood: {m.data}"
    liftTermElabM do
      let some info := (← getEnv).find? ((← getCurrNamespace) ++ `said) | throwError "'{statement}' states nothing"
      let type := info.type.instantiateLevelParams info.levelParams (info.levelParams.map fun _ => .zero)
      let expected ← Term.withSynthesize <| Term.elabType (← parse `term meaning)
      unless ← isDefEq type expected do
        throwError "'{statement}' is read as {type}"
    set saved

-- Proof steps read the same propositions.
example (P Q : Prop) (h : P) (k : ¬P) : Q := by
  Since P and not P, we have a contradiction.

example (P Q : Prop) (h : P → Q) (k : ¬Q) : ¬P := by
  Suppose that P.
  Then Q.
  Since Q and not Q, we have a contradiction.

example (P : Prop) : ¬P → ¬P := by
  Suppose that not P.
  Then not P.

-- A long sentence takes about as long as its parts, and is still read.
run_cmd withObjects do
  let long (n : Nat) (part joiner : String) := joiner.intercalate (List.replicate n part)
  for sentence in [long 40 "x is in A" " and ", long 40 "x is in A and B" " and ", long 40 "P" " or ",
      long 40 "x is in A or B" ", and ", long 40 "P implies Q" ", and ", long 40 "if P, then" " " ++ " Q",
      "for every " ++ long 20 "natural number m" " and every " ++ ", m = m"] do
    let start ← IO.monoMsNow
    discard <| parse `distill_prop sentence
    let time := (← IO.monoMsNow) - start
    if time > 3000 then throwError "it took {time} ms to read '{sentence}'"

end Distill.Tests.Sentences
