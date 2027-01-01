import Std.Data.HashSet

/-!
# What makes the survey fail

Counts can hide a mistake: a sentence that was not read and is now read as something else leaves the count of
those that are understood as it was. So each kind of mistake is a reason by itself.
-/

namespace Survey

/-- What a survey found, next to what the repository says it should be. -/
structure Findings where
  /-- What Distill takes to mean something else than its author. -/
  misread : List String := []
  /-- What does not work now, and what is known not to. -/
  gaps : List String := []
  knownGaps : List String := []
  numbers : List (String × Nat) := []
  numbersBefore : List (String × Nat) := []
  galleryIsClean : Bool := true

/-- Every reason to fail, for the one who has to repair it. -/
def Findings.problems (f : Findings) : List String :=
  let list (xs : List String) := "\n".intercalate (xs.take 60)
  let known : Std.HashSet String := .ofList f.knownGaps
  let new := f.gaps.filter (!known.contains ·)
  let worse := f.numbers.filter fun (k, n) => ((f.numbersBefore.lookup k).map fun b => decide (n < b)).getD false
  let gone := f.numbersBefore.filter fun (k, _) => (f.numbers.lookup k).isNone
  (if f.misread.isEmpty then [] else [s!"Distill takes these to mean something else than their author. That is never \
    right, whatever else is read:\n{list f.misread}"]) ++
  (if new.isEmpty then [] else [s!"These worked before, and are not in scripts/survey/gaps.txt:\n{list new}"]) ++
  (if worse.isEmpty then [] else [s!"Worse than scripts/survey/coverage.md: {worse.map (·.1)}. Compare `lake exe \
    survey --list` before and after your change. If the change is right anyway, run `lake exe survey --write`."]) ++
  (if gone.isEmpty then [] else [s!"Not counted any more: {gone.map (·.1)}."]) ++
  (if f.galleryIsClean then [] else ["The gallery has mistakes. `lake exe survey proofread` lists them."])

private def fine : Findings :=
  { gaps := ["a"], knownGaps := ["a", "b"], numbers := [("sentences", 5)], numbersBefore := [("sentences", 5)] }

#guard fine.problems.isEmpty
-- One sentence is misread that was not read before: every number is as it was, and it fails.
#guard { fine with misread := ["If a + b > 10, then a > 5"] }.problems.length == 1
-- One sentence works now and another does not: the number is as it was, and it fails.
#guard { fine with gaps := ["c"] }.problems.length == 1
#guard { fine with numbers := [("sentences", 4)] }.problems.length == 1
#guard { fine with numbers := [] }.problems.length == 1
#guard { fine with galleryIsClean := false }.problems.length == 1

end Survey
