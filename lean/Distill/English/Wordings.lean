import Distill.English.Wording

/-!
# The words for each move

Every clause that Distill can read. `Distill.English.Wording` explains the notation. To accept
another way of saying something, add a line.
-/

namespace Distill.English

open Distill.Core

/-! ## Introducing objects and assumptions -/

scoped wording Move.introduce
  "(Let|Take|Fix|Consider) [(an|any)] [(arbitrary|any)] [element] {object} (∈|in) {set}"
scoped wording Move.introduce
  "(Let|Take|Fix|Consider) [(an|any)] [(arbitrary|any)] [element] {object} [: {type}]"
scoped wording Move.introduce
  "(Let|Take|Fix|Consider) {object} be [(an|any)] [(arbitrary|any)] element [of {set}]"
scoped wording Move.introduce "(Suppose|Assume) [first] ~ [that] {claim}"

/-! ## Claims -/

scoped wording Move.claim
  "(Because|Since|As|Given [that]|From|Combining|Together with) !({object} was) {facts} [,]
   [(we ~ (have|get|obtain|conclude|deduce|know|see|find) [that]|it follows ~ [that]|[(this|it)] {link})]
   ~ {claim} ~ [{reason}] {notes}"
scoped wording Move.claim
  "(Then|Thus|So|Hence|Therefore|Consequently|(Note|Notice|Observe|Recall|Claim) [that]
    |We ~ (have|conclude|obtain|get|know|see|note|observe) [that]) [,]
   ~ {claim} ~ [{reason}] {notes}"
scoped wording Move.claim "It follows ~ [that] {claim} ~ [{reason}] {notes}"
scoped wording Move.claim
  "We ~ (have|get|know|see) [that] {claim} [,] (since|because|as) {facts} {notes}"
scoped wording Move.claim
  "(Since|Because|As|Given [that]) {object} was arbitrary, [we ~ (conclude|have) [that]] {claim} {notes}"
scoped wording Move.apply
  "Applying (this|the) [(inclusion|lemma|result|fact|claim)] to {terms} {link} ~ {claim} {notes}"

/-! ## What is left to show -/

scoped wording Move.reduce "It suffices to (show|prove|establish) [that] {goal} {notes}"
scoped wording Move.prove "We ~ (show|prove|establish) that {goal} {notes}"
scoped wording Move.prove "It remains to (show|prove|establish) [that] {goal} {notes}"
scoped wording Move.prove "We ~ (need|have) to (show|prove|establish) [that] {goal} {notes}"
scoped wording Move.split "We ~ (show|prove|establish|check) both (directions|direction)"
scoped wording Move.split
  "We ~ (show|prove|establish|check|apply) !(that|both (directions|direction)|the contrapositive) {parts}"

/-! ## Objects that exist -/

scoped wording Move.obtain
  "[(Since|Because|As|From) {sources} ,]
   (Choose|Pick|We [(can|may|now)] ~ (choose|pick|take|fix|obtain|get|find))
   [(a|an|some)] [element] {object} (∈|in) {set} [(such that|with|so that) {facts}]"
scoped wording Move.obtain
  "[(Since|Because|As|From) {sources} ,]
   (Choose|Pick|We [(can|may|now)] ~ (choose|pick|take|fix|obtain|get|find))
   [(a|an|some)] [element] {objects} (such that|with|so that) {facts}"
scoped wording Move.obtain "(Choose|Pick|Take|Fix) such (a|an) [element] {object}"
scoped wording Move.obtain "(Let|Take|Fix) {objects} be such that {facts}"
scoped wording Move.obtain "(Let|Take|Fix) {object} be such an element"
scoped wording Move.obtain "(Let|Take|Fix) {object} (∈|in) {set} [be] such that {facts}"
scoped wording Move.obtain "(Let|Write) {claim} for some {objects}"
scoped wording Move.witness "(Take|Choose|Let|Consider|Set) {values}"
scoped wording Move.witness "[(We claim that|We show that)] {values} {works}"

/-! ## Contradiction and contraposition -/

scoped wording Move.suppose
  "(Suppose|Assume) [,] (for [the sake of] [a] contradiction|(to|on) the contrary|by way of contradiction)
   [,] [that] {claim}"
scoped wording Move.suppose
  "(For [the sake of] [a] contradiction|(To|On) the contrary|By way of contradiction
    |Aiming for a contradiction) [,] (suppose|assume) [that] {claim}"
scoped wording Move.contradiction
  "((This|Which) is (a contradiction|absurd|impossible)|(A contradiction|Contradiction|Contradicting)
    |We ~ (have|get|obtain) a contradiction|We have (reached|obtained|derived|found) a contradiction)
   [[,] (with|to|since|because|as)] [{facts}] {notes}"
scoped wording Move.contradiction
  "((This|It|Which) contradicts|Contradicting) [the fact that|(the|our) (assumption|hypothesis) that|that]
   {facts} {notes}"
scoped wording (priority := high) Move.contrapose
  "(We ~ (prove|show|establish|use)|It suffices to (prove|show|establish)) the contrapositive
   [(: |,) [that]] [{goal}]"
scoped wording Move.contrapose "We ~ (argue|proceed|prove (this|it)) by (contraposition|contrapositive)"
scoped wording Move.contrapose "We use proof by (contraposition|contrapositive)"

/-! ## Cases -/

scoped wording Move.cases "We consider two cases"
scoped wording (priority := high) Move.cases "(Since|Because|As) {claim}, we consider {count} cases"
scoped wording Move.case "Case {claim}"
scoped wording Move.case "Case {facts} hold"
scoped wording (priority := high) Move.case "Case {facts} [hold] for some {objects}"

/-! ## Finishing -/

scoped wording Move.done "We are done"
scoped wording Move.omit "Proof omitted"

end Distill.English
