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
  "(Let|Take|Fix|Consider|Given) [{article}] {described} [be (arbitrary|given)]"
scoped wording Move.introduce
  "(Let|Take|Fix) {objects} (be|to be|denote) [(any|two|three|four)] {description}"
scoped wording (priority := low) Move.introduce "(Let|Take|Fix) {described} (be|denote) [any] {description}"
scoped wording Move.introduce "(Suppose|Assume|We assume|Let us (suppose|assume)) [first] ~ [that] {claim}"
scoped wording (priority := high) Move.introduce
  "(For|To (show|prove)|By [way of]) ([the] contrapositive|contraposition) [,] (suppose|assume) [that] {claim}"

/-! ## Claims -/

scoped wording Move.claim
  "[(Then|Thus|So|Hence|Therefore|Also|Now) [,]] (Because|Since|As|Given [that]|From|Combining|Together with) !({object} was) {facts} [,]
   [(we ~ (have|get|obtain|conclude|deduce|know|see|find) [that]|we (can|may) ~ write|it follows ~ [that]|[(this|it)] {link})]
   ~ {claim} ~ [{reason}] {notes}"
scoped wording Move.claim "(Because|Since|As) {facts} , {reason} , [(we ~ (have|get|obtain|conclude|see) [that])] {claim} {notes}"
scoped wording Move.claim
  "(Then|Thus|So|Hence|Therefore|Consequently|(Note|Notice|Observe|Recall|Claim) [that]
    |We ~ [can] ~ (have|conclude|obtain|get|know|see|note|observe|deduce) [that]
    |This ~ (means|implies|gives|shows|yields) [that]|(In other words|That is),) [(,|:)]
   ~ {claim} ~ [{reason}] [[,] (since|because|as !(desired|required|claimed|needed|wanted|well|follows)) {facts}] {notes}"
scoped wording Move.claim
  "[(Then|Thus|So|Hence|Also|Now) [,]] [(Because|Since|As) {facts} [,]] {property} (gives|yields|implies|shows) [that] {claim} {notes}"
scoped wording Move.claim
  "(Substituting|Plugging|Putting) {sources} into {facts} [,]
   [(we ~ (have|get|obtain|conclude|deduce|see|find) [that]|{link})] ~ {claim} {notes}"
scoped wording (priority := low) Move.claim "{opening} {claim} ~ [{reason}] [[,] (since|because|as !(desired|required|claimed|needed|wanted|well|follows)) {facts}] {notes}"
scoped wording Move.claim "We have [(now|thus|therefore)] (shown|proved|proven|established|seen) that {claim} {notes}"
scoped wording Move.claim
  "(Simplifying|Rearranging|Expanding|Factoring|Combining|Solving for {object}|(Adding|Subtracting|Combining|Comparing) (these|the) [two] (equations|equalities|inequalities))
   [,] [(this|both sides) [,]] (we ~ (have|get|obtain|conclude|deduce|see|find) [that]|{link}) ~ {claim} {notes}"
scoped wording Move.claim "It follows ~ [that] {claim} ~ [{reason}] {notes}"
scoped wording Move.claim "It follows ~ from {facts} that {claim} {notes}"
scoped wording Move.claim
  "(Using|But) {facts} [,] (we ~ (have|get|obtain|conclude|deduce|see) [that]|[and] (so|therefore|hence|thus)) ~
   {claim} {notes}"
scoped wording Move.claim
  "We ~ (have|get|know|see) [that] {claim} [,] (since|because|as) {facts} {notes}"
scoped wording Move.claim
  "(Since|Because|As|Given [that]) {object} was arbitrary, [we ~ (conclude|have) [that]] {claim} {notes}"
/-! ## Calculations -/

scoped wording (priority := high) Move.calculate
  "[(Then|Thus|So|Hence|Therefore|Consequently|(Note|Observe) [that]
    |We ~ [can] ~ (have|conclude|obtain|get|know|see|note|observe|deduce|compute|calculate) [that]
    |This ~ (means|implies|gives|shows|yields) [that]|(In other words|That is),) [(,|:)] ~] {calculation} ~ [{reason}]"
scoped wording (priority := high) Move.calculate
  "(Since|Because|As) {facts}, [we ~ (have|get|obtain|see) [that]] {calculation} ~ [{reason}]"

scoped wording Move.apply
  "Applying (this|the) [(inclusion|lemma|result|fact|claim)] to {terms} {link} ~ {claim} {notes}"

/-! ## What is left to show -/

scoped wording Move.reduce
  "It ~ (suffices|is (enough|sufficient)) to (show|prove|establish) [that] {goal} {notes}"
scoped wording Move.reduce
  "(Since|Because|As) {facts} [,] it ~ (suffices|is (enough|sufficient)) to (show|prove|establish) [that] {goal}
   {notes}"
scoped wording Move.reduce "We (only|just) need [to (show|prove) [that]] {goal} {notes}"
scoped wording Move.reduce
  "It ~ (suffices|is (enough|sufficient)) to (find|give|exhibit) (a|an|some) {described} {notes}"
scoped wording Move.reduce "We ~ (need|want|have) to (find|give|exhibit) (a|an|some) {described} {notes}"
scoped wording Move.prove "We ~ [(will|shall)] ~ (show|prove|establish|claim) that {goal} {notes}"
scoped wording Move.prove "We ~ (derive|reach|show) a contradiction"
scoped wording Move.prove "We ~ [(will|shall)] ~ (show|prove|establish) {relation} {notes}"
scoped wording Move.prove "It remains to (show|prove|establish) [that] {goal} {notes}"
scoped wording Move.prove
  "(We ~ (need|have|want|wish)|(Our|The) goal is) to (show|prove|establish) [that] {goal} {notes}"
scoped wording Move.split "We ~ (show|prove|establish|check) both (directions|direction)"
scoped wording Move.split "There are two (directions|implications) to (show|prove)"
scoped wording Move.split
  "We ~ (show|prove|establish|check|apply) !(that|both (directions|direction)|the contrapositive) {parts}"

/-! ## Objects that exist -/

scoped wording Move.obtain
  "(Choose|Pick) [{article}] {described} [be (arbitrary|given)]"
scoped wording Move.obtain
  "[(Since|Because|As|From) {sources} ,]
   We [(can|may|now)] ~ (choose|pick|take|fix) [{article}] {described}"
scoped wording Move.obtain
  "[(Since|Because|As|From) {sources} ,]
   We [(can|may|now)] ~ (obtain|get|find) (an|a|some|two) {described}"
scoped wording (priority := high) Move.obtain
  "[(Since|Because|As|From) {sources} ,]
   We [(can|may|now)] ~ (obtain|get|find) {objects} (such that|with|so that) {facts}"
scoped wording (priority := high) Move.obtain
  "(Choose|Pick|Take|Fix|Let) {objects} [be] (such that|with|so that) {facts}"
scoped wording (priority := high) Move.obtain
  "(Choose|Pick|Fix) (a|an|some) [element] {objects} (with|such that) {facts}"
scoped wording (priority := high) Move.obtain "(Choose|Pick|Take|Fix) such (a|an) [element] {object}"
scoped wording (priority := high) Move.obtain "(Let|Take|Fix) {object} be such an element"
scoped wording (priority := low) Move.obtain "(Let|Write|Say) {claim}"
scoped wording (priority := low) Move.obtain "We (can|may) ~ write {claim}"
scoped wording (priority := low) Move.obtain "(Let|Write|Say) {claim} (for|with) [{article}] {described}"
scoped wording (priority := low) Move.obtain "[We (can|may) ~] (Write|Say) {claim} [,] where {facts}"
scoped wording (priority := high) Move.witness "(Take|Choose|Consider) {values}"
scoped wording (priority := high + 1) Move.define "(Let|Set|Put|Define|Where) {values}"
scoped wording (priority := low) Move.define "(Let|Take) {object} (be|denote) {itsValue}"
scoped wording (priority := high) Move.witness
  "(For|As) a counterexample, ~ (let|take|consider|choose|set|suppose) {values}"
scoped wording Move.witness "(This|The (statement|claim)) (fails|is (false|not true)|does not hold) (for|when|if) {values}"
scoped wording (priority := high) Move.witness "[The {kind}] {values} is a counterexample"
scoped wording (priority := high) Move.witness "The {kind} {value} is a counterexample [[,] (since|because|as) {facts}]"
scoped wording Move.witness "{value} is a counterexample [[,] (since|because|as) {facts}]"
scoped wording (priority := high) Move.witness
  "[(We claim that|We show that|Setting|(Then|So|Now|Here|Indeed) [,])] [the {kind}] {values} {works} [[,] (since|because|as) {facts}]"
scoped wording (priority := high) Move.witness "[(Then|So|Now|Here) [,]] we (can|may) ~ (take|choose|use) {values} [[,] (since|because|as) {facts}]"

/-! ## Contradiction and contraposition -/

scoped wording Move.suppose
  "(Suppose|Assume) [,] (for [the sake of] [a] contradiction|(to|on) the contrary|by way of contradiction)
   [,] [that] {claim}"
scoped wording Move.suppose
  "(For [the sake of] [a] contradiction|(To|On) the contrary|By way of contradiction
    |Aiming for a contradiction) [,] (suppose|assume) [that] {claim}"
scoped wording Move.contradiction
  "((This|Which) is (a contradiction|absurd|impossible|not possible)|Which is (false|not true)|(A contradiction|Contradiction|Contradicting)
    |We ~ [would] ~ (have|get|obtain) a contradiction|We have (reached|obtained|derived|found) a contradiction)
   [[,] (with|to|since|because|as)] [{facts}] [{reason}] {notes}"
scoped wording Move.contradiction "(This|It|Which) ~ leads to a contradiction"
scoped wording Move.contradiction "(This|Which) ~ (proves|shows|establishes) the contrapositive"
scoped wording Move.contradiction
  "((This|It|Which) contradicts|Contradicting) [the fact that|(the|our) (assumption|hypothesis) that|that]
   {facts} [{reason}] {notes}"
scoped wording (priority := high) Move.contradiction "((This|It|Which) contradicts|Contradicting) {minimality} {notes}"
scoped wording Move.contradiction
  "((This|It|Which) contradicts|Contradicting) (the|our) (assumption|hypothesis|assumptions|hypotheses)"
scoped wording (priority := high) Move.contradiction
  "(Since|Because|As) {facts}, (we ~ (have|get|obtain|reach)|this is) a contradiction [{reason}] {notes}"
scoped wording (priority := high) Move.contrapose
  "(We ~ [(will|shall)] ~ (prove|show|establish|use)|It suffices to (prove|show|establish)) the contrapositive
   [(: |,) [that]] [{goal}]"
scoped wording Move.contrapose "We ~ (argue|proceed|prove (this|it)) by (contraposition|contrapositive)"
scoped wording Move.contrapose "We use proof by (contraposition|contrapositive)"
scoped wording Move.contrapose "(By|Proof by) [the] (contraposition|contrapositive)"

/-! ## Cases -/

scoped wording Move.cases "We ~ (consider|have) {count} cases"
scoped wording Move.cases "There are {count} cases [to consider]"
scoped wording Move.cases "We ~ (argue|proceed|split) by cases"
scoped wording Move.cases "We ~ (consider|check) the possible cases"
scoped wording (priority := high) Move.cases
  "(Since|Because|As) {claim}, (we ~ (consider|have)|there are) ({count}|the possible) cases"
scoped wording (priority := high) Move.cases "!(either) Either {claim}"
scoped wording Move.cases
  "We ~ (consider|check) (the|{count}) [possible] cases [(of|for)] {about}"
scoped wording Move.cases "We ~ (argue|proceed|split) by cases on {about}"
scoped wording Move.cases
  "We ~ (consider|check) the cases !(of|for) {facts} [(separately|in turn)]"
scoped wording Move.cases
  "We ~ (consider|split into) [{count}] cases, [according to] whether {claim}"
scoped wording Move.case "Case {number} ( {claim} ) [:]"
scoped wording Move.case "[In] [the] Case [({number} :)] [(where|(Suppose|Assume) [that])] {claim}"
scoped wording Move.sameCase
  "The same (argument|logic|reasoning|proof) ~ (applies|works|holds) (if|when|for the case (that|where)) {claim}"
scoped wording Move.case "Case {facts} hold"
scoped wording (priority := high) Move.case "Case {facts} [hold] for some {objects}"

/-! ## Without loss of generality -/

scoped wording (priority := high) Move.wlog
  "(Without loss of generality|WLOG) [,] [we (may|can)] (suppose|assume|let) [that] {claim}"
scoped wording Move.wlog "(Without loss of generality|WLOG) [,] {claim}"
scoped wording Move.wlog
  "[We (may|can)] (Suppose|Assume) [,] without loss of generality [,] that {claim}"
scoped wording Move.wlog "We ~ (may|can) (suppose|assume) , by symmetry , [that] {claim}"
-- "We may assume" says that it is enough, and "Assume" does not.
scoped wording Move.wlog
  "[(By symmetry|(Dividing [({numbers}|{objects})]|After dividing [({numbers}|{objects})]) by (their|the|a|any) [greatest] common (divisor|factor|divisors|factors) [of {terms}]) ,] We ~ (may|can) ~ (suppose|assume) [that] {claim}"

-- "Choose one with a + b + c minimal": what is known of the numbers here is known of the smallest such numbers, too.
scoped wording (priority := high) Move.wlog
  "(Among|Of) all [the] [(such|these|possible)] {solution} [{tuple}] [,] [(we|let us)] [(can|may)] ~ (choose|pick|take|fix|consider) [the] one (with|for which|such that|where) {measure} [is] {minimal}"
scoped wording (priority := high) Move.wlog
  "[We [(can|may)] ~] (Choose|Pick|Take|Fix|Consider) [such] [(a|an|the)] {solution} [{tuple}] (with|for which|such that|where) {measure} [is] {minimal}"
scoped wording (priority := high) Move.wlog
  "(Let|Take|Fix) ({tuple}|{object}) (be|to be) [such] (a|the) {solution} (with|for which|such that|where) {measure} [is] {minimal}"
scoped wording (priority := high) Move.wlog "(Let|Take|Fix) {object} (be|to be) (a|the) {minimal} [such] {solution}"
scoped wording (priority := high) Move.wlog "(Choose|Pick|Take|Fix|Consider) (a|the) {minimal} [such] {solution} {object}"
scoped wording (priority := high) Move.wlog
  "We ~ (may|can) (suppose|assume|choose them so) that {measure} is {minimal} [among all such {solution}]"

/-! ## Induction -/

scoped wording Move.induct
  "We ~ (proceed|argue|prove (this|it|the claim)) by [(mathematical|{strong})] induction [on {about}]"
scoped wording Move.induct "We ~ (use [{strong}] induction|induct) [on {about}]"
scoped wording Move.induct "(The proof is by|Proof by|By) [(mathematical|{strong})] induction [on {about}]"
scoped wording Move.inductionCase "[The] (Base case|{inductive}) [{closes}]"
scoped wording (priority := high) Move.supposeFor
  "(Suppose|Assume) [that] the (claim|statement|result|formula) (holds|is true) for [some] {object}"

/-! ## Finishing -/

scoped wording Move.done "We are done"
scoped wording Move.done "(So|Thus|Hence|Therefore|Then|Now) [,] we are done"
scoped wording Move.done "As (desired|required|claimed|needed|wanted)"
scoped wording Move.done
  "(This|Which) (completes|finishes|concludes) the (proof|argument|induction)"
scoped wording Move.done "This proves the (claim|theorem|lemma|proposition|result)"
scoped wording Move.done "The (claim|theorem|lemma|proposition|result|statement) is (proved|proven)"
scoped wording Move.done
  "(This|Which) is what we (wanted|needed|had) to (show|prove)"
scoped wording Move.done
  "(This|The (claim|result|statement)) (is (clear|immediate|true|obvious)|holds|follows)
   [by (assumption|hypothesis|definition)]"
scoped wording Move.done "Which ~ (is (clear|immediate|true|obvious|trivial)|holds)"
scoped wording Move.done "There is nothing left to (show|prove)"
scoped wording Move.omit "Proof omitted"

end Distill.English
