import { chromium } from '/tmp/pw-runner/node_modules/playwright-core/index.mjs';
import { execSync } from 'node:child_process';
import fs from 'node:fs';
import path from 'node:path';

const BASE_URL = process.env.E2E_BASE_URL || 'http://127.0.0.2:5179/app/lean';
const OUT_DIR = '/home/spark/distill-bidirectional/artifacts/browser-evidence';
fs.mkdirSync(OUT_DIR, { recursive: true });

/**
 * Full 10-section Elementary Set Theory textbook chapter from
 * docs/bidirectional/corpus/textbook_chapter.md — ORIGINAL UNMODIFIED mathematical English.
 */
const CHAPTER_ITEMS = [
  // ===================== SECTION 1 =====================
  {
    id: 'Sec1-Prose',
    section: 1,
    kind: 'note',
    title: 'Chapter 1: Elementary Set Theory — Section 1: Introduction and Notation',
    statement:
      'Chapter 1: Elementary Set Theory. Section 1: Introduction and Notation. In elementary mathematics, a set is a collection of objects drawn from a fixed universe of discourse $\\alpha$. We characterize each set $A$ over $\\alpha$ by its membership predicate $x \\in A$, with negation $x \\notin A$ standing for $\\neg (x \\in A)$. Given a predicate $P(x)$, set-builder notation forms $\\{x \\mid P(x)\\}$. From membership alone we build inclusion $A \\subseteq B$ ($\\forall x, x \\in A \\to x \\in B$), equality $A = B$ by extensionality, union $A \\cup B$, and intersection $A \\cap B$. Throughout this chapter, $A, B, C, D$ denote sets over $\\alpha$.'
  },

  // ===================== SECTION 2 =====================
  {
    id: 'Sec2-Prose',
    section: 2,
    kind: 'note',
    title: 'Section 2: Definitions and Basic Properties of Inclusion',
    statement:
      'Section 2: Definitions and Basic Properties of Inclusion. Using set-builder notation and basic logic, we introduce four useful concepts that will recur throughout the chapter.'
  },
  {
    id: 'Def 2.1',
    section: 2,
    kind: 'definition',
    title: 'Empty Set',
    statement: 'The empty set $\\emptyset$ over $\\alpha$ is the set with no elements: $\\emptyset := \\{x \\mid \\mathrm{False}\\}$.'
  },
  {
    id: 'Def 2.2',
    section: 2,
    kind: 'definition',
    title: 'Universal Set',
    statement: 'The universal set $U$ over $\\alpha$ is the set containing every element of $\\alpha$: $U := \\{x \\mid \\mathrm{True}\\}$.'
  },
  {
    id: 'Def 2.3',
    section: 2,
    kind: 'definition',
    title: 'Set Difference',
    statement: 'Given sets $A$ and $B$, the set difference $A \\setminus B$ is the set of elements that belong to $A$ but not to $B$: $A \\setminus B := \\{x \\mid x \\in A \\land x \\notin B\\}$.'
  },
  {
    id: 'Def 2.4',
    section: 2,
    kind: 'definition',
    title: 'Disjoint Sets',
    statement: 'Two sets $A$ and $B$ are disjoint if they share no elements; that is, for every element $x$, it is impossible for both $x \\in A$ and $x \\in B$ to hold: $\\mathrm{Disjoint}(A, B) :\\iff \\forall x, x \\in A \\to x \\in B \\to \\mathrm{False}$.'
  },
  {
    id: 'Prop 2.1',
    section: 2,
    kind: 'theorem',
    title: 'Empty Set Is a Subset of Every Set',
    statement: 'For every set $A$, $\\emptyset \\subseteq A$.',
    proofStyle: 'concise-paragraph',
    steps: [
      'Let $x$ be an arbitrary element and suppose $x \\in \\emptyset$. By definition of the empty set, this yields a contradiction ($\\mathrm{False}$), from which $x \\in A$ follows vacuously.'
    ]
  },
  {
    id: 'Prop 2.2',
    section: 2,
    kind: 'theorem',
    title: 'Every Set Is a Subset of the Universe',
    statement: 'For every set $A$, $A \\subseteq U$.',
    proofStyle: 'incremental',
    steps: [
      'Let $x$ be an arbitrary element and assume $x \\in A$.',
      'We need to show that $x \\in U$, which by definition means $\\mathrm{True}$.',
      'Since $\\mathrm{True}$ holds unconditionally, we conclude $x \\in U$.'
    ]
  },
  {
    id: 'Prop 2.3',
    section: 2,
    kind: 'theorem',
    title: 'Set Difference Inclusion',
    statement: 'For any sets $A$ and $B$, $A \\setminus B \\subseteq A$.',
    proofStyle: 'whole-paragraph',
    steps: [
      'Take any element $x \\in A \\setminus B$. By definition of set difference, we have both $x \\in A$ and $x \\notin B$. In particular, $x \\in A$, which shows that $A \\setminus B \\subseteq A$.'
    ]
  },
  {
    id: 'Prop 2.4',
    section: 2,
    kind: 'theorem',
    title: 'Symmetry of Disjointness',
    statement: 'For any sets $A$ and $B$, if $A$ and $B$ are disjoint, then $B$ and $A$ are disjoint.',
    proofStyle: 'incremental',
    steps: [
      'Suppose $A$ and $B$ are disjoint.',
      'To show that $B$ and $A$ are disjoint, let $x$ be an arbitrary element and assume $x \\in B$ and $x \\in A$.',
      'Since $A$ and $B$ are disjoint and we have both $x \\in A$ and $x \\in B$, we obtain a contradiction.',
      'Hence $B$ and $A$ are disjoint.'
    ]
  },

  // ===================== SECTION 3 =====================
  {
    id: 'Sec3-Prose',
    section: 3,
    kind: 'note',
    title: 'Section 3: Reflexivity and Transitivity of Inclusion',
    statement:
      'Section 3: Reflexivity and Transitivity of Inclusion. The inclusion relation $\\subseteq$ behaves like a partial order on sets. We begin with its two most basic order properties: reflexivity and transitivity.'
  },
  {
    id: 'Thm 3.1',
    section: 3,
    kind: 'theorem',
    title: 'Reflexivity of Inclusion',
    statement: 'For any set $A$, $A \\subseteq A$.',
    proofStyle: 'incremental',
    steps: [
      'Let $x$ be an arbitrary element.',
      'Assume $x \\in A$.',
      'Then immediately $x \\in A$.',
      'Since $x$ was arbitrary, $A \\subseteq A$.'
    ]
  },
  {
    id: 'Thm 3.2',
    section: 3,
    kind: 'theorem',
    title: 'Transitivity of Inclusion',
    statement: 'For any sets $A, B, C$, if $A \\subseteq B$ and $B \\subseteq C$, then $A \\subseteq C$.',
    proofStyle: 'whole-paragraph',
    steps: [
      'Suppose $A \\subseteq B$ and $B \\subseteq C$. To show $A \\subseteq C$, let $x$ be any element with $x \\in A$. Because $A \\subseteq B$, it follows that $x \\in B$. Applying $B \\subseteq C$ to $x \\in B$, we obtain $x \\in C$. Thus every element of $A$ belongs to $C$, so $A \\subseteq C$.'
    ]
  },

  // ===================== SECTION 4 =====================
  {
    id: 'Sec4-Prose',
    section: 4,
    kind: 'note',
    title: 'Section 4: Equality by Mutual Inclusion',
    statement:
      'Section 4: Equality by Mutual Inclusion. Inclusion is also antisymmetric: two sets that are subsets of one another must be equal. This is precisely the content of the Principle of Extensionality.'
  },
  {
    id: 'Thm 4.1',
    section: 4,
    kind: 'theorem',
    title: 'Antisymmetry of Inclusion',
    statement: 'For any sets $A$ and $B$, if $A \\subseteq B$ and $B \\subseteq A$, then $A = B$.',
    proofStyle: 'concise-paragraph',
    steps: [
      'This follows directly from the Principle of Extensionality applied to the two given inclusions $A \\subseteq B$ and $B \\subseteq A$.'
    ]
  },
  {
    id: 'Prop 4.2',
    section: 4,
    kind: 'theorem',
    title: 'Characterization of Set Equality',
    statement: 'For any sets $A$ and $B$, $A = B$ if and only if $A \\subseteq B$ and $B \\subseteq A$.',
    proofStyle: 'branch-case',
    steps: [
      'We prove both directions of the equivalence.',
      'Assume $A = B$. Substituting $B$ for $A$, it suffices to show $B \\subseteq B$ and $B \\subseteq B$, both of which hold by reflexivity of inclusion (Theorem 3.1).',
      { switchGap: true, text: 'Assume $A \\subseteq B$ and $B \\subseteq A$. By antisymmetry of inclusion (Theorem 4.1), we immediately conclude $A = B$.' }
    ]
  },
  {
    id: 'Prop 4.3',
    section: 4,
    kind: 'theorem',
    title: 'Characterization of the Empty Set',
    statement: 'For any set $A$, $A = \\emptyset$ if and only if $A \\subseteq \\emptyset$.',
    proofStyle: 'branch-case',
    steps: [
      'If $A = \\emptyset$, then $A \\subseteq \\emptyset$ holds by reflexivity (Theorem 3.1) after rewriting $A$ as $\\emptyset$.',
      { switchGap: true, text: 'Conversely, suppose $A \\subseteq \\emptyset$. We already know $\\emptyset \\subseteq A$ by Proposition 2.1. By mutual inclusion, $A = \\emptyset$.' }
    ]
  },

  // ===================== SECTION 5 =====================
  {
    id: 'Sec5-Prose',
    section: 5,
    kind: 'note',
    title: 'Section 5: Properties of Intersections',
    statement:
      'Section 5: Properties of Intersections. The intersection $A \\cap B$ is the largest set contained in both $A$ and $B$. We formalize this via the left/right inclusion laws and the universal property of intersection, and deduce idempotence and monotonicity.'
  },
  {
    id: 'Thm 5.1a',
    section: 5,
    kind: 'theorem',
    title: 'Left Intersection Inclusion',
    note: 'Part 1 of multi-part Theorem 5.1 (multi-part theorems must be split in UI)',
    statement: 'For any sets $A$ and $B$, $A \\cap B \\subseteq A$.',
    proofStyle: 'incremental',
    steps: [
      'Let $x$ be an arbitrary element and assume $x \\in A \\cap B$.',
      'By definition of intersection, $x \\in A$ and $x \\in B$.',
      'In particular, $x \\in A$. Hence $A \\cap B \\subseteq A$.'
    ]
  },
  {
    id: 'Thm 5.1b',
    section: 5,
    kind: 'theorem',
    title: 'Right Intersection Inclusion',
    note: 'Part 2 of multi-part Theorem 5.1',
    statement: 'For any sets $A$ and $B$, $A \\cap B \\subseteq B$.',
    proofStyle: 'incremental',
    steps: [
      'Let $x$ be an arbitrary element and assume $x \\in A \\cap B$.',
      'By definition of intersection, $x \\in A$ and $x \\in B$.',
      'Extracting the second conjunct gives $x \\in B$. Hence $A \\cap B \\subseteq B$.'
    ]
  },
  {
    id: 'Thm 5.2',
    section: 5,
    kind: 'theorem',
    title: 'Universal Property of Intersection',
    statement: 'For any sets $A, B, C$, if $C \\subseteq A$ and $C \\subseteq B$, then $C \\subseteq A \\cap B$.',
    proofStyle: 'whole-paragraph',
    steps: [
      'Suppose $C \\subseteq A$ and $C \\subseteq B$, and let $x \\in C$. From $C \\subseteq A$ we deduce $x \\in A$, and from $C \\subseteq B$ we deduce $x \\in B$. Since $x$ belongs to both $A$ and $B$, we have $x \\in A \\cap B$. Therefore $C \\subseteq A \\cap B$.'
    ]
  },
  {
    id: 'Thm 5.3',
    section: 5,
    kind: 'theorem',
    title: 'Idempotence of Intersection',
    statement: 'For any set $A$, $A \\cap A = A$.',
    proofStyle: 'concise-lemma',
    steps: [
      'We show mutual inclusion. On the one hand, $A \\cap A \\subseteq A$ by Theorem 5.1 (left intersection inclusion). On the other hand, since $A \\subseteq A$ by reflexivity (Theorem 3.1), the universal property of intersection (Theorem 5.2) gives $A \\subseteq A \\cap A$. By extensionality, $A \\cap A = A$.'
    ]
  },
  {
    id: 'Thm 5.4',
    section: 5,
    kind: 'theorem',
    title: 'Monotonicity of Intersection',
    statement: 'For any sets $A, B, C, D$, if $A \\subseteq C$ and $B \\subseteq D$, then $A \\cap B \\subseteq C \\cap D$.',
    proofStyle: 'incremental',
    steps: [
      'Assume $A \\subseteq C$ and $B \\subseteq D$.',
      'Let $x$ be an arbitrary element with $x \\in A \\cap B$.',
      'Then $x \\in A$ and $x \\in B$.',
      'From $x \\in A$ and $A \\subseteq C$, we get $x \\in C$.',
      'From $x \\in B$ and $B \\subseteq D$, we get $x \\in D$.',
      'Combining these, $x \\in C \\cap D$, so $A \\cap B \\subseteq C \\cap D$.'
    ]
  },

  // ===================== SECTION 6 =====================
  {
    id: 'Sec6-Prose',
    section: 6,
    kind: 'note',
    title: 'Section 6: Properties of Unions',
    statement:
      'Section 6: Properties of Unions. Dually to intersection, the union $A \\cup B$ is the smallest set containing both $A$ and $B$. Because membership in a union is a disjunction, proofs involving $A \\cup B$ on the left of an inclusion naturally proceed by case analysis.'
  },
  {
    id: 'Thm 6.1a',
    section: 6,
    kind: 'theorem',
    title: 'Left Union Inclusion',
    note: 'Part 1 of multi-part Theorem 6.1',
    statement: 'For any sets $A$ and $B$, $A \\subseteq A \\cup B$.',
    proofStyle: 'concise-paragraph',
    steps: [
      'Let $x \\in A$; then $x \\in A \\lor x \\in B$, so $x \\in A \\cup B$.'
    ]
  },
  {
    id: 'Thm 6.1b',
    section: 6,
    kind: 'theorem',
    title: 'Right Union Inclusion',
    note: 'Part 2 of multi-part Theorem 6.1',
    statement: 'For any sets $A$ and $B$, $B \\subseteq A \\cup B$.',
    proofStyle: 'concise-paragraph',
    steps: [
      'Let $x \\in B$; then $x \\in A \\lor x \\in B$, so $x \\in A \\cup B$.'
    ]
  },
  {
    id: 'Thm 6.2',
    section: 6,
    kind: 'theorem',
    title: 'Universal Property of Union',
    statement: 'For any sets $A, B, C$, if $A \\subseteq C$ and $B \\subseteq C$, then $A \\cup B \\subseteq C$.',
    proofStyle: 'branch-case',
    steps: [
      'Assume $A \\subseteq C$ and $B \\subseteq C$. Let $x \\in A \\cup B$. By definition of union, either $x \\in A$ or $x \\in B$.',
      'Case 1: $x \\in A$. Since $A \\subseteq C$, it follows that $x \\in C$.',
      { switchGap: true, text: 'Case 2: $x \\in B$. Since $B \\subseteq C$, it follows that $x \\in C$.' }
    ]
  },
  {
    id: 'Thm 6.3',
    section: 6,
    kind: 'theorem',
    title: 'Idempotence of Union',
    statement: 'For any set $A$, $A \\cup A = A$.',
    proofStyle: 'concise-lemma',
    steps: [
      'By extensionality, it suffices to show $A \\cup A \\subseteq A$ and $A \\subseteq A \\cup A$. Since $A \\subseteq A$ (Theorem 3.1), the universal property of union (Theorem 6.2) gives $A \\cup A \\subseteq A$. The reverse inclusion $A \\subseteq A \\cup A$ is immediate from Theorem 6.1.'
    ]
  },
  {
    id: 'Thm 6.4',
    section: 6,
    kind: 'theorem',
    title: 'Monotonicity of Union',
    statement: 'For any sets $A, B, C, D$, if $A \\subseteq C$ and $B \\subseteq D$, then $A \\cup B \\subseteq C \\cup D$.',
    proofStyle: 'branch-case',
    steps: [
      'Assume $A \\subseteq C$ and $B \\subseteq D$, and take an arbitrary element $x \\in A \\cup B$.',
      'If $x \\in A$, then $x \\in C$ because $A \\subseteq C$, hence $x \\in C \\cup D$.',
      { switchGap: true, text: 'If $x \\in B$, then $x \\in D$ because $B \\subseteq D$, hence $x \\in C \\cup D$.' }
    ]
  },

  // ===================== SECTION 7 =====================
  {
    id: 'Sec7-Prose',
    section: 7,
    kind: 'note',
    title: 'Section 7: Commutativity and Associativity',
    statement:
      'Section 7: Commutativity and Associativity. Both intersection and union are commutative and associative. We illustrate a mix of lemma-based proofs and direct element-chasing proofs.'
  },
  {
    id: 'Thm 7.1',
    section: 7,
    kind: 'theorem',
    title: 'Commutativity of Intersection',
    statement: 'For any sets $A$ and $B$, $A \\cap B = B \\cap A$.',
    proofStyle: 'concise-lemma',
    steps: [
      'First observe that for any sets $X$ and $Y$, we have $X \\cap Y \\subseteq Y$ and $X \\cap Y \\subseteq X$ by Theorem 5.1, so $X \\cap Y \\subseteq Y \\cap X$ by Theorem 5.2. Applying this observation once to $(A, B)$ gives $A \\cap B \\subseteq B \\cap A$, and applying it to $(B, A)$ gives $B \\cap A \\subseteq A \\cap B$. By extensionality, $A \\cap B = B \\cap A$.'
    ]
  },
  {
    id: 'Thm 7.2',
    section: 7,
    kind: 'theorem',
    title: 'Commutativity of Union',
    statement: 'For any sets $A$ and $B$, $A \\cup B = B \\cup A$.',
    proofStyle: 'whole-paragraph',
    steps: [
      'By extensionality, it suffices to show $A \\cup B \\subseteq B \\cup A$ and $B \\cup A \\subseteq A \\cup B$. For the first inclusion, we have $A \\subseteq B \\cup A$ (right union inclusion) and $B \\subseteq B \\cup A$ (left union inclusion), so the universal property of union yields $A \\cup B \\subseteq B \\cup A$. Symmetrically, $B \\subseteq A \\cup B$ and $A \\subseteq A \\cup B$ yield $B \\cup A \\subseteq A \\cup B$. Therefore $A \\cup B = B \\cup A$.'
    ]
  },
  {
    id: 'Thm 7.3',
    section: 7,
    kind: 'theorem',
    title: 'Associativity of Intersection',
    statement: 'For any sets $A, B, C$, $(A \\cap B) \\cap C = A \\cap (B \\cap C)$.',
    proofStyle: 'incremental',
    steps: [
      'We prove equality by mutual inclusion.',
      'Let $x \\in (A \\cap B) \\cap C$.',
      'Then $x \\in A \\cap B$ and $x \\in C$.',
      'From $x \\in A \\cap B$, we have $x \\in A$ and $x \\in B$.',
      'Combining $x \\in B$ and $x \\in C$ gives $x \\in B \\cap C$.',
      'Combining $x \\in A$ and $x \\in B \\cap C$ gives $x \\in A \\cap (B \\cap C)$.',
      { switchGap: true, text: 'Let $x \\in A \\cap (B \\cap C)$.' },
      'Then $x \\in A$ and $x \\in B \\cap C$, so $x \\in B$ and $x \\in C$.',
      'Combining $x \\in A$ and $x \\in B$ gives $x \\in A \\cap B$.',
      'Together with $x \\in C$, this yields $x \\in (A \\cap B) \\cap C$.'
    ]
  },
  {
    id: 'Thm 7.4',
    section: 7,
    kind: 'theorem',
    title: 'Associativity of Union',
    statement: 'For any sets $A, B, C$, $(A \\cup B) \\cup C = A \\cup (B \\cup C)$.',
    proofStyle: 'branch-case',
    steps: [
      'We establish both inclusions.',
      'Let $x \\in (A \\cup B) \\cup C$. Then either $x \\in A \\cup B$ or $x \\in C$.',
      'If $x \\in A \\cup B$, then either $x \\in A$ (so $x \\in A \\cup (B \\cup C)$) or $x \\in B$ (so $x \\in B \\cup C$, hence $x \\in A \\cup (B \\cup C)$).',
      'If $x \\in C$, then $x \\in B \\cup C$, hence $x \\in A \\cup (B \\cup C)$.',
      { switchGap: true, text: 'Let $x \\in A \\cup (B \\cup C)$. Then either $x \\in A$ or $x \\in B \\cup C$.' },
      'If $x \\in A$, then $x \\in A \\cup B$, hence $x \\in (A \\cup B) \\cup C$.',
      'If $x \\in B \\cup C$, then either $x \\in B$ (so $x \\in A \\cup B$, hence $x \\in (A \\cup B) \\cup C$) or $x \\in C$ (so $x \\in (A \\cup B) \\cup C$).'
    ]
  },

  // ===================== SECTION 8 =====================
  {
    id: 'Sec8-Prose',
    section: 8,
    kind: 'note',
    title: 'Section 8: Absorption Laws',
    statement:
      'Section 8: Absorption Laws. The absorption laws express how union and intersection interact when applied successively with a shared set $A$.'
  },
  {
    id: 'Thm 8.1',
    section: 8,
    kind: 'theorem',
    title: 'Intersection Absorption',
    statement: 'For any sets $A$ and $B$, $A \\cap (A \\cup B) = A$.',
    proofStyle: 'concise-lemma',
    steps: [
      'By extensionality, we prove two inclusions. First, $A \\cap (A \\cup B) \\subseteq A$ holds immediately by left intersection inclusion (Theorem 5.1). Second, we have $A \\subseteq A$ (Theorem 3.1) and $A \\subseteq A \\cup B$ (Theorem 6.1), so by the universal property of intersection (Theorem 5.2), $A \\subseteq A \\cap (A \\cup B)$. Hence $A \\cap (A \\cup B) = A$.'
    ]
  },
  {
    id: 'Thm 8.2',
    section: 8,
    kind: 'theorem',
    title: 'Union Absorption',
    statement: 'For any sets $A$ and $B$, $A \\cup (A \\cap B) = A$.',
    proofStyle: 'whole-paragraph',
    steps: [
      'We show mutual inclusion. To see that $A \\cup (A \\cap B) \\subseteq A$, note that $A \\subseteq A$ by reflexivity and $A \\cap B \\subseteq A$ by left intersection inclusion, so the universal property of union yields $A \\cup (A \\cap B) \\subseteq A$. Conversely, $A \\subseteq A \\cup (A \\cap B)$ holds by left union inclusion. Therefore $A \\cup (A \\cap B) = A$.'
    ]
  },

  // ===================== SECTION 9 =====================
  {
    id: 'Sec9-Prose',
    section: 9,
    kind: 'note',
    title: 'Section 9: Distributive Laws',
    statement:
      'Section 9: Distributive Laws. Intersection distributes over union, and remarkably union also distributes over intersection.'
  },
  {
    id: 'Thm 9.1',
    section: 9,
    kind: 'theorem',
    title: 'Intersection Distributes over Union',
    statement: 'For any sets $A, B, C$, $A \\cap (B \\cup C) = (A \\cap B) \\cup (A \\cap C)$.',
    proofStyle: 'branch-case',
    steps: [
      'We prove both inclusions by element-chasing.',
      'Let $x \\in A \\cap (B \\cup C)$. Then $x \\in A$ and $x \\in B \\cup C$. We split into two cases according to $x \\in B \\cup C$:',
      'Case 1: $x \\in B$. Together with $x \\in A$, this gives $x \\in A \\cap B$, and hence $x \\in (A \\cap B) \\cup (A \\cap C)$.',
      { switchGap: true, text: 'Case 2: $x \\in C$. Together with $x \\in A$, this gives $x \\in A \\cap C$, and hence $x \\in (A \\cap B) \\cup (A \\cap C)$.' },
      { switchGap: true, text: 'Let $x \\in (A \\cap B) \\cup (A \\cap C)$. Again we consider two cases:' },
      'Case 1: $x \\in A \\cap B$. Then $x \\in A$ and $x \\in B$. Since $x \\in B$, we have $x \\in B \\cup C$, and combining with $x \\in A$ gives $x \\in A \\cap (B \\cup C)$.',
      { switchGap: true, text: 'Case 2: $x \\in A \\cap C$. Then $x \\in A$ and $x \\in C$. Since $x \\in C$, we have $x \\in B \\cup C$, and combining with $x \\in A$ gives $x \\in A \\cap (B \\cup C)$.' }
    ]
  },
  {
    id: 'Thm 9.2',
    section: 9,
    kind: 'theorem',
    title: 'Union Distributes over Intersection',
    statement: 'For any sets $A, B, C$, $A \\cup (B \\cap C) = (A \\cup B) \\cap (A \\cup C)$.',
    proofStyle: 'branch-case',
    steps: [
      'We establish mutual inclusion.',
      'Let $x \\in A \\cup (B \\cap C)$.',
      'If $x \\in A$, then $x \\in A \\cup B$ and $x \\in A \\cup C$, so $x \\in (A \\cup B) \\cap (A \\cup C)$.',
      { switchGap: true, text: 'If $x \\in B \\cap C$, then $x \\in B$ (giving $x \\in A \\cup B$) and $x \\in C$ (giving $x \\in A \\cup C$), so again $x \\in (A \\cup B) \\cap (A \\cup C)$.' },
      { switchGap: true, text: 'Let $x \\in (A \\cup B) \\cap (A \\cup C)$. Then $x \\in A \\cup B$ and $x \\in A \\cup C$.' },
      'If $x \\in A$, then immediately $x \\in A \\cup (B \\cap C)$.',
      'Otherwise, from $x \\in A \\cup B$ we have $x \\in B$. Now consider $x \\in A \\cup C$:',
      'If $x \\in A$, then $x \\in A \\cup (B \\cap C)$.',
      'If $x \\in C$, then we have both $x \\in B$ and $x \\in C$, so $x \\in B \\cap C$, and hence $x \\in A \\cup (B \\cap C)$.'
    ]
  },

  // ===================== SECTION 10 =====================
  {
    id: 'Sec10-Prose',
    section: 10,
    kind: 'note',
    title: 'Section 10: Characterizations of Inclusion and Applications',
    statement:
      'Section 10: Characterizations of Inclusion and Applications. We now combine the tools developed in Sections 2 to 9 to prove algebraic characterizations of set inclusion and results connecting disjointness, set difference, and the empty set.'
  },
  {
    id: 'Thm 10.1',
    section: 10,
    kind: 'theorem',
    title: 'Intersection Characterization of Inclusion',
    statement: 'For any sets $A$ and $B$, $A \\subseteq B \\iff A \\cap B = A$.',
    proofStyle: 'branch-case',
    steps: [
      'Suppose $A \\subseteq B$. To prove $A \\cap B = A$, we show mutual inclusion. By Theorem 5.1, $A \\cap B \\subseteq A$. Conversely, since $A \\subseteq A$ (Theorem 3.1) and $A \\subseteq B$ (by hypothesis), Theorem 5.2 yields $A \\subseteq A \\cap B$. Thus $A \\cap B = A$.',
      { switchGap: true, text: 'Suppose $A \\cap B = A$. We know $A \\cap B \\subseteq B$ by Theorem 5.1 (right intersection inclusion). Substituting $A$ for $A \\cap B$ gives $A \\subseteq B$.' }
    ]
  },
  {
    id: 'Thm 10.2',
    section: 10,
    kind: 'theorem',
    title: 'Union Characterization of Inclusion',
    statement: 'For any sets $A$ and $B$, $A \\subseteq B \\iff A \\cup B = B$.',
    proofStyle: 'branch-case',
    steps: [
      'Assume $A \\subseteq B$. Since also $B \\subseteq B$ (Theorem 3.1), the universal property of union (Theorem 6.2) gives $A \\cup B \\subseteq B$. Meanwhile, $B \\subseteq A \\cup B$ by Theorem 6.1. By extensionality, $A \\cup B = B$.',
      { switchGap: true, text: 'Assume $A \\cup B = B$. By Theorem 6.1, $A \\subseteq A \\cup B$. Rewriting $A \\cup B$ as $B$ yields $A \\subseteq B$.' }
    ]
  },
  {
    id: 'Thm 10.3',
    section: 10,
    kind: 'theorem',
    title: 'Disjointness Characterized by Empty Intersection',
    statement: 'For any sets $A$ and $B$, $A$ and $B$ are disjoint if and only if $A \\cap B = \\emptyset$.',
    proofStyle: 'whole-paragraph',
    steps: [
      'Suppose first that $A$ and $B$ are disjoint. By Proposition 4.3, to show $A \\cap B = \\emptyset$ it suffices to show $A \\cap B \\subseteq \\emptyset$. Take any $x \\in A \\cap B$; then $x \\in A$ and $x \\in B$, which contradicts the disjointness of $A$ and $B$, hence $x \\in \\emptyset$. Conversely, suppose $A \\cap B = \\emptyset$, and let $x$ satisfy $x \\in A$ and $x \\in B$. Then $x \\in A \\cap B$, so by our hypothesis $x \\in \\emptyset$, yielding $\\mathrm{False}$. Therefore $A$ and $B$ are disjoint.'
    ]
  },
  {
    id: 'Thm 10.4a',
    section: 10,
    kind: 'theorem',
    title: 'Set Difference Disjointness',
    note: 'Part 1 of multi-part Theorem 10.4',
    statement: 'For any sets $A$ and $B$, $A \\setminus B$ and $B$ are disjoint.',
    proofStyle: 'incremental',
    steps: [
      'Let $x$ be an arbitrary element and suppose $x \\in A \\setminus B$ and $x \\in B$.',
      'By definition of set difference, $x \\in A \\setminus B$ implies $x \\notin B$.',
      'Combining $x \\notin B$ with $x \\in B$ yields a contradiction.',
      'Hence $A \\setminus B$ and $B$ are disjoint.'
    ]
  },
  {
    id: 'Thm 10.4b',
    section: 10,
    kind: 'theorem',
    title: 'Set Difference Empty When Subset',
    note: 'Part 2 of multi-part Theorem 10.4',
    statement: 'For any sets $A$ and $B$, if $A \\subseteq B$, then $A \\setminus B = \\emptyset$.',
    proofStyle: 'incremental',
    steps: [
      'Assume $A \\subseteq B$.',
      'By Proposition 4.3, it suffices to show $A \\setminus B \\subseteq \\emptyset$.',
      'Let $x \\in A \\setminus B$. Then $x \\in A$ and $x \\notin B$.',
      'Since $A \\subseteq B$ and $x \\in A$, we obtain $x \\in B$.',
      'This contradicts $x \\notin B$, giving $\\mathrm{False}$, i.e., $x \\in \\emptyset$.',
      'Therefore $A \\setminus B = \\emptyset$.'
    ]
  },
  {
    id: 'Thm 10.5',
    section: 10,
    kind: 'theorem',
    title: 'Hereditary Property of Disjointness',
    statement: "For any sets $A, B, A', B'$, if $A$ and $B$ are disjoint, $A' \\subseteq A$, and $B' \\subseteq B$, then $A'$ and $B'$ are disjoint.",
    proofStyle: 'concise-lemma',
    steps: [
      "By Theorem 10.3, disjointness of $A$ and $B$ means $A \\cap B = \\emptyset$, and it suffices to prove $A' \\cap B' = \\emptyset$, which by Proposition 4.3 reduces to $A' \\cap B' \\subseteq \\emptyset$. By monotonicity of intersection (Theorem 5.4), $A' \\subseteq A$ and $B' \\subseteq B$ imply $A' \\cap B' \\subseteq A \\cap B$. Since $A \\cap B = \\emptyset$, transitivity (or rewriting) gives $A' \\cap B' \\subseteq \\emptyset$, completing the proof."
    ]
  }
];

const LEAN_JARGON_PATTERNS = [
  /\bsorry\b/i,
  /\btactic\b/i,
  /\brcases\b/,
  /\brfl\b/,
  /\bSet\.ext\b/,
  /\bOr\.inl\b/,
  /\bOr\.inr\b/,
  /\bFalse\.elim\b/,
  /\bTrue\.intro\b/,
  /unknown identifier/i,
  /failed to synthesize/i,
  /application type mismatch/i,
  /unsolved goals/i,
  /expected token/i,
  /\bProp\b/,
  /\bType\b/,
  /⊢/
];

function detectLeanJargon(text) {
  if (!text) return [];
  const hits = [];
  for (const re of LEAN_JARGON_PATTERNS) {
    const m = text.match(re);
    if (m) hits.push(m[0]);
  }
  return [...new Set(hits)];
}

/**
 * Type a mixed English + $math$ string naturally into a MathTextInput surface.
 * Uses real keyboard input: types prose, presses `$` to open inline `<math-field>`,
 * types LaTeX, presses ArrowRight to exit `<math-field>`, and continues.
 */
async function typeRichMath(page, surface, text) {
  await surface.scrollIntoViewIfNeeded().catch(() => {});
  await surface.click();
  await page.waitForTimeout(60);
  const parts = text.split('$');
  for (let i = 0; i < parts.length; i++) {
    const part = parts[i];
    if (i % 2 === 0) {
      if (part) await page.keyboard.insertText(part);
    } else {
      await page.keyboard.type('$');
      await page.waitForTimeout(130);
      const mathInput = /\\[A-Za-z]+$/.test(part) ? part + ' ' : part;
      await page.keyboard.type(mathInput, { delay: 5 });
      await page.waitForTimeout(100);
      await page.keyboard.press('ArrowRight');
      await page.waitForTimeout(90);
    }
  }
}

async function clearSurface(page, surface) {
  if ((await surface.count()) === 0) return;
  await surface.scrollIntoViewIfNeeded().catch(() => {});
  await surface.click();
  await page.waitForTimeout(50);
  await page.keyboard.press('Control+a');
  await page.waitForTimeout(40);
  await page.keyboard.press('Backspace');
  await page.waitForTimeout(60);
}

async function getFeedbackText(page) {
  const el = page.locator('.diagnostics-body').first();
  if ((await el.count()) === 0) return '';
  return (await el.innerText().catch(() => '')).trim();
}

async function getContextText(page) {
  const el = page.locator('.context-pane').first();
  if ((await el.count()) === 0) return '';
  return (await el.innerText().catch(() => '')).trim();
}

async function openComposer(page, kind) {
  const kindLabel = kind === 'note' ? 'Passage' : kind[0].toUpperCase() + kind.slice(1);
  const addBtn = page.getByRole('button', { name: /\+ Add to document/i }).first();
  await addBtn.click();
  await page.waitForTimeout(140);
  const tab = page.locator('.composer-card .kind-tab', { hasText: new RegExp(`^${kindLabel}$`, 'i') }).first();
  if (await tab.count()) {
    await tab.click();
    await page.waitForTimeout(80);
  }
}

async function closeComposerIfOpen(page) {
  const closeBtn = page.locator('.composer-card .close-btn').first();
  if ((await closeBtn.count()) > 0 && (await closeBtn.isVisible().catch(() => false))) {
    await closeBtn.click();
    await page.waitForTimeout(100);
  }
}

async function waitComposerSettled(page, maxMs = 1800) {
  const start = Date.now();
  while (Date.now() - start < maxMs) {
    if ((await page.locator('.composer-card').count()) === 0) {
      await page.waitForTimeout(350);
      return;
    }
    await page.waitForTimeout(100);
  }
}

async function waitStepSettled(page, declCard, surface, maxMs = 1800) {
  const start = Date.now();
  while (Date.now() - start < maxMs) {
    const hasPerm = (await declCard.locator('.permission-bar').count()) > 0;
    if (hasPerm) {
      await page.waitForTimeout(120);
      return;
    }
    const curText = (await surface.locator('.seg-text, math-field').allInnerTexts().catch(() => [])).join('').trim();
    if (curText.length === 0) {
      await page.waitForTimeout(350);
      return;
    }
    await page.waitForTimeout(100);
  }
}

const browser = await chromium.launch({
  executablePath: '/usr/bin/chromium',
  headless: true,
  args: ['--no-sandbox', '--disable-setuid-sandbox']
});

const consoleErrors = [];
const pageErrors = [];
const results = [];
const uiObstacles = [];

try {
  const context = await browser.newContext({
    viewport: { width: 1440, height: 960 },
    acceptDownloads: true
  });
  const page = await context.newPage();
  page.on('console', (m) => { if (m.type() === 'error') consoleErrors.push(m.text()); });
  page.on('pageerror', (e) => pageErrors.push(e.message));
  page.on('dialog', async (d) => { await d.accept(); });

  await page.goto(BASE_URL, { waitUntil: 'networkidle' });
  await page.waitForTimeout(2200);

  // Verify relay connected
  const initFeedback = await getFeedbackText(page);
  if (/Disconnected/i.test(initFeedback)) {
    throw new Error(`Relay not connected on startup! Feedback: ${initFeedback}`);
  }

  // Switch strictly to English-only mode
  const englishBtn = page.getByRole('button', { name: /^English$/i }).first();
  await englishBtn.click();
  await page.waitForTimeout(300);

  // Create a fresh document
  await page.getByRole('button', { name: /New document/i }).click();
  await page.waitForTimeout(1500);

  for (const item of CHAPTER_ITEMS) {
    const t0 = Date.now();
    const blockSelector = item.kind === 'note' ? '.prose-block, article.decl-block' : 'article.decl-block';
    const countBefore = await page.locator(blockSelector).count();

    console.log(`\n>>> [${item.id}] (${item.kind}) ${item.title}`);

    await openComposer(page, item.kind);

    if (item.kind !== 'note' && item.title) {
      const titleInput = page.locator('.composer-card input[type="text"]').first();
      if (await titleInput.count()) {
        await titleInput.fill(item.title);
      }
    }

    const composerSurface = page.locator('.composer-card .rich-math-surface').first();
    await typeRichMath(page, composerSurface, item.statement);
    await page.waitForTimeout(100);

    const expectedSlug = item.title
      .toLowerCase()
      .replace(/[^a-z0-9]+/g, '_')
      .replace(/^_+|_+$/g, '');

    const submitBtn = page.locator('.composer-card button[type="submit"]').first();
    await submitBtn.click();
    await waitComposerSettled(page, 3000);

    // Wait up to 6s for the newly created declaration card (by slug) or passage count increase to appear after Lean elaboration
    let targetCard = null;
    if (item.kind === 'note') {
      const waitStart = Date.now();
      while (Date.now() - waitStart < 5000) {
        if ((await page.locator(blockSelector).count()) > countBefore) break;
        await page.waitForTimeout(150);
      }
    } else {
      const waitStart = Date.now();
      while (Date.now() - waitStart < 6000) {
        const candidate = page.locator('article.decl-block').filter({
          has: page.locator('.decl-name', { hasText: new RegExp('^' + expectedSlug + '\x24') })
        }).first();
        if ((await candidate.count()) > 0) {
          targetCard = candidate;
          break;
        }
        await page.waitForTimeout(150);
      }
    }
    const composerStillOpen = (await page.locator('.composer-card').count()) > 0;
    const countAfter = await page.locator(blockSelector).count();
    const declCreated = item.kind === 'note' ? countAfter > countBefore : targetCard !== null;
    const feedbackAfterCreate = await getFeedbackText(page);
    const statementDurationMs = Date.now() - t0;

    if (composerStillOpen) {
      await closeComposerIfOpen(page);
    }

    const entry = {
      id: item.id,
      section: item.section,
      kind: item.kind,
      title: item.title,
      note: item.note || null,
      proofStyle: item.proofStyle || null,
      originalStatement: item.statement,
      composerClosed: !composerStillOpen,
      declCreated,
      declName: null,
      renderedStatement: null,
      statementFeedback: feedbackAfterCreate,
      statementDurationMs,
      proofSteps: [],
      finalStatus: item.kind === 'note' ? (declCreated ? 'created' : 'failed') : 'not_created',
      finalBadge: null,
      renderedProof: null,
      leanJargonLeaks: [],
      clarificationCount: 0
    };

    if (item.kind === 'note') {
      entry.leanJargonLeaks = detectLeanJargon(feedbackAfterCreate);
      console.log(`    Passage created=${declCreated} (${statementDurationMs}ms)`);
      results.push(entry);
    } else if (!declCreated) {
      entry.leanJargonLeaks = detectLeanJargon(feedbackAfterCreate);
      console.log(`    [FAIL] Declaration NOT created! composerStillOpen=${composerStillOpen} feedback=${feedbackAfterCreate.slice(0, 140)}`);
      results.push(entry);
    } else {
      const declCard = targetCard;
      await declCard.scrollIntoViewIfNeeded().catch(() => {});
      entry.declName = (await declCard.locator('.decl-name').first().innerText().catch(() => '')).trim();
      entry.renderedStatement = (await declCard.locator('.decl-statement').first().innerText().catch(() => '')).trim();
      entry.finalBadge = (await declCard.locator('.verify-badge').first().innerText().catch(() => '')).trim();

      console.log(`    Created: declName="${entry.declName}" badge="${entry.finalBadge}" stmt="${entry.renderedStatement.slice(0, 100)}" (${statementDurationMs}ms)`);

      if (item.kind === 'definition') {
        const cardText = await declCard.innerText().catch(() => '');
        const hasErrorInFeedback = /error|failed|unknown|unexpected|mismatch|could not/i.test(feedbackAfterCreate);
        entry.finalStatus = hasErrorInFeedback ? 'error' : 'created';
        entry.leanJargonLeaks = detectLeanJargon(cardText + '\n' + feedbackAfterCreate);
        results.push(entry);
      } else if (entry.finalBadge === 'Concept') {
        entry.finalStatus = 'error';
        entry.degradedToConcept = true;
        entry.leanJargonLeaks = detectLeanJargon((await declCard.innerText().catch(() => '')) + '\n' + feedbackAfterCreate);
        console.log('    [FAIL] Theorem syntax error — degraded to Concept (distill_citation only), no proof editor available');
        results.push(entry);
      } else {
        const rawSteps = item.steps || [];
        for (let si = 0; si < rawSteps.length; si++) {
          const raw = rawSteps[si];
          const stepObj = typeof raw === 'string' ? { text: raw, switchGap: false } : raw;
          const st0 = Date.now();

          const curBadge = (await declCard.locator('.verify-badge').first().innerText().catch(() => '')).trim();
          if (curBadge === 'Verified') {
            entry.proofSteps.push({
              stepIndex: si + 1,
              inputText: stepObj.text,
              skippedAlreadyVerified: true,
              accepted: true,
              badgeAfter: curBadge,
              durationMs: 0
            });
            continue;
          }

          if (stepObj.switchGap) {
            const gapEl = declCard.getByText('It remains to show').first();
            if ((await gapEl.count()) > 0 && (await gapEl.isVisible().catch(() => false))) {
              await gapEl.click();
              await page.waitForTimeout(150);
            }
          }

          const editProofBtn = declCard.getByRole('button', { name: /Edit proof/i }).first();
          if ((await editProofBtn.count()) > 0 && (await declCard.locator('.inline-leaf-author .rich-math-surface').count()) === 0) {
            await editProofBtn.click();
            await page.waitForTimeout(150);
          }

          const contextBefore = await getContextText(page);
          const surface = declCard.locator('.inline-leaf-author .rich-math-surface').first();
          if ((await surface.count()) === 0) {
            uiObstacles.push({ itemId: item.id, step: si + 1, issue: 'Proof step input surface not visible even after clicking Edit proof' });
            entry.proofSteps.push({
              stepIndex: si + 1,
              inputText: stepObj.text,
              accepted: false,
              error: 'Proof input surface not visible',
              durationMs: Date.now() - st0
            });
            break;
          }

          const stepCountBefore = await declCard.locator('.step-root li').count();
          await clearSurface(page, surface);
          await typeRichMath(page, surface, stepObj.text);
          await page.waitForTimeout(80);
          await page.keyboard.press('Enter');
          await waitStepSettled(page, declCard, surface, 1600);

          const permBar = declCard.locator('.permission-bar').first();
          let permissionPrompt = null;
          let permissionCandidates = [];
          if ((await permBar.count()) > 0 && (await permBar.isVisible().catch(() => false))) {
            permissionPrompt = (await permBar.locator('.permission-msg').first().innerText().catch(() => '')).trim();
            permissionCandidates = await permBar.locator('.perm-btn').allInnerTexts().catch(() => []);
            entry.clarificationCount++;
            const dismissBtn = permBar.locator('.perm-dismiss').first();
            if (await dismissBtn.count()) {
              await dismissBtn.click();
              await page.waitForTimeout(100);
            }
          }

          const feedbackAfter = await getFeedbackText(page);
          const contextAfter = await getContextText(page);
          const badgeAfter = (await declCard.locator('.verify-badge').first().innerText().catch(() => '')).trim();
          const stepCountAfter = await declCard.locator('.step-root li').count();
          const remainingInput = (await surface.locator('.seg-text, math-field').allInnerTexts().catch(() => [])).join('').trim();
          const accepted = !permissionPrompt && (badgeAfter === 'Verified' || stepCountAfter > stepCountBefore || remainingInput.length === 0);
          const stepDurationMs = Date.now() - st0;

          entry.proofSteps.push({
            stepIndex: si + 1,
            inputText: stepObj.text,
            switchGap: !!stepObj.switchGap,
            contextBefore: contextBefore.slice(0, 260),
            accepted,
            permissionPrompt,
            permissionCandidates,
            feedbackAfter: feedbackAfter.slice(0, 400),
            contextAfter: contextAfter.slice(0, 260),
            badgeAfter,
            durationMs: stepDurationMs
          });

          console.log(
            `    Step ${si + 1}/${rawSteps.length}: accepted=${accepted} badge=${badgeAfter} (${stepDurationMs}ms)` +
              (permissionPrompt ? ` | PROMPT: ${permissionPrompt.slice(0, 120)}` : '')
          );
        }

        entry.finalBadge = (await declCard.locator('.verify-badge').first().innerText().catch(() => '')).trim();
        entry.renderedProof = (await declCard.locator('.step-root').first().innerText().catch(() => '')).trim();
        const cardFullText = await declCard.innerText().catch(() => '');
        const latestFeedback = await getFeedbackText(page);
        entry.leanJargonLeaks = detectLeanJargon(
          cardFullText + '\n' + latestFeedback + '\n' + entry.proofSteps.map((s) => s.permissionPrompt || '').join('\n')
        );

        if (entry.finalBadge === 'Verified') {
          entry.finalStatus = 'verified';
        } else if (/error/i.test(entry.finalBadge)) {
          entry.finalStatus = 'error';
        } else {
          entry.finalStatus = 'incomplete';
        }

        results.push(entry);
      }
    }

    // Milestone screenshots at end of Sections 2, 4, 6, 8, 10 (always taken!)
    if (item.id === 'Prop 2.4') {
      await page.screenshot({ path: path.join(OUT_DIR, 'textbook_01_sec1_2_defs.png'), fullPage: true });
    } else if (item.id === 'Prop 4.3') {
      await page.screenshot({ path: path.join(OUT_DIR, 'textbook_02_sec3_4_order_eq.png'), fullPage: true });
    } else if (item.id === 'Thm 6.4') {
      await page.screenshot({ path: path.join(OUT_DIR, 'textbook_03_sec5_6_inter_union.png'), fullPage: true });
    } else if (item.id === 'Thm 8.2') {
      await page.screenshot({ path: path.join(OUT_DIR, 'textbook_04_sec7_8_alg_absorb.png'), fullPage: true });
    } else if (item.id === 'Thm 10.5') {
      await page.screenshot({ path: path.join(OUT_DIR, 'textbook_05_sec9_10_distrib_apps.png'), fullPage: true });
    }
  }

  // Final full-page screenshot in English-only mode
  await page.screenshot({ path: path.join(OUT_DIR, 'textbook_06_final_full_doc.png'), fullPage: true });

  // Export .lean ONLY AFTER completing the English-only workflow
  const [download] = await Promise.all([
    page.waitForEvent('download', { timeout: 10000 }).catch(() => null),
    page.getByRole('button', { name: /Export \.lean/i }).click()
  ]);

  const exportedPath = path.join(OUT_DIR, 'textbook_chapter_exported.lean');
  let leanSource = '';
  let exportMethod = 'download';
  if (download) {
    await download.saveAs(exportedPath);
    leanSource = fs.readFileSync(exportedPath, 'utf8');
  } else {
    exportMethod = 'localStorage_fallback_enterprise_download_block';
    leanSource = await page.evaluate(() => localStorage.getItem('distill.sandbox.doc.v1') || '');
    fs.writeFileSync(exportedPath, leanSource, 'utf8');
  }

  // Independently verify exported .lean with lake env lean
  let leanExitCode = -1;
  let leanOutput = '';
  const sorryCount = (leanSource.match(/\bsorry\b/g) || []).length;
  const admitCount = (leanSource.match(/\badmit\b/g) || []).length;
  const axiomCount = (leanSource.match(/^\s*axiom\b/gm) || []).length;

  if (leanSource.trim().length > 0) {
    try {
      leanOutput = execSync(
        `export PATH="$HOME/.elan/bin:$PATH" && cd /home/spark/distill-bidirectional/lean && lake env lean "${exportedPath}"`,
        { encoding: 'utf8', stdio: ['pipe', 'pipe', 'pipe'] }
      );
      leanExitCode = 0;
    } catch (err) {
      leanExitCode = err.status ?? 1;
      leanOutput = ((err.stdout || '') + '\n' + (err.stderr || '')).trim();
    }
  }

  const defs = results.filter((r) => r.kind === 'definition');
  const thms = results.filter((r) => r.kind === 'theorem' || r.kind === 'lemma');
  const passages = results.filter((r) => r.kind === 'note');

  const summary = {
    timestamp: new Date().toISOString(),
    corpus: 'docs/bidirectional/corpus/textbook_chapter.md',
    mode: 'english-only',
    counts: {
      passagesTotal: passages.length,
      passagesCreated: passages.filter((p) => p.declCreated).length,
      definitionsTotal: defs.length,
      definitionsCreated: defs.filter((d) => d.declCreated).length,
      definitionsWithoutErrors: defs.filter((d) => d.finalStatus === 'created').length,
      theoremsTotal: thms.length,
      theoremsStatementCreated: thms.filter((t) => t.declCreated).length,
      theoremsVerified: thms.filter((t) => t.finalStatus === 'verified').length,
      theoremsIncomplete: thms.filter((t) => t.finalStatus === 'incomplete').length,
      theoremsError: thms.filter((t) => t.finalStatus === 'error').length,
      theoremsNotCreated: thms.filter((t) => t.finalStatus === 'not_created').length,
      totalClarificationPrompts: results.reduce((acc, r) => acc + r.clarificationCount, 0),
      itemsWithLeanJargonLeaks: results.filter((r) => r.leanJargonLeaks.length > 0).length
    },
    export: {
      exportedPath,
      exportMethod,
      charLength: leanSource.length,
      lineCount: leanSource.split('\n').length,
      sorryCount,
      admitCount,
      axiomCount,
      lakeEnvLeanExitCode: leanExitCode,
      lakeEnvLeanOutput: leanOutput
    },
    consoleErrors,
    pageErrors,
    uiObstacles,
    results
  };

  fs.writeFileSync(path.join(OUT_DIR, 'textbook_baseline_report.json'), JSON.stringify(summary, null, 2));

  console.log('\n================ TEXTBOOK CHAPTER E2E SUMMARY ================');
  console.log(JSON.stringify(summary.counts, null, 2));
  console.log(`Exported Lean: ${leanSource.length} chars, ${sorryCount} sorry, lake env lean exit=${leanExitCode}`);
  console.log(`Console errors: ${consoleErrors.length}, Page errors: ${pageErrors.length}`);
} finally {
  await browser.close();
}
