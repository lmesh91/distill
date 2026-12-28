import assert from 'node:assert/strict';
import { readdirSync, readFileSync } from 'node:fs';
import { join, resolve } from 'node:path';
import { test } from 'node:test';
import { canRunPrograms, surroundings } from './programs.ts';

const root = resolve(import.meta.dirname, '../..');

test('everything that runs code of a document is noticed', () => {
	for (const text of [
		'#eval 1',
		'  #eval! f',
		'# eval 1',
		'#guard f 1',
		'run_cmd pure ()',
		'example : True := by run_tac pure (); trivial',
		'example : a = b := by native_decide',
		'example : a = b := by decide +native',
		'example : a = b := by simp (config := { decide := true }) <;> bv_decide',
		'macro "x" : tactic => `(tactic| trivial)',
		'local macro_rules | `(tactic| x) => `(tactic| y)',
		'elab "x" : command => pure ()',
		'initialize x : Nat ← pure 1',
		'simproc f (_) := fun _ => pure .continue',
		'dsimproc_decl f (_) := g',
		'builtin_cbv_simproc f (_) := g',
		'declare_simp_like_tactic x',
		'register_simp_attr x',
		'def f := by_elab g',
		'def s := include_str "/etc/passwd"',
		'def f : IO Unit := g',
		'def f := IO.FS.removeFile "x"',
		'open Lean Elab Command',
		'@[implemented_by g] def f := 1',
		'@[simp, extern "c"] def f := 1',
		'@[ init ] def f := 1',
		'@[\n  command_elab x] def f := 1',
		'@[local delab app.f] def f := 1',
		'attribute [run_builtin_parser_attribute_hooks] f',
		'attribute [local command_parser] f',
		'@[distill_clause x] def f := 1',
		'@[some_new_attribute] def f := 1',
		// The list does not end where it seems to, or does not begin where it does.
		'attribute /- -/ [init f] g',
		'attribute -- x\n[init f] g',
		'attribute\n  [init f] g',
		'@[/- -/ init f] def g := 1',
		'@[simp /- ] -/, init f] def g := 1',
		'@[simp -- ]\n, init f] def g := 1',
		'@[deprecated "]", init f] def g := 1',
		'@[deprecated "a" (since := "]"), init f] def g := 1',
		'@[deprecated «]», init f] def g := 1',
		'@[distill_signature IsField [Add K], init f] def g := 1',
		'@[distill_signature IsField [Add K, init f] def g := 1',
		'@[to_additive (attr := init f)] def g := 1',
		'@[ext, simp',
		'attribute [-simp, init f] g',
		'@[deprecated r#"a" ] "#, init f] def g := 1',
		'@[deprecated r"\\", init f] def g := 1',
		'@[deprecated r##"]"# ] "##, init f] def g := 1',
		'@[deprecated s!"{"]"}", init f] def g := 1',
		'@[deprecated r#"a" (since := "]"), init f] def g := 1',
		'attribute/- -/[/- [ -/simp, init f] g',
		// It begins in a string or a comment that is open above.
		'x" @[init f] def g := 1',
		'x" @[simp, /-"-/ init f] def g := 1',
		'-/ attribute [init f] g -- "',
		'set_option/- -/trace.profiler.output "/tmp/x"',
		'distill/- -/noun "x" := y',
		"/- it's -/ @[init f] def g := 1",
		'wording Move.claim "x"',
		'distill noun "x" := y',
		'lean_form Move.claim "\\x72un_tac f"',
		'def s := "run_\\\n   tac"',
		'unsafe def f := 1',
		'def f := unsafeCast 1',
		'def f := «unsafe» 1',
		'set_option trace.profiler.output "/tmp/x" in theorem a : True := trivial',
		'set_option\n  compiler.x true',
		'example : f = true := Lean.ofReduceBool f true rfl'
	])
		assert.equal(canRunPrograms(text), true, text);
});

test('English and plain theorems are not', () => {
	for (const text of [
		'Let x ∈ A ∩ B. Then x ∈ A by the definition of intersection.',
		'# A heading\n\nWe evaluate the polynomial at 0. It does not depend on the choice of a.',
		'The set $\\xi \\cup \\upsilon$ is \\underline{open}.',
		'#1 of 3, and #[1, 2].size = 2',
		'@[simp, ext] theorem f (n : Nat) : n + 0 = n := by simp [Nat.add_zero, ← foo]',
		'@[deprecated foo (since := "2026-01-01")] theorem a : True := trivial',
		'attribute [local simp] foo in\ntheorem a : (Polynomial.eval x p) = 0 := by omega',
		'set_option maxHeartbeats 400000 in\nset_option pp.all true\n#check a\n#print axioms a',
		'@[deprecated "Use [a, b] (or c)" (since := "2026-01-01"), simp ↓] theorem a : True := trivial',
		'attribute [-simp] foo',
		'@[deprecated r#"Use "a" [b]"# (since := "2026-01-01"), simp] theorem a : True := trivial',
		'@[simp /- ] -/, ext] theorem a : True := trivial',
		'-- set_option maxHeartbeats 400000\ntheorem a : True := trivial',
		'@[distill_signature IsField [Add K] [Mul K]] class IsField (K : Type) : Prop where',
		'@[simp, grind! ←] theorem a : True := trivial',
		'@[distill_name «group»] def g := 1',
		'It is an attribute of sets -- and "attribute" is a word',
		'@[distill_name subset property of intersection]\ntheorem a : True := trivial',
		'instance : Add Point where add a b := ⟨a.x + b.x⟩\nderiving instance Repr for Point'
	])
		assert.equal(canRunPrograms(text), false, text);
});

test('what people would paste does not ask for anything', () => {
	const files = ['scripts/survey/gallery', 'tests/review/verified', 'tests/review/prose'].flatMap(
		(folder) => readdirSync(join(root, folder)).map((name) => join(root, folder, name))
	);
	files.push(join(root, 'tests/student/proofs.txt'));
	assert.ok(files.length > 10);
	const noticed = files.filter((file) => canRunPrograms(readFileSync(file, 'utf8')));
	assert.deepEqual(noticed, []);
});

test('a paste is judged with what it stands in, and not with the rest of the document', () => {
	const own = '#eval 1\n\ntheorem a : True := by\n  trivial\n\n#eval 2\n';
	const pasted = own.replace('  trivial', '  intro x\n  trivial');
	assert.equal(surroundings(own, pasted), 'theorem a : True := by\n  intro x\n  trivial\n');
	// Into a command, and into one that goes on after a line that is empty.
	const program = 'theorem a : True := trivial\n\n#eval f\n\n  <| g\n';
	assert.ok(surroundings(program, program.replace('g', 'g h')).includes('#eval'));
	assert.ok(surroundings('#eval\nf', '#eval\nf g').includes('#eval'));
	assert.equal(surroundings('', 'one'), 'one');
	assert.equal(surroundings('a', 'a'), 'a');
});
