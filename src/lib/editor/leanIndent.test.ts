import test from 'node:test';
import assert from 'node:assert/strict';
import { EditorState } from '@codemirror/state';
import { insertNewlineAndIndent } from '@codemirror/commands';
import { indentUnit } from '@codemirror/language';
import { leanIndent } from './leanIndent.ts';

/** The document after Enter at `|`. */
function enter(marked: string): string {
	const at = marked.indexOf('|');
	let state = EditorState.create({
		doc: marked.replace('|', ''),
		selection: { anchor: at },
		extensions: [leanIndent, indentUnit.of('  ')]
	});
	insertNewlineAndIndent({ state, dispatch: (tr) => (state = tr.state) });
	const cursor = state.selection.main.head;
	return state.doc.sliceString(0, cursor) + '|' + state.doc.sliceString(cursor);
}

/** Before and after. `|` is the cursor, and `¦` is a bar in the text. */
const cases = [
	['theorem t : P := by|', 'theorem t : P := by\n  |'],
	['  have h : Q := by|\n  exact h', '  have h : Q := by\n    |\n  exact h'],
	['def f : Nat → Nat :=|', 'def f : Nat → Nat :=\n  |'],
	['  ¦ zero =>|', '  ¦ zero =>\n    |'],
	['  intro h|', '  intro h\n  |'],
	['  · constructor|', '  · constructor\n    |'],
	['theorem t : P := by -- soon|', 'theorem t : P := by -- soon\n  |'],
	['/-! Nearby|', '/-! Nearby\n|'],
	['theorem standby|', 'theorem standby\n|'],
	['open Distill|', 'open Distill\n|']
];

test('Enter indents under a line that opens a block, and otherwise as the line above', () => {
	for (const [before, after] of cases) assert.equal(enter(before), after);
});
