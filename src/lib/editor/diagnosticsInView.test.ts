import assert from 'node:assert/strict';
import { test } from 'node:test';
import { mapDiagnosticsToView } from './diagnosticsInView.ts';

const marked = (line: string, part: string) => {
	const at = line.indexOf(part);
	const [found] = mapDiagnosticsToView(
		[
			{
				severity: 1,
				message: 'no',
				range: { start: { line: 0, character: at }, end: { line: 0, character: at + part.length } }
			}
		],
		new Map([[0, [0]]]),
		[line],
		[line]
	);
	return line.slice(found.range.start.character, found.range.end?.character);
};

test('a message marks the words that it is about', () => {
	const line = '  Let x ∈ A. Then x ∈ B by the definition of union.';
	assert.equal(marked(line, 'by the definition of union'), 'by the definition of union');
});

test('a mistake in a formula marks its sentence, since nothing can be underlined in a formula', () => {
	const line = '  Let k = 1. Then 2k > k ≥ 3k. So we are done.';
	assert.equal(marked(line, '2k > k'), 'Then 2k > k ≥ 3k');
	assert.equal(marked('  Then 2k > k ≥ 3k', 'k ≥ 3k'), 'Then 2k > k ≥ 3k');
	assert.equal(marked('  Then n = 5. Then m = 6.', 'n = 5.'), 'Then n = 5');
	assert.equal(marked('  Then n = 2k, i.e. m = 3. Hence P.', 'm = 3'), 'Then n = 2k, i.e. m = 3');
	assert.equal(marked('  Case 1. x = 2. Then m = 6.', 'x = 2'), 'Case 1. x = 2');
	assert.equal(marked('  We have ab = cd. So P.', 'ab = cd'), 'We have ab = cd');
	assert.equal(marked('  We have f(x) = gcd a b. So q.', 'gcd a b'), 'We have f(x) = gcd a b');
	assert.equal(marked('  Then n = \\alpha + 1.', '\\alpha + 1'), 'Then n = \\alpha + 1');
});
