import test from 'node:test';
import assert from 'node:assert/strict';
import { createDrafts, fileNameOf, readText, titleOf, writeText, type Draft } from './drafts.ts';

function storage(room = Infinity) {
	const items = new Map<string, string>();
	return {
		getItem: (k: string) => items.get(k) ?? null,
		setItem(k: string, v: string) {
			if (v.length > room) throw new Error('QuotaExceededError');
			items.set(k, v);
		},
		removeItem: (k: string) => void items.delete(k)
	};
}
const draft = (id: string, savedAt: number, source = id): Draft => ({
	id,
	title: id,
	source,
	savedAt
});

test('a draft is there after a reload, and a new tab starts without one', () => {
	const [lasting, tab] = [storage(), storage()];
	createDrafts(
		() => lasting,
		() => tab
	).save(draft('a', 1));
	const again = createDrafts(
		() => lasting,
		() => tab
	);
	assert.equal(again.reopened()?.source, 'a');
	const other = createDrafts(
		() => lasting,
		() => storage()
	);
	assert.equal(other.reopened(), undefined);
	assert.deepEqual(
		other.all().map((d) => d.id),
		['a']
	);
});

test('two documents do not overwrite each other', () => {
	const [lasting, tab] = [storage(), storage()];
	const drafts = createDrafts(
		() => lasting,
		() => tab
	);
	drafts.save(draft('a', 1));
	drafts.save(draft('b', 2));
	drafts.save(draft('a', 3, 'more'));
	assert.deepEqual(
		drafts.all().map((d) => [d.id, d.source]),
		[
			['a', 'more'],
			['b', 'b']
		]
	);
	drafts.close();
	assert.equal(drafts.reopened(), undefined);
	drafts.remove('a');
	assert.deepEqual(
		drafts.all().map((d) => d.id),
		['b']
	);
});

test('without room the oldest drafts go, and if that is not enough the author is told', () => {
	const lasting = storage(400);
	const drafts = createDrafts(
		() => lasting,
		() => storage()
	);
	for (let i = 0; i < 6; i++) assert.equal(drafts.save(draft(`d${i}`, i, 'x'.repeat(60))), true);
	assert.equal(drafts.all()[0].id, 'd5');
	assert.equal(drafts.save(draft('big', 9, 'x'.repeat(1000))), false);
	assert.equal(drafts.all()[0].id, 'd5', 'the others are still there');
});

test('storage that is not allowed or holds something else is no error', () => {
	const none = () => {
		throw new Error('SecurityError');
	};
	const drafts = createDrafts(none, none);
	assert.deepEqual(drafts.all(), []);
	assert.equal(drafts.save(draft('a', 1)), false);
	assert.equal(drafts.reopened(), undefined);
	const odd = storage();
	odd.setItem('distill:drafts', '[{"id":3},null,"x"]');
	assert.deepEqual(
		createDrafts(
			() => odd,
			() => odd
		).all(),
		[]
	);
});

test('names for documents and files', () => {
	assert.equal(
		titleOf('import Distill\ndistill theorem hw 4 question 4\n  Let x.'),
		'hw 4 question 4'
	);
	assert.equal(titleOf('theorem add_zero (n : Nat) : n + 0 = n := rfl'), 'add_zero');
	assert.equal(titleOf('import Distill\n'), 'Untitled');
	assert.equal(fileNameOf('A ∩ B ⊆ B / "x"'), 'a-b-b-x.lean');
	assert.equal(fileNameOf('∅'), 'document.lean');
});

test('a file keeps its line ends', () => {
	const windows = 'import Distill\r\n\r\ntheorem t : True := trivial\r\n';
	const { source, crlf } = readText(windows);
	assert.ok(!source.includes('\r'));
	assert.equal(writeText(source, crlf), windows);
	assert.equal(writeText(readText('a\nb').source, false), 'a\nb');
});
