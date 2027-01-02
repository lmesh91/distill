import assert from 'node:assert/strict';
import { test } from 'node:test';
import type { Opening } from './platform.ts';
import { createShowing } from './showing.ts';

function setup() {
	let page = { id: 'a', source: 'one', isSample: false };
	const said: string[] = [];
	const showing = createShowing(
		{
			put: (id, source) => said.push(`${id}: ${source}`),
			keep: () => said.push('keep'),
			stay: () => said.push('stay')
		},
		{ now: () => page, show: ({ id, source }) => (page = { id, source, isSample: false }) }
	);
	const type = (source: string) => (page = { ...page, source });
	return { said, showing, type, page: () => page };
}

test('the desk hears the last words of a document before another one is shown', () => {
	const { said, showing, page } = setup();
	showing.show({ id: 'b', source: 'two' });
	assert.equal(page().id, 'b');
	assert.deepEqual(said, ['a: one', 'keep', 'b: two']);
});

test('a newer version takes the place of the old one, which is not said again', async () => {
	const { said, showing } = setup();
	showing.show({ id: 'a', source: 'newer' });
	assert.deepEqual(said, ['a: newer']);
	said.length = 0;
	await showing.ask(() => ({ id: 'a', source: 'newest' }));
	assert.deepEqual(said, ['a: newer', 'keep', 'a: newest']);
});

test('what is typed while a file is read is not replaced by the same document', async () => {
	const { showing, type, page } = setup();
	const answer = Promise.withResolvers<Opening>();
	const asked = showing.ask(() => answer.promise);
	type('one, and more');
	answer.resolve({ id: 'a', source: 'one' });
	await asked;
	assert.equal(page().source, 'one, and more');
	// Another document is what was asked for, and the text stays a draft.
	const another = Promise.withResolvers<Opening>();
	const askedAgain = showing.ask(() => another.promise);
	type('one, and even more');
	another.resolve({ id: 'b', source: 'two' });
	await askedAgain;
	assert.equal(page().source, 'two');
});

test('a file that is slow does not replace what was begun or opened after it', async () => {
	const { said, showing, page } = setup();
	const slow = Promise.withResolvers<Opening>();
	const first = showing.ask(() => slow.promise);
	showing.show({ id: 'b', source: 'two' });
	said.length = 0;
	slow.resolve({ id: 'c', source: 'three' });
	await first;
	assert.equal(page().id, 'b');
	assert.deepEqual(said, ['stay']);

	// The same for two files. One that is not chosen after all changes nothing.
	const [older, newer] = [Promise.withResolvers<Opening>(), Promise.withResolvers<Opening>()];
	const asked = [showing.ask(() => older.promise), showing.ask(() => newer.promise)];
	await showing.ask(async () => undefined);
	newer.resolve({ id: 'd', source: 'four' });
	await asked[1];
	assert.equal(page().id, 'd');
	older.resolve({ id: 'e', source: 'five' });
	await asked[0];
	assert.equal(page().id, 'd');
});
