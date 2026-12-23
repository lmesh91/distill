import test from 'node:test';
import assert from 'node:assert/strict';
import {
	createDrafts,
	fileNameOf,
	keepDraft,
	readText,
	titleOf,
	writeText,
	type OpenDocument
} from './drafts.ts';

function storage(room = Infinity) {
	const items = new Map<string, string>();
	return {
		getItem: (k: string) => items.get(k) ?? null,
		setItem(k: string, v: string) {
			const used = [...items].reduce((n, [key, text]) => (key === k ? n : n + text.length), 0);
			if (used + v.length > room) throw new DOMException('no room', 'QuotaExceededError');
			items.set(k, v);
		},
		removeItem: (k: string) => void items.delete(k),
		key: (i: number) => [...items.keys()][i] ?? null,
		get length() {
			return items.size;
		}
	};
}
type Store = ReturnType<typeof storage>;

/** A tab with one document, which can be loaded again. */
function openTab(lasting: Store, original: string, session = storage(), owner = 'logan') {
	const drafts = createDrafts(
		() => lasting,
		() => session,
		owner
	);
	const last = drafts.reopened();
	let document: OpenDocument = last
		? { draftId: last.id, saved: '', known: last, versionOf: last.versionOf }
		: { draftId: crypto.randomUUID(), saved: original };
	let source = last?.source ?? original;
	const keep = () => {
		const kept = keepDraft(drafts, document, source);
		document = kept.document;
		return kept;
	};
	return {
		drafts,
		text: () => source,
		document: () => document,
		type(next: string) {
			source = next;
			return keep();
		},
		saveToFile() {
			document = { ...document, saved: source, isDownloaded: true };
			return keep();
		},
		/** The page writes when it is left. */
		reload() {
			keep();
			return openTab(lasting, original, session, owner);
		},
		/** The browser copies what the tab remembers. */
		duplicate() {
			const copy = storage();
			for (let i = 0; i < session.length; i++)
				copy.setItem(session.key(i)!, session.getItem(session.key(i)!)!);
			return openTab(lasting, original, copy, owner);
		}
	};
}
const sourcesIn = (lasting: Store) =>
	openTab(lasting, '')
		.drafts.all()
		.map((d) => d.source)
		.sort();

test('a draft is there after a reload, and a new tab starts without one', () => {
	const lasting = storage();
	const tab = openTab(lasting, 'sample');
	tab.type('mine');
	assert.equal(tab.reload().text(), 'mine');
	assert.equal(openTab(lasting, 'sample').text(), 'sample');
	assert.deepEqual(sourcesIn(lasting), ['mine']);
});

test('an edit that was taken back does not return with a reload', () => {
	const lasting = storage();
	const tab = openTab(lasting, 'sample');
	tab.type('sample, edited');
	tab.type('sample');
	assert.deepEqual(sourcesIn(lasting), []);
	assert.equal(tab.reload().text(), 'sample');
	tab.type('sample, again');
	assert.equal(tab.reload().text(), 'sample, again');
});

test('deleting all of the text is an edit, too', () => {
	const tab = openTab(storage(), 'sample');
	tab.type('mine');
	tab.type('');
	assert.equal(tab.reload().text(), '');
});

test('a document that was saved to a file keeps its draft, as it is now', () => {
	const tab = openTab(storage(), 'sample');
	tab.type('mine');
	tab.saveToFile();
	tab.type('mine, more');
	tab.type('mine');
	assert.equal(tab.reload().text(), 'mine');
});

test('a tab that is behind does not overwrite newer work when it is loaded again', () => {
	const lasting = storage();
	const old = openTab(lasting, 'sample');
	old.type('first');
	const other = old.duplicate();
	assert.equal(other.text(), 'first');
	other.type('second');
	assert.equal(old.text(), 'first');
	assert.equal(old.reload().text(), 'second');
	assert.deepEqual(sourcesIn(lasting), ['second']);
});

test('if both tabs go on, each keeps its version', () => {
	const lasting = storage();
	const one = openTab(lasting, 'sample');
	one.type('first');
	const two = one.duplicate();
	two.type('from two');
	const kept = one.type('from one');
	assert.equal(kept.other?.source, 'from two');
	assert.equal(kept.document.versionOf, kept.other?.id);
	assert.deepEqual(sourcesIn(lasting), ['from one', 'from two']);
	// They are two documents from now on.
	assert.equal(one.type('from one, more').other, undefined);
	assert.equal(two.type('from two, more').other, undefined);
	const again = one.reload();
	assert.equal(again.text(), 'from one, more');
	assert.equal(again.document().versionOf, kept.other?.id);
	assert.equal(two.reload().text(), 'from two, more');
});

test('taking an edit back in one tab does not delete the work of another', () => {
	const lasting = storage();
	const one = openTab(lasting, 'sample');
	one.type('first');
	const two = one.duplicate();
	two.type('second');
	one.type('sample');
	assert.deepEqual(sourcesIn(lasting), ['second']);
	assert.equal(one.reload().text(), 'sample');
});

test('a draft that another tab deleted does not come back by itself', () => {
	const lasting = storage();
	const one = openTab(lasting, 'sample');
	one.type('first');
	const two = one.duplicate();
	two.drafts.remove(two.document().draftId);
	assert.equal(one.reload().text(), 'sample');
	one.type('first, more');
	assert.deepEqual(sourcesIn(lasting), ['first, more']);
});

test('each account has its own drafts', () => {
	const [lasting, session] = [storage(), storage()];
	openTab(lasting, 'sample', session, 'logan').type('of Logan');
	const other = openTab(lasting, 'sample', session, 'logan:2');
	assert.equal(other.text(), 'sample');
	assert.deepEqual(other.drafts.all(), []);
	other.type('of somebody else');
	assert.equal(openTab(lasting, 'sample', session, 'logan').text(), 'of Logan');
});

test('without room no other draft is deleted, and the author is told', () => {
	const lasting = storage(1000);
	const kept = [0, 1, 2].map((i) => openTab(lasting, '').type(`${i}`.repeat(60)));
	assert.ok(kept.every((k) => !k.problem));
	const tab = openTab(lasting, '');
	assert.equal(tab.type('x'.repeat(400)).problem, 'full');
	assert.equal(sourcesIn(lasting).length, 3);
	tab.drafts.remove(kept[0].document.draftId);
	tab.drafts.remove(kept[1].document.draftId);
	assert.equal(tab.type('x'.repeat(399)).problem, undefined);
	assert.equal(sourcesIn(lasting).length, 2);
});

test('storage that is not allowed or holds something else is no error', () => {
	const none = () => {
		throw new Error('SecurityError');
	};
	const drafts = createDrafts(none, none, 'logan');
	assert.deepEqual(drafts.all(), []);
	assert.equal(keepDraft(drafts, { draftId: 'a', saved: '' }, 'mine').problem, 'unavailable');
	assert.equal(drafts.reopened(), undefined);
	const odd = storage();
	for (const [i, text] of ['{"id":3}', 'null', 'x', '[]'].entries())
		odd.setItem(`distill:draft:logan:${i}`, text);
	assert.deepEqual(openTab(odd, '').drafts.all(), []);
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
