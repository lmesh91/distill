import test from 'node:test';
import assert from 'node:assert/strict';
import {
	BLANK_HINTS,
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

/** Every way to do the steps of two tabs in turns. Each step is one access to the storage. */
function interleaved(steps: number, seed: number): (tab: number) => boolean {
	let state = seed;
	const order = Array.from({ length: steps }, () => {
		state = (state * 1103515245 + 12345) & 0x7fffffff;
		return (state >> 16) & 1;
	});
	let at = 0;
	return (tab) => order[at++ % steps] === tab;
}

test('two tabs that write at the same moment both keep what they wrote', async () => {
	for (let seed = 0; seed < 300; seed++) {
		const lasting = storage();
		const first = openTab(lasting, 'sample');
		first.type('first');
		const isTurnOf = interleaved(64, seed);
		// What a tab reads is what was there some steps ago of the other one: it can miss the last write.
		const delayed = (tab: number): Store => {
			let snapshot = new Map<string, string>();
			const look = () => {
				if (isTurnOf(tab) || snapshot.size === 0)
					snapshot = new Map(
						Array.from({ length: lasting.length }, (_, i) => lasting.key(i)!).map((k) => [
							k,
							lasting.getItem(k)!
						])
					);
				return snapshot;
			};
			return {
				getItem: (k) => look().get(k) ?? null,
				setItem: (k, v) => {
					lasting.setItem(k, v);
					snapshot.set(k, v);
				},
				removeItem: (k) => {
					lasting.removeItem(k);
					snapshot.delete(k);
				},
				key: (i) => [...look().keys()][i] ?? null,
				get length() {
					return look().size;
				}
			};
		};
		const known = first.document();
		const tabs = [0, 1].map((tab) => {
			const session = storage();
			const drafts = createDrafts(
				() => delayed(tab),
				() => session,
				'logan'
			);
			return { drafts, session, document: known };
		});
		for (const [round, text] of ['a', 'b', 'c'].entries())
			for (const [tab, t] of tabs.entries()) {
				t.document = keepDraft(t.drafts, t.document, `${text} of tab ${tab}`).document;
				assert.ok(
					sourcesIn(lasting).includes(`${text} of tab ${tab}`),
					`seed ${seed}, round ${round}: what tab ${tab} wrote is not there: ${sourcesIn(lasting)}`
				);
			}
		for (const [tab, t] of tabs.entries()) {
			const again = openTab(lasting, 'sample', t.session);
			assert.equal(again.text(), `c of tab ${tab}`, `seed ${seed}`);
		}
	}
});

test('of two versions that were written together, both tabs agree which one becomes another draft', () => {
	const lasting = storage();
	const one = openTab(lasting, 'sample');
	one.type('first');
	const { known } = one.document();
	const make = (revision: string, source: string) =>
		lasting.setItem(
			`distill:draft:logan:${one.document().draftId}@${revision}`,
			JSON.stringify({ ...known, revision, source, after: known!.revision })
		);
	make('0', 'from one');
	make('1', 'from two');
	lasting.removeItem(`distill:draft:logan:${one.document().draftId}@${known!.revision}`);
	const [stays, goes] = ['0', '1'].map((revision) => {
		const document = {
			...one.document(),
			known: { revision, source: revision === '0' ? 'from one' : 'from two' }
		};
		return keepDraft(one.drafts, document, document.known.source);
	});
	assert.equal(stays.document.draftId, one.document().draftId);
	assert.equal(goes.document.versionOf, one.document().draftId);
	assert.equal(goes.other?.source, 'from one');
	assert.deepEqual(sourcesIn(lasting), ['from one', 'from two']);
});

test('a draft from before versions had places of their own is still there', () => {
	const lasting = storage();
	const old = { id: 'a', revision: 'r', title: 't', source: 'old work', savedAt: 1 };
	lasting.setItem('distill:draft:logan:a', JSON.stringify(old));
	const session = storage();
	session.setItem('distill:open-draft:logan', 'a');
	const tab = openTab(lasting, 'sample', session);
	assert.equal(tab.text(), 'old work');
	tab.type('old work, and more');
	assert.deepEqual(sourcesIn(lasting), ['old work, and more']);
	assert.equal(tab.reload().text(), 'old work, and more');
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
	// What a blank document says about itself is not its name.
	const blank = `import Distill\n\n/-!\n${BLANK_HINTS[0]} to start.\n\n\`\`\`\ndistill theorem <title>\n  Let A be a set.\n\`\`\`\n\n${BLANK_HINTS[1]}, too.\n-/\n\n`;
	assert.equal(titleOf(blank), 'Untitled');
	assert.equal(titleOf(`${blank}-- old work`), 'old work');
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

/** What a file becomes if its text is changed like this in the editor. */
const saved = (file: string, change: (source: string) => string) => {
	const { source, crlf, details } = readText(file);
	return writeText(change(source), crlf, details);
};
const same = (source: string) => source;

test('a file that is only opened and saved keeps every byte', () => {
	for (const file of [
		'',
		'a',
		'a\n',
		'a\r\nb\r\n',
		'\ufeffa\r\nb\n\r\nc',
		'\ufeff',
		'\n\r\n',
		'a\r\n\nb'
	])
		assert.equal(saved(file, same), file, JSON.stringify(file));
	assert.ok(!readText('\ufeffimport Distill').source.startsWith('\ufeff'));
});

test('where line ends are mixed, only the lines of the author change', () => {
	const file = 'a\r\nb\n\r\n\nc\r\nd';
	assert.equal(
		saved(file, (s) => s.replace('b', 'changed')),
		'a\r\nchanged\r\n\r\n\nc\r\nd'
	);
	assert.equal(
		saved(file, (s) => `new\n${s}\nlast`),
		'new\r\na\r\nb\n\r\n\nc\r\nd\r\nlast'
	);
	assert.equal(
		saved(file, (s) => s.replace('a\n', '')),
		'b\n\r\n\nc\r\nd'
	);
	// Two places far from each other.
	assert.equal(
		saved(file, (s) => s.replace('a\n', 'a\nx\n').replace('c\n', 'c\ny\n')),
		'a\r\nx\r\nb\n\r\n\nc\r\ny\r\nd'
	);
});

test('a document that has only sentences is called by the first of them', () => {
	assert.equal(
		titleOf('import Distill\n\n/-! Theorem. If n is even, so is n + 2. -/'),
		'Theorem. If n is even, so is n + 2.'
	);
	assert.equal(titleOf('/-! # Homework 3 -/'), 'Homework 3');
	assert.equal(titleOf('import Distill\nopen Distill\n'), 'Untitled');
});

test('a draft that is saved to a file for the first time knows the file from then on', () => {
	const values = storage();
	const drafts = createDrafts(
		() => values,
		() => values,
		'guest'
	);
	const { document } = keepDraft(drafts, { draftId: 'a', saved: '' }, 'mine');
	assert.equal(drafts.reopened()?.fileName, undefined);
	keepDraft(
		drafts,
		{ ...document, fileName: 'mine.lean', saved: 'mine', isDownloaded: true },
		'mine'
	);
	assert.equal(drafts.reopened()?.fileName, 'mine.lean');
	assert.equal(drafts.all().length, 1);
});
