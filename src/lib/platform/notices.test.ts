import test from 'node:test';
import assert from 'node:assert/strict';
import type { DeskNotice } from './platform.ts';
import { wordsOf } from './notices.ts';

const entry = { id: 'a', title: 'A', savedAt: 0 };
const notices: DeskNotice[] = [
	{ kind: 'problem', problem: 'full' },
	{ kind: 'problem', problem: 'full', isOther: true },
	{ kind: 'changed', isKnown: true, isEdited: true },
	{ kind: 'missing' },
	{ kind: 'version', entry },
	{ kind: 'draft', savedAt: 0 }
] as DeskNotice[];

test('a notice says what is there, and never "undefined"', () => {
	const can = {
		dismiss: () => {},
		saveElsewhere: () => {},
		openFileAsItIs: () => {},
		openDraft: () => {}
	};
	for (const isKept of [true, false])
		for (const notice of notices) {
			const document = { keeperName: 'This browser', fileName: 'a.lean', isKept };
			const said = wordsOf(notice, document, can);
			assert.ok(said.text && !/undefined|null|NaN/.test(said.text), said.text);
			assert.match(said.text, /[.]$/);
			if (notice.kind === 'problem')
				assert.equal(said.action !== undefined, isKept && !notice.isOther);
		}
});
