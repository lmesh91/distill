import test from 'node:test';
import assert from 'node:assert/strict';
import { neededFacts, notShownAt } from './notShown.ts';
import type { DocumentInspection, EnglishContextItem } from '../lean/client.ts';

test('knows what a proof only claims', () => {
	const step = (leanSource: string, admitted = true, children: unknown[] = []) => ({
		leanSource,
		admitted,
		children
	});
	const inspection = {
		declarations: [
			{
				span: { startLine: 0, endLine: 9 },
				steps: [
					step('have h1 : 1 = 2 := by sorry -- admitted after error'),
					step('have h2 : 1 = 1 := rfl', false, [step('  have ⟨k, h3⟩ : ∃ k, k = 1 := by sorry')])
				]
			},
			{ span: { startLine: 10, endLine: 12 }, steps: [step('have h4 : False := by sorry')] }
		]
	} as unknown as DocumentInspection;
	assert.deepEqual([...notShownAt(inspection, 5)], ['h1', 'k', 'h3']);
	assert.deepEqual([...notShownAt(inspection, 11)], ['h4']);
	assert.equal(notShownAt(inspection, 20).size, 0);
	assert.equal(notShownAt(null, 1).size, 0);
});

test('a fact that is only claimed makes no other one superfluous', () => {
	const item = (name: string, isSuperseded: boolean): EnglishContextItem => ({
		id: name,
		text: [],
		isProp: true,
		leanNames: [name],
		isSuperseded
	});
	const items = [item('h1', true), item('h2', false)];
	assert.deepEqual(neededFacts(items, new Set()), [items[1]]);
	assert.deepEqual(neededFacts(items, new Set(['h2'])), items);
});
