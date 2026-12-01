import assert from 'node:assert/strict';
import { test } from 'node:test';
import { ObjectId } from 'mongodb';
import { loadLevelTheorems, checkLevelCitations } from './levelTheorems.ts';
import type { VerificationResult } from '../types/submission.ts';

type Levels = Parameters<typeof loadLevelTheorems>[0];
type Progress = Parameters<typeof loadLevelTheorems>[1];

const first = { _id: new ObjectId(), libraryTheorem: 'Distill.Levels.Demo.subset_rfl' };
const second = { _id: new ObjectId(), libraryTheorem: 'Distill.Levels.Demo.inter_subset_left' };

test('loads every level theorem and the ones whose levels this user completed', async () => {
	const queries: unknown[] = [];
	const levels = {
		find: (filter: unknown) => {
			queries.push(filter);
			return { toArray: async () => [first, second] };
		}
	} as unknown as Levels;
	const progress = {
		find: (filter: unknown) => {
			queries.push(filter);
			return { toArray: async () => [{ levelId: second._id }] };
		}
	} as unknown as Progress;

	assert.deepEqual(await loadLevelTheorems(levels, progress, 'user-1'), {
		all: [first.libraryTheorem, second.libraryTheorem],
		proved: [second.libraryTheorem]
	});
	assert.deepEqual(queries, [
		{ libraryTheorem: { $exists: true } },
		{ userId: 'user-1', status: 'completed', levelId: { $in: [first._id, second._id] } }
	]);
});

const accepted = (cited: string[]): VerificationResult => ({
	accepted: true,
	compiled: true,
	reason: 'accepted',
	diagnostics: [],
	verification: {
		theoremName: 'target',
		dependencies: cited,
		axioms: [],
		introducedAxioms: [],
		citedLevelTheorems: cited
	}
});

test('a proof citing a level theorem the user has not proved is rejected', () => {
	const result = checkLevelCitations(accepted([first.libraryTheorem, second.libraryTheorem]), [
		second.libraryTheorem
	]);
	assert.equal(result.accepted, false);
	assert.equal(result.reason, 'unproved_theorems');
	assert.deepEqual(result.verification?.unprovedTheorems, [first.libraryTheorem]);
	assert.match(result.verification?.message ?? '', /subset_rfl/);
});

test('citing only proved level theorems, or none, keeps the verdict', () => {
	const proved = accepted([second.libraryTheorem]);
	assert.equal(checkLevelCitations(proved, [second.libraryTheorem]), proved);
	const none = accepted([]);
	assert.equal(checkLevelCitations(none, []), none);
	const rejected = {
		...accepted([first.libraryTheorem]),
		accepted: false,
		reason: 'diagnostics' as const
	};
	assert.equal(checkLevelCitations(rejected, []), rejected);
});

test('a proof that depends on its own level theorem is rejected even after completing the level', () => {
	const own = first.libraryTheorem;
	// directly, or through anything else whose proof uses it
	for (const dependencies of [[own], [second.libraryTheorem, own]]) {
		const result = checkLevelCitations(
			{
				...accepted([dependencies[0]]),
				verification: { ...accepted([]).verification!, dependencies }
			},
			[first.libraryTheorem, second.libraryTheorem],
			own
		);
		assert.equal(result.accepted, false);
		assert.equal(result.reason, 'circular_proof');
		assert.match(result.verification?.message ?? '', /subset_rfl/);
	}
	const other = accepted([second.libraryTheorem]);
	assert.equal(checkLevelCitations(other, [second.libraryTheorem], own), other);
});
