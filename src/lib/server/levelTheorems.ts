import type { Collection } from 'mongodb';
import type { Level } from '../types/level.ts';
import type { UserLevelProgress } from '../types/progress.ts';
import type { VerificationResult } from '../types/submission.ts';

/**
 * the theorems levels ask users to prove (`Level.libraryTheorem`). `import Distill` brings all of
 * them into every level, so a proof may cite one only once the user has completed its level
 */
export interface LevelTheorems {
	/** every level's library theorem, proved or not */
	all: string[];
	/** the library theorems of the levels this user has completed */
	proved: string[];
}

export async function loadLevelTheorems(
	levels: Pick<Collection<Level>, 'find'>,
	progress: Pick<Collection<UserLevelProgress>, 'find'>,
	userId: string
): Promise<LevelTheorems> {
	const withTheorems = (await levels
		.find({ libraryTheorem: { $exists: true } }, { projection: { _id: 1, libraryTheorem: 1 } })
		.toArray()) as Pick<Level, '_id' | 'libraryTheorem'>[];
	const completed = await progress
		.find(
			{ userId, status: 'completed', levelId: { $in: withTheorems.map((level) => level._id!) } },
			{ projection: { _id: 0, levelId: 1 } }
		)
		.toArray();
	const completedIds = new Set(completed.map((record) => record.levelId.toHexString()));
	return {
		all: withTheorems.map((level) => level.libraryTheorem!),
		proved: withTheorems
			.filter((level) => completedIds.has(level._id!.toHexString()))
			.map((level) => level.libraryTheorem!)
	};
}

/**
 * turns an accepted result into an `unproved_theorems` rejection if the proof cites a level
 * theorem the user hasn't proved. Other results are returned unchanged
 */
export function rejectUnprovedCitations(
	result: VerificationResult,
	proved: string[]
): VerificationResult {
	if (!result.accepted || !result.verification) return result;
	const unproved = (result.verification.citedLevelTheorems ?? []).filter(
		(name) => !proved.includes(name)
	);
	if (!unproved.length) return result;
	return {
		...result,
		accepted: false,
		reason: 'unproved_theorems',
		verification: {
			...result.verification,
			unprovedTheorems: unproved,
			message: `Uses theorems you haven't proved yet: ${unproved.join(', ')}`
		}
	};
}
