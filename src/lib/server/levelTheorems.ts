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

/** Navigation metadata for a theorem introduced by a published curriculum level. */
export interface TheoremLevelRef {
	slug: string;
	title: string;
	order: number;
}

/**
 * Maps each published level's `libraryTheorem` to its level route metadata so theorem hover cards
 * can link straight to the level that proved it.
 */
export async function loadTheoremLevelMap(
	levels: Pick<Collection<Level>, 'find'>
): Promise<Record<string, TheoremLevelRef>> {
	const docs = (await levels
		.find(
			{ published: true, libraryTheorem: { $exists: true } },
			{ projection: { _id: 0, slug: 1, title: 1, order: 1, libraryTheorem: 1 } }
		)
		.toArray()) as Pick<Level, 'slug' | 'title' | 'order' | 'libraryTheorem'>[];
	const map: Record<string, TheoremLevelRef> = {};
	for (const doc of docs) {
		if (!doc.libraryTheorem) continue;
		map[doc.libraryTheorem] = { slug: doc.slug, title: doc.title, order: doc.order };
	}
	return map;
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
 * rejects an accepted result whose proof leans on level theorems it may not use:
 * - `circular_proof` if it depends on `ownTheorem`, the library version of the theorem being
 *   proved, in any way (directly, through helpers or through other level theorems), even once the
 *   user has completed the level: a level can never be proved by citing its own answer
 * - `unproved_theorems` if it cites a level theorem whose level the user hasn't completed
 *
 * other results are returned unchanged
 */
export function checkLevelCitations(
	result: VerificationResult,
	proved: string[],
	ownTheorem?: string
): VerificationResult {
	if (!result.accepted || !result.verification) return result;
	if (ownTheorem && result.verification.dependencies.includes(ownTheorem)) {
		return {
			...result,
			accepted: false,
			reason: 'circular_proof',
			verification: {
				...result.verification,
				message: `Uses ${ownTheorem}, the theorem this level asks you to prove`
			}
		};
	}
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
