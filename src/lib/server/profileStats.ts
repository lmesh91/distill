import type { Collection, ObjectId } from 'mongodb';
import type { Level } from '$lib/types/level';
import type { UserLevelProgress } from '$lib/types/progress';
import type { LevelAttempt } from '$lib/types/attempt';

/** one completed level on the profile, oldest solve first */
export interface ProfileSolve {
	slug: string;
	title: string;
	/** checks up to the first solve; null for levels solved before this was recorded (#118) */
	attempts: number | null;
	/** seconds from the first edit/check to the first solve; null when unknown */
	seconds: number | null;
	completedAt: string;
}

/** the learning statistics on the profile page (#31), from the user's progress records */
export interface ProfileStats {
	completed: number;
	inProgress: number;
	/** published levels, so the page can show "3 of 6" */
	total: number;
	/** every proof check the user ran, accepted or not */
	checks: number;
	/** average checks per solved level, over levels where that is known */
	averageAttempts: number | null;
	solves: ProfileSolve[];
}

type ProgressRecord = Pick<
	UserLevelProgress,
	'levelId' | 'status' | 'attemptCount' | 'startedAt' | 'completedAt'
> & { solveAttemptCount?: number };

type LevelInfo = Pick<Level, 'slug' | 'title'> & { _id: ObjectId };
type ProfileAttempt = Pick<LevelAttempt, 'levelId' | 'accepted' | 'submittedAt'>;

const knownAttemptCount = (value: number | undefined): value is number =>
	typeof value === 'number' && Number.isInteger(value) && value >= 1;

/** Recover historical scores only when the recorded first acceptance matches completion. */
function firstSolveHistory(record: ProgressRecord, attempts: ProfileAttempt[]) {
	const completed = record.completedAt?.getTime();
	if (completed === undefined || !Number.isFinite(completed)) return null;
	const history = attempts
		.filter((attempt) => attempt.submittedAt.getTime() <= completed)
		.sort((a, b) => a.submittedAt.getTime() - b.submittedAt.getTime());
	const accepted = history.find((attempt) => attempt.accepted);
	if (accepted?.submittedAt.getTime() !== completed) return null;
	return { attempts: history.length, started: history[0].submittedAt.getTime() };
}

/** works out the profile statistics from published levels and the user's progress */
export function summarizeProgress(
	levels: LevelInfo[],
	records: ProgressRecord[],
	attempts: ProfileAttempt[] = []
): ProfileStats {
	const byId = new Map(levels.map((level) => [level._id.toHexString(), level]));
	// progress on levels that were since unpublished doesn't count toward "x of y"
	const visible = records.filter((record) => byId.has(record.levelId.toHexString()));
	const attemptsByLevel = new Map<string, ProfileAttempt[]>();
	for (const attempt of attempts) {
		const id = attempt.levelId.toHexString();
		const history = attemptsByLevel.get(id) ?? [];
		history.push(attempt);
		attemptsByLevel.set(id, history);
	}

	const solves: ProfileSolve[] = [];
	for (const record of visible) {
		if (record.status !== 'completed' || !record.completedAt) continue;
		const level = byId.get(record.levelId.toHexString())!;
		const history = firstSolveHistory(
			record,
			attemptsByLevel.get(record.levelId.toHexString()) ?? []
		);
		const started = record.startedAt?.getTime() ?? history?.started;
		const completed = record.completedAt.getTime();
		solves.push({
			slug: level.slug,
			title: level.title,
			attempts: knownAttemptCount(record.solveAttemptCount)
				? record.solveAttemptCount
				: (history?.attempts ?? null),
			seconds:
				started !== undefined && completed >= started
					? Math.round((completed - started) / 1000)
					: null,
			completedAt: record.completedAt.toISOString()
		});
	}
	solves.sort((a, b) => a.completedAt.localeCompare(b.completedAt));

	const known = solves.flatMap((solve) => (solve.attempts === null ? [] : [solve.attempts]));
	return {
		completed: solves.length,
		inProgress: visible.filter((record) => record.status === 'in_progress').length,
		total: levels.length,
		checks: visible.reduce((sum, record) => sum + (record.attemptCount ?? 0), 0),
		averageAttempts:
			known.length > 0
				? Math.round((known.reduce((a, b) => a + b, 0) / known.length) * 10) / 10
				: null,
		solves
	};
}

/** Loads one user's profile statistics and recovers legacy first-solve scores (#35). */
export async function getProfileStats(
	levels: Pick<Collection<Level>, 'find'>,
	progress: Pick<Collection<UserLevelProgress>, 'find'>,
	userId: string,
	attempts?: Pick<Collection<LevelAttempt>, 'find'>
): Promise<ProfileStats> {
	const [published, records] = await Promise.all([
		levels
			.find({ published: true }, { projection: { _id: 1, slug: 1, title: 1 } })
			.toArray() as Promise<LevelInfo[]>,
		progress
			.find(
				{ userId },
				{
					projection: {
						_id: 0,
						levelId: 1,
						status: 1,
						attemptCount: 1,
						startedAt: 1,
						completedAt: 1,
						solveAttemptCount: 1
					}
				}
			)
			.toArray() as Promise<ProgressRecord[]>
	]);
	const publishedIds = new Set(published.map((level) => level._id.toHexString()));
	const legacy = records.filter(
		(record) =>
			publishedIds.has(record.levelId.toHexString()) &&
			record.status === 'completed' &&
			record.completedAt &&
			(!knownAttemptCount(record.solveAttemptCount) || !record.startedAt)
	);
	// Only fetch histories that can fill missing scores, never source code or another user's data.
	const history =
		attempts && legacy.length > 0
			? ((await attempts
					.find(
						{ userId, levelId: { $in: legacy.map((record) => record.levelId) } },
						{ projection: { _id: 0, levelId: 1, accepted: 1, submittedAt: 1 } }
					)
					.toArray()) as ProfileAttempt[])
			: [];
	return summarizeProgress(published, records, history);
}
