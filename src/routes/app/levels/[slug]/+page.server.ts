import { error } from '@sveltejs/kit';
import { ObjectId } from 'mongodb';
import { getLevels, getUserLevelProgresses } from '$lib/server/collections';
import { getNextLevelSlug, getPublishedLevelBySlug, type LevelPageData } from '$lib/server/levels';
import { loadTheoremLevelMap, type TheoremLevelRef } from '$lib/server/levelTheorems';
import { getLevelProgress, type LevelProgressSnapshot } from '$lib/server/progress';
import { getInitialCode } from '$lib/levels/initialCode';
import { findLockedLines } from '$lib/levels/lockedLines';
import type { PageServerLoad } from './$types';

export const load: PageServerLoad = async ({ locals, params }) => {
	const { userId } = locals.auth();
	if (!userId) {
		error(401, 'Unauthorized');
	}

	let level: LevelPageData | null;
	try {
		level = await getPublishedLevelBySlug(getLevels(), params.slug);
	} catch (err) {
		console.error('Loading level failed:', err);
		error(503, 'Could not load level');
	}
	if (!level) {
		error(404, 'Level not found');
	}

	let progress: LevelProgressSnapshot | null;
	try {
		progress = await getLevelProgress(getUserLevelProgresses(), userId, new ObjectId(level.id));
	} catch (err) {
		console.error('Loading level progress failed:', err);
		error(503, 'Could not load your progress');
	}

	// where "Next level" goes after completing this one. Not worth failing the page over
	let nextLevelSlug: string | null = null;
	try {
		nextLevelSlug = await getNextLevelSlug(getLevels(), level);
	} catch (err) {
		console.error('Finding the next level failed:', err);
	}

	// Maps cited library theorem names to the curriculum level that introduces them
	let theoremLevels: Record<string, TheoremLevelRef> = {};
	try {
		theoremLevels = await loadTheoremLevelMap(getLevels());
	} catch (err) {
		console.error('Loading theorem level map failed:', err);
	}

	const initialCode = getInitialCode(level, progress);
	return {
		level,
		initialCode,
		lockedLines: findLockedLines(level.starterCode, level.lockedLines, initialCode),
		// when the code was last saved, for the save indicator
		lastSavedAt: progress?.clientSavedAt?.getTime() ?? null,
		// the server's clock, so autosave timestamps match it even if the device clock is off
		serverNow: Date.now(),
		completed: progress?.status === 'completed',
		nextLevelSlug,
		theoremLevels
	};
};
