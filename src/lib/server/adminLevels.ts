import type { Collection, ObjectId } from 'mongodb';
import type { Level, LevelType } from '$lib/types/level';

/** Serializable summary of a level for the administrator dashboard (#39). */
export interface AdminLevelSummary {
	id: string;
	parentId: string | null;
	parentTitle: string | null;
	order: number;
	slug: string;
	title: string;
	type: LevelType;
	published: boolean;
	createdAt: string;
	updatedAt: string;
}

export type AdminLevelDoc = Pick<
	Level,
	'parentId' | 'order' | 'slug' | 'title' | 'type' | 'published' | 'createdAt' | 'updatedAt'
> & { _id: ObjectId };

/**
 * Converts level documents into sorted, serializable summaries for the admin dashboard.
 * Includes both enabled (published) and disabled levels, ordered by `order` then `slug`.
 */
export function summarizeAdminLevels(docs: AdminLevelDoc[]): AdminLevelSummary[] {
	const titleById = new Map(docs.map((doc) => [doc._id.toHexString(), doc.title]));

	return [...docs]
		.sort((a, b) => a.order - b.order || a.slug.localeCompare(b.slug))
		.map((doc) => {
			const parentId = doc.parentId?.toHexString() ?? null;
			return {
				id: doc._id.toHexString(),
				parentId,
				parentTitle: parentId ? (titleById.get(parentId) ?? null) : null,
				order: doc.order,
				slug: doc.slug,
				title: doc.title,
				type: doc.type,
				published: doc.published,
				createdAt: doc.createdAt.toISOString(),
				updatedAt: doc.updatedAt.toISOString()
			};
		});
}

/** Loads all existing Distill levels (enabled and disabled) for the administrator dashboard. */
export async function listAdminLevels(
	levels: Pick<Collection<Level>, 'find'>
): Promise<AdminLevelSummary[]> {
	const docs = (await levels
		.find(
			{},
			{
				projection: {
					_id: 1,
					parentId: 1,
					order: 1,
					slug: 1,
					title: 1,
					type: 1,
					published: 1,
					createdAt: 1,
					updatedAt: 1
				}
			}
		)
		.sort({ order: 1, slug: 1 })
		.toArray()) as AdminLevelDoc[];

	return summarizeAdminLevels(docs);
}
