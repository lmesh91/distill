import assert from 'node:assert/strict';
import { test } from 'node:test';
import { ObjectId } from 'mongodb';
import { listAdminLevels, summarizeAdminLevels, type AdminLevelDoc } from './adminLevels.ts';

type Levels = Parameters<typeof listAdminLevels>[0];

function makeLevel(overrides: Partial<AdminLevelDoc> = {}): AdminLevelDoc {
	return {
		_id: new ObjectId(),
		order: 1,
		slug: 'subset-rfl',
		title: 'Subset is reflexive',
		type: 'guided',
		published: true,
		createdAt: new Date('2026-10-01T12:00:00Z'),
		updatedAt: new Date('2026-10-15T18:30:00Z'),
		...overrides
	};
}

function fakeLevels(docs: AdminLevelDoc[]) {
	const findCalls: { filter: unknown; options: unknown }[] = [];
	const sortCalls: unknown[] = [];
	const levels = {
		find: (filter: unknown, options: unknown) => {
			findCalls.push({ filter, options });
			return {
				sort: (spec: unknown) => {
					sortCalls.push(spec);
					return {
						toArray: async () => docs
					};
				}
			};
		}
	} as unknown as Levels;
	return { levels, findCalls, sortCalls };
}

test('summarizeAdminLevels includes enabled and disabled levels, sorted by order then slug', () => {
	const root = makeLevel({ order: 1, slug: 'intro', title: 'Intro', published: true });
	const childB = makeLevel({
		parentId: root._id,
		order: 2,
		slug: 'b-level',
		title: 'B Level',
		type: 'hints',
		published: false
	});
	const childA = makeLevel({
		parentId: root._id,
		order: 2,
		slug: 'a-level',
		title: 'A Level',
		type: 'from-scratch',
		published: true
	});

	const result = summarizeAdminLevels([childB, root, childA]);

	assert.deepEqual(
		result.map((l) => l.slug),
		['intro', 'a-level', 'b-level']
	);
	assert.equal(result[0].parentId, null);
	assert.equal(result[0].parentTitle, null);
	assert.equal(result[1].parentId, root._id.toHexString());
	assert.equal(result[1].parentTitle, 'Intro');
	assert.equal(result[2].published, false);
	assert.equal(result[2].createdAt, '2026-10-01T12:00:00.000Z');
	assert.equal(result[2].updatedAt, '2026-10-15T18:30:00.000Z');
});

test('summarizeAdminLevels handles a parentId that is not in the loaded list', () => {
	const orphan = makeLevel({ parentId: new ObjectId(), slug: 'orphan', title: 'Orphan' });
	const [summary] = summarizeAdminLevels([orphan]);
	assert.equal(summary.parentId, orphan.parentId?.toHexString());
	assert.equal(summary.parentTitle, null);
});

test('listAdminLevels queries all levels without filtering by published', async () => {
	const enabled = makeLevel({ order: 1, slug: 'level-1', published: true });
	const disabled = makeLevel({ order: 2, slug: 'level-2', published: false });
	const { levels, findCalls, sortCalls } = fakeLevels([disabled, enabled]);

	const result = await listAdminLevels(levels);

	assert.equal(findCalls.length, 1);
	assert.deepEqual(findCalls[0].filter, {});
	assert.deepEqual(sortCalls, [{ order: 1, slug: 1 }]);
	assert.deepEqual(
		result.map((l) => ({ slug: l.slug, published: l.published })),
		[
			{ slug: 'level-1', published: true },
			{ slug: 'level-2', published: false }
		]
	);
});
