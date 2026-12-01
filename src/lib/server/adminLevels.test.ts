import assert from 'node:assert/strict';
import { test } from 'node:test';
import { ObjectId } from 'mongodb';
import {
	listAdminLevels,
	setLevelPublished,
	summarizeAdminLevels,
	type AdminLevelDoc
} from './adminLevels.ts';

type Levels = Parameters<typeof listAdminLevels>[0];
type MutableLevels = Parameters<typeof setLevelPublished>[0];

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

function fakeMutableLevels(updated: unknown) {
	const calls: { filter: unknown; update: unknown; options: unknown }[] = [];
	const levels = {
		findOneAndUpdate: async (filter: unknown, update: unknown, options: unknown) => {
			calls.push({ filter, update, options });
			return updated;
		}
	} as unknown as MutableLevels;
	return { levels, calls };
}

test('setLevelPublished disables an enabled level and updates updatedAt', async () => {
	const id = new ObjectId();
	const now = new Date('2026-11-28T03:00:00Z');
	const { levels, calls } = fakeMutableLevels({
		_id: id,
		slug: 'subset-rfl',
		title: 'Subset is reflexive',
		published: false
	});

	const result = await setLevelPublished(levels, id.toHexString(), false, now);

	assert.equal(calls.length, 1);
	assert.deepEqual(calls[0].filter, { _id: id });
	assert.deepEqual(calls[0].update, { $set: { published: false, updatedAt: now } });
	assert.deepEqual(result, {
		ok: true,
		id: id.toHexString(),
		slug: 'subset-rfl',
		title: 'Subset is reflexive',
		published: false
	});
});

test('setLevelPublished enables a disabled level without deleting it', async () => {
	const id = new ObjectId();
	const now = new Date('2026-11-28T03:05:00Z');
	const { levels, calls } = fakeMutableLevels({
		_id: id,
		slug: 'draft-level',
		title: 'Draft Level',
		published: true
	});

	const result = await setLevelPublished(levels, id.toHexString(), true, now);

	assert.equal(calls.length, 1);
	assert.deepEqual(calls[0].update, { $set: { published: true, updatedAt: now } });
	assert.deepEqual(result, {
		ok: true,
		id: id.toHexString(),
		slug: 'draft-level',
		title: 'Draft Level',
		published: true
	});
});

test('setLevelPublished rejects invalid ids without hitting the database', async () => {
	const { levels, calls } = fakeMutableLevels(null);

	const result = await setLevelPublished(levels, 'not-an-object-id', false);

	assert.equal(calls.length, 0);
	assert.deepEqual(result, { ok: false, reason: 'invalid_id' });
});

test('setLevelPublished returns not_found when the level does not exist', async () => {
	const id = new ObjectId();
	const { levels, calls } = fakeMutableLevels(null);

	const result = await setLevelPublished(levels, id.toHexString(), true);

	assert.equal(calls.length, 1);
	assert.deepEqual(result, { ok: false, reason: 'not_found' });
});
