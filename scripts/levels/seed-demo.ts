/**
 * Writes the demo levels (demo.ts) to the `levels` collection, matching them by slug: new levels
 * are inserted and existing ones are updated in place, so progress and attempts keep their ids.
 * The demo levels are orders 1–6 among the root levels; other root levels are left where they are.
 *
 *   node --env-file=.env scripts/levels/seed-demo.ts
 */
import { MongoClient } from 'mongodb';
import { demoLevels } from './demo.ts';

if (!process.env.MONGODB_URI) throw new Error('MONGODB_URI is not set');
const client = new MongoClient(process.env.MONGODB_URI);
try {
	const levels = client.db(process.env.MONGODB_DB ?? 'distill').collection('levels');
	const now = new Date();
	const result = await levels.bulkWrite(
		demoLevels.map(({ level }) => ({
			updateOne: {
				filter: { slug: level.slug },
				update: { $set: { ...level, updatedAt: now }, $setOnInsert: { createdAt: now } },
				upsert: true
			}
		}))
	);
	console.log(`demo levels: ${result.upsertedCount} inserted, ${result.modifiedCount} updated`);
} finally {
	await client.close();
}
