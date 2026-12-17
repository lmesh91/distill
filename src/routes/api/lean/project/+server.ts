import { json, error } from '@sveltejs/kit';
import type { RequestHandler } from './$types';
import { readdir, readFile, realpath, stat } from 'node:fs/promises';
import path from 'node:path';

export type ProjectFileNode = {
	name: string;
	path: string;
	kind: 'dir' | 'file';
	children?: ProjectFileNode[];
};

const LEAN_ROOT = path.resolve(process.cwd(), 'lean');
const IGNORED_DIRS = new Set(['.lake', '.git', 'node_modules', 'build']);
const MAX_FILE_BYTES = 1_048_576; // 1 MiB

async function walkLeanDir(absDir: string, relDir: string): Promise<ProjectFileNode[]> {
	const entries = await readdir(absDir, { withFileTypes: true });
	const nodes: ProjectFileNode[] = [];
	for (const entry of entries) {
		if (entry.name.startsWith('.') || IGNORED_DIRS.has(entry.name)) continue;
		const relPath = relDir ? `${relDir}/${entry.name}` : entry.name;
		const absPath = path.join(absDir, entry.name);
		if (entry.isDirectory()) {
			const children = await walkLeanDir(absPath, relPath);
			if (children.length > 0) {
				nodes.push({ name: entry.name, path: relPath, kind: 'dir', children });
			}
		} else if (entry.isFile() && entry.name.endsWith('.lean')) {
			nodes.push({ name: entry.name, path: relPath, kind: 'file' });
		}
	}
	nodes.sort((a, b) => {
		if (a.kind !== b.kind) return a.kind === 'dir' ? -1 : 1;
		return a.name.localeCompare(b.name);
	});
	return nodes;
}

function hasForbiddenSegment(relPath: string): boolean {
	const segments = relPath.split(/[\\/]+/);
	return segments.some(
		(seg) =>
			seg === '' || seg === '.' || seg === '..' || seg.startsWith('.') || IGNORED_DIRS.has(seg)
	);
}

export const GET: RequestHandler = async ({ url }) => {
	const requested = url.searchParams.get('path');
	if (!requested) {
		try {
			const tree = await walkLeanDir(LEAN_ROOT, '');
			return json({ projectName: 'Distill (lean/)', tree });
		} catch {
			return json({ projectName: 'Distill (lean/)', tree: [] });
		}
	}

	// Strictly prevent path traversal, hidden/ignored directories, and symlink escapes
	if (!requested.endsWith('.lean') || requested.includes('\0') || hasForbiddenSegment(requested)) {
		throw error(400, 'Invalid Lean file path');
	}
	const resolved = path.resolve(LEAN_ROOT, requested);
	if (resolved !== LEAN_ROOT && !resolved.startsWith(LEAN_ROOT + path.sep)) {
		throw error(403, 'Path outside Lean project root');
	}
	try {
		const [realRoot, realTarget] = await Promise.all([realpath(LEAN_ROOT), realpath(resolved)]);
		if (realTarget !== realRoot && !realTarget.startsWith(realRoot + path.sep)) {
			throw error(403, 'Symlink target outside Lean project root');
		}
		const info = await stat(realTarget);
		if (!info.isFile()) throw error(404, 'Not a file');
		if (info.size > MAX_FILE_BYTES) throw error(413, 'Lean file exceeds maximum allowed size');
		const content = await readFile(realTarget, 'utf8');
		return json({ path: requested, content });
	} catch (err) {
		if (err && typeof err === 'object' && 'status' in err) throw err;
		throw error(404, 'Lean file not found');
	}
};
