#!/usr/bin/env node
/**
 * Single source of truth for Distill's Fixed Core size metric.
 *
 * Lean core: lean/Distill.lean and lean/Distill/**\/*.lean excluding
 *            Definitions/, Library/, and Levels/.
 * TS core:   the core typed-block document, editor, and Lean client modules.
 *
 * Ceiling: 13,000 lines (exits non-zero in CI if exceeded).
 */

import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
export const CEILING = 13000;

export const LEAN_EXCLUDED_DIRS = new Set(['Definitions', 'Library', 'Levels']);

export const TS_CORE_FILES = [
	'src/lib/document/hybridDocument.ts',
	'src/lib/document/types.ts',
	'src/lib/document/serialize.ts',
	'src/lib/document/reconcile.ts',
	'src/lib/document/project.ts',
	'src/lib/document/status.ts',
	'src/lib/editor/livePreview.ts',
	'src/lib/math/notationRegistry.ts',
	'src/lib/lean/client.ts',
	'src/lib/lean/diagnostics.ts',
	'src/lib/lean/language.ts',
	'src/lib/lean/results.ts',
	'src/lib/lean/semanticHighlight.ts',
	'src/lib/lean/unicode.ts'
];

function walkLeanCore(dir, relBase) {
	const results = [];
	for (const entry of fs.readdirSync(dir, { withFileTypes: true })) {
		const rel = path.posix.join(relBase, entry.name);
		const abs = path.join(dir, entry.name);
		if (entry.isDirectory()) {
			if (relBase === 'lean/Distill' && LEAN_EXCLUDED_DIRS.has(entry.name)) {
				continue;
			}
			results.push(...walkLeanCore(abs, rel));
		} else if (entry.isFile() && entry.name.endsWith('.lean')) {
			results.push(rel);
		}
	}
	return results;
}

export function getLeanCoreFiles() {
	const files = ['lean/Distill.lean', ...walkLeanCore(path.join(ROOT, 'lean/Distill'), 'lean/Distill')];
	return files.sort();
}

function countLines(relPath) {
	const abs = path.join(ROOT, relPath);
	if (!fs.existsSync(abs)) {
		throw new Error(`Missing core file: ${relPath}`);
	}
	const content = fs.readFileSync(abs, 'utf8');
	if (content.length === 0) return 0;
	const lines = content.split('\n');
	return content.endsWith('\n') ? lines.length - 1 : lines.length;
}

function main() {
	const leanFiles = getLeanCoreFiles();
	const tsFiles = [...TS_CORE_FILES];

	console.log('=== Lean Core ===');
	let leanTotal = 0;
	for (const f of leanFiles) {
		const n = countLines(f);
		leanTotal += n;
		console.log(`  ${String(n).padStart(5)}  ${f}`);
	}
	console.log(`  ${String(leanTotal).padStart(5)}  LEAN CORE TOTAL (${leanFiles.length} files)\n`);

	console.log('=== TypeScript Core ===');
	let tsTotal = 0;
	for (const f of tsFiles) {
		const n = countLines(f);
		tsTotal += n;
		console.log(`  ${String(n).padStart(5)}  ${f}`);
	}
	console.log(`  ${String(tsTotal).padStart(5)}  TS CORE TOTAL (${tsFiles.length} files)\n`);

	const total = leanTotal + tsTotal;
	const diff = CEILING - total;
	const pct = ((total / CEILING) * 100).toFixed(1);
	console.log('=== Fixed Core Summary ===');
	console.log(`  Lean Core : ${leanTotal}`);
	console.log(`  TS Core   : ${tsTotal}`);
	console.log(`  TOTAL     : ${total} / ${CEILING} (${pct}%, ${diff >= 0 ? `${diff} lines under ceiling` : `${-diff} lines OVER ceiling`})`);

	if (total > CEILING) {
		console.error(`ERROR: Fixed Core (${total} lines) exceeds ceiling (${CEILING} lines).`);
		process.exit(1);
	}
}

main();
