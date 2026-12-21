#!/usr/bin/env node
/**
 * Single source of truth for Distill's Fixed Core size metric.
 *
 * Counts non-blank, non-comment code lines across:
 *   1. Lean core:   lean/Distill.lean and lean/Distill/**\/*.lean excluding
 *                   Definitions/, Library/, and Levels/.
 *   2. TS core:     the core typed-block document, editor, and Lean client modules.
 *   3. Svelte core: the <script> sections of all .svelte components and routes under
 *                   src/lib/components and src/routes/app (markup and styles excluded).
 *
 * Line-width rule: any code line over 100 columns (with tabs expanded to 2 spaces)
 * counts as ceil(length / 100) lines, so compressing code onto long lines never
 * reduces the count. Blank lines and comments/docstrings are excluded (free).
 */

import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');

// Proposed re-based ceiling after adding Svelte <script> sections and excluding
// comments/blank lines (maintainer to review and set final value).
export const CEILING = 16500;
export const MAX_COLUMNS = 100;
export const TAB_WIDTH = 2;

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

export const SVELTE_CORE_DIRS = ['src/lib/components', 'src/routes/app'];

/**
 * Strip Lean `--` line comments and nested `/- ... -/` (including `/--` and `/-!`)
 * block comments while preserving newlines and string literals.
 */
export function stripLeanComments(source) {
	let out = '';
	let i = 0;
	const n = source.length;
	let blockDepth = 0;
	let inString = false;

	while (i < n) {
		const ch = source[i];
		const next = i + 1 < n ? source[i + 1] : '';

		if (blockDepth > 0) {
			if (ch === '/' && next === '-') {
				blockDepth += 1;
				i += 2;
			} else if (ch === '-' && next === '/') {
				blockDepth -= 1;
				i += 2;
			} else if (ch === '\n') {
				out += '\n';
				i += 1;
			} else {
				i += 1;
			}
		} else if (inString) {
			out += ch;
			if (ch === '\\' && i + 1 < n) {
				out += next;
				i += 2;
			} else if (ch === '"') {
				inString = false;
				i += 1;
			} else {
				i += 1;
			}
		} else {
			if (ch === '"') {
				inString = true;
				out += ch;
				i += 1;
			} else if (ch === '/' && next === '-') {
				blockDepth = 1;
				i += 2;
			} else if (ch === '-' && next === '-') {
				while (i < n && source[i] !== '\n') {
					i += 1;
				}
			} else {
				out += ch;
				i += 1;
			}
		}
	}
	return out;
}

/**
 * Strip TypeScript/JavaScript `//` line comments and `/* ... *\/` (including JSDoc)
 * block comments while preserving newlines, strings, template literals (`${...}`),
 * and regex literals (including `[...]` character classes).
 */
export function stripTsComments(source) {
	let out = '';
	let i = 0;
	const n = source.length;
	let inBlock = false;
	let inQuote = null; // "'" | '"' | '`'
	const templateBraceDepths = [];
	let lastToken = ''; // last non-ws/comment token char or keyword for regex-literal detection

	const canStartRegex = () => {
		if (!lastToken) return true;
		if ('([{:;,=!?&|+-*%^~<>'.includes(lastToken)) return true;
		return /^(return|case|throw|in|of|typeof|void|delete|new|else|do|yield|await)$/.test(
			lastToken
		);
	};

	while (i < n) {
		const ch = source[i];
		const next = i + 1 < n ? source[i + 1] : '';

		if (inBlock) {
			if (ch === '*' && next === '/') {
				inBlock = false;
				i += 2;
			} else if (ch === '\n') {
				out += '\n';
				i += 1;
			} else {
				i += 1;
			}
		} else if (inQuote !== null) {
			out += ch;
			if (ch === '\\' && i + 1 < n) {
				out += next;
				i += 2;
			} else if (inQuote === '`' && ch === '$' && next === '{') {
				out += next;
				templateBraceDepths.push(1);
				inQuote = null;
				lastToken = '{';
				i += 2;
			} else if (ch === inQuote) {
				inQuote = null;
				lastToken = '"';
				i += 1;
			} else {
				i += 1;
			}
		} else {
			if (ch === '/' && next === '/') {
				while (i < n && source[i] !== '\n') {
					i += 1;
				}
			} else if (ch === '/' && next === '*') {
				inBlock = true;
				i += 2;
			} else if (ch === '/' && canStartRegex()) {
				// Scan regex literal /.../flags, respecting \ escapes and [...] character classes
				out += ch;
				i += 1;
				let inClass = false;
				while (i < n && source[i] !== '\n') {
					const rc = source[i];
					out += rc;
					if (rc === '\\' && i + 1 < n && source[i + 1] !== '\n') {
						out += source[i + 1];
						i += 2;
						continue;
					}
					if (rc === '[') inClass = true;
					else if (rc === ']') inClass = false;
					else if (rc === '/' && !inClass) {
						i += 1;
						break;
					}
					i += 1;
				}
				while (i < n && /[a-zA-Z]/.test(source[i])) {
					out += source[i];
					i += 1;
				}
				lastToken = '/';
			} else if (ch === "'" || ch === '"' || ch === '`') {
				inQuote = ch;
				out += ch;
				i += 1;
			} else if (ch === '{' && templateBraceDepths.length > 0) {
				templateBraceDepths[templateBraceDepths.length - 1] += 1;
				out += ch;
				lastToken = '{';
				i += 1;
			} else if (ch === '}' && templateBraceDepths.length > 0) {
				templateBraceDepths[templateBraceDepths.length - 1] -= 1;
				out += ch;
				if (templateBraceDepths[templateBraceDepths.length - 1] === 0) {
					templateBraceDepths.pop();
					inQuote = '`';
				} else {
					lastToken = '}';
				}
				i += 1;
			} else {
				out += ch;
				if (/[a-zA-Z0-9_$]/.test(ch)) {
					let j = i + 1;
					while (j < n && /[a-zA-Z0-9_$]/.test(source[j])) {
						out += source[j];
						j += 1;
					}
					lastToken = source.slice(i, j);
					i = j;
				} else {
					if (!/\s/.test(ch)) {
						lastToken = ch;
					}
					i += 1;
				}
			}
		}
	}
	return out;
}

/**
 * Extract the contents of all `<script ...>...</script>` blocks from a Svelte file.
 * Markup and `<style>` blocks are excluded.
 */
export function extractSvelteScripts(source) {
	const blocks = [];
	const re = /<script\b[^>]*>([\s\S]*?)<\/script>/gi;
	let match;
	while ((match = re.exec(source)) !== null) {
		blocks.push(match[1]);
	}
	return blocks.join('\n');
}

/**
 * Count effective code lines in comment-stripped source text.
 * Blank lines are excluded; any code line exceeding MAX_COLUMNS counts as
 * ceil(columnWidth / MAX_COLUMNS) lines.
 */
export function countCodeLines(stripped) {
	let effective = 0;
	let physical = 0;
	let wrappedExtra = 0;
	const tabSpaces = ' '.repeat(TAB_WIDTH);

	for (const line of stripped.split('\n')) {
		const trimmedRight = line.replace(/\r$/, '').trimEnd();
		if (trimmedRight.trim().length === 0) continue;
		physical += 1;
		const colLen = trimmedRight.replace(/\t/g, tabSpaces).length;
		const weight = Math.max(1, Math.ceil(colLen / MAX_COLUMNS));
		effective += weight;
		if (weight > 1) {
			wrappedExtra += weight - 1;
		}
	}
	return { effective, physical, wrappedExtra };
}

function walkFiles(dir, relBase, ext, excludedTopDirs = null) {
	if (!fs.existsSync(dir)) return [];
	const results = [];
	for (const entry of fs.readdirSync(dir, { withFileTypes: true })) {
		const rel = path.posix.join(relBase, entry.name);
		const abs = path.join(dir, entry.name);
		if (entry.isDirectory()) {
			if (excludedTopDirs && excludedTopDirs.has(entry.name)) {
				continue;
			}
			results.push(...walkFiles(abs, rel, ext, null));
		} else if (entry.isFile() && entry.name.endsWith(ext)) {
			results.push(rel);
		}
	}
	return results;
}

export function getLeanCoreFiles() {
	const files = [
		'lean/Distill.lean',
		...walkFiles(path.join(ROOT, 'lean/Distill'), 'lean/Distill', '.lean', LEAN_EXCLUDED_DIRS)
	];
	return files.sort();
}

export function getSvelteCoreFiles() {
	const files = [];
	for (const dir of SVELTE_CORE_DIRS) {
		files.push(...walkFiles(path.join(ROOT, dir), dir, '.svelte'));
	}
	return files.sort();
}

export function measureFile(relPath, kind) {
	const abs = path.join(ROOT, relPath);
	if (!fs.existsSync(abs)) {
		throw new Error(`Missing core file: ${relPath}`);
	}
	const content = fs.readFileSync(abs, 'utf8');
	let stripped;
	if (kind === 'lean') {
		stripped = stripLeanComments(content);
	} else if (kind === 'svelte') {
		stripped = stripTsComments(extractSvelteScripts(content));
	} else {
		stripped = stripTsComments(content);
	}
	return countCodeLines(stripped);
}

function printSection(title, files, kind) {
	console.log(`=== ${title} ===`);
	let effectiveTotal = 0;
	let physicalTotal = 0;
	let wrappedTotal = 0;
	for (const f of files) {
		const { effective, physical, wrappedExtra } = measureFile(f, kind);
		effectiveTotal += effective;
		physicalTotal += physical;
		wrappedTotal += wrappedExtra;
		const suffix = wrappedExtra > 0 ? `  (+${wrappedExtra} over-${MAX_COLUMNS}col)` : '';
		console.log(`  ${String(effective).padStart(5)}  ${f}${suffix}`);
	}
	const wrapNote = wrappedTotal > 0 ? `, +${wrappedTotal} over-${MAX_COLUMNS}col` : '';
	console.log(
		`  ${String(effectiveTotal).padStart(5)}  ${title.toUpperCase()} TOTAL (${files.length} files, ${physicalTotal} code lines${wrapNote})\n`
	);
	return { effectiveTotal, physicalTotal, wrappedTotal };
}

function main() {
	const lean = printSection('Lean Core', getLeanCoreFiles(), 'lean');
	const ts = printSection('TypeScript Core', [...TS_CORE_FILES], 'ts');
	const svelte = printSection('Svelte Script Core', getSvelteCoreFiles(), 'svelte');

	const total = lean.effectiveTotal + ts.effectiveTotal + svelte.effectiveTotal;
	const physicalTotal = lean.physicalTotal + ts.physicalTotal + svelte.physicalTotal;
	const wrappedTotal = lean.wrappedTotal + ts.wrappedTotal + svelte.wrappedTotal;
	const diff = CEILING - total;
	const pct = ((total / CEILING) * 100).toFixed(1);

	console.log('=== Fixed Core Summary (code lines, comments/blanks excluded, >100col wrapped) ===');
	console.log(`  Lean Core          : ${lean.effectiveTotal}`);
	console.log(`  TS Core            : ${ts.effectiveTotal}`);
	console.log(`  Svelte Script Core : ${svelte.effectiveTotal}`);
	console.log(
		`  TOTAL              : ${total} / ${CEILING} (${pct}%, ${diff >= 0 ? `${diff} lines under ceiling` : `${-diff} lines OVER ceiling`})`
	);
	console.log(`  (physical code lines: ${physicalTotal}, over-${MAX_COLUMNS}col penalty: +${wrappedTotal})`);

	if (total > CEILING) {
		console.error(`ERROR: Fixed Core (${total} lines) exceeds ceiling (${CEILING} lines).`);
		process.exit(1);
	}
}

const isMain = process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url);
if (isMain) {
	main();
}
