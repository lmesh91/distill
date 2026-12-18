/**
 * Frontend document engine for English-first authoring in `/app/lean`:
 * - Clean blank starter document & title -> Lean identifier slugification
 * - Mid-document block insertion, declaration deletion, statement/passage replacement,
 *   comment/string-safe symbol renaming, and mid-proof step insertion
 * - Stable `NodeId`, monotonic `DocumentRevision`, and `CorrespondenceMap` provenance tracking
 * - Pure undo/redo history stack + stateful `UndoRedoManager`
 * - Safe localStorage persistence under `distill.sandbox.doc.v1`
 * - `composeAuthoritativeDecl`: delegates to Lean's authoritative `Distill.composeEnglishDecl` RPC
 *   whenever connected, with minimal `@internal` offline fallback scaffolding only when disconnected.
 */

import type { AuthoredOverlay, ComposeDeclParams, ComposeDeclResult, ProvenanceRecord } from './client';

export const SANDBOX_STORAGE_KEY = 'distill.sandbox.doc.v1';

export const BLANK_DEMO_DOCUMENT = `import Distill
open Distill

/-!
# Untitled Document

Write your mathematical exposition, definitions, lemmas, and theorems below.
-/
`;

export type LangMode = 'both' | 'english' | 'lean';

/** Stable opaque identifier per authored declaration (`decl_<n>`) or proof step (`step_<n>`). */
export type NodeId = string;

/** Monotonically increasing revision counter for the authored document. */
export type DocumentRevision = number;

export type StepCorrespondenceStatus =
	| 'verified'
	| 'unverified_reword'
	| 'disputed'
	| 'stale'
	| 'error'
	| 'ambiguous'
	| 'pending';

export type StepCorrespondence = {
	nodeId: NodeId;
	documentRevision: DocumentRevision;
	authoredText: string;
	authoredSpan: { start: number; end: number };
	leanRange: { startLine: number; endLine: number };
	parsedKind: string;
	status: StepCorrespondenceStatus;
	declName?: string;
};

export type CorrespondenceMap = Record<string, StepCorrespondence>;

export type CorrespondenceContext = {
	correspondence?: CorrespondenceMap;
	documentRevision?: DocumentRevision;
};

export type DocumentSnapshot = {
	code: string;
	title: string;
	documentRevision?: DocumentRevision;
	correspondence?: CorrespondenceMap;
};

export type HistoryState = {
	past: DocumentSnapshot[];
	present: DocumentSnapshot;
	future: DocumentSnapshot[];
	maxSize: number;
	/** Monotonic revision counter that advances on every edit, undo, and redo. */
	revision: DocumentRevision;
};

export type PersistedSandboxDocument = {
	code: string;
	title: string;
	langMode: LangMode;
	documentRevision?: DocumentRevision;
	correspondence?: CorrespondenceMap;
	codeHash?: string;
	savedAt: string;
};

export type StorageLike = Pick<Storage, 'getItem' | 'setItem' | 'removeItem'>;

export type ComposeDeclRpc = (params: ComposeDeclParams) => Promise<ComposeDeclResult | null>;

export type AuthoritativeDeclResult = ComposeDeclResult & {
	source: 'lean-rpc' | 'offline-fallback';
};

const LEAN_RESERVED_KEYWORDS = new Set([
	'theorem', 'lemma', 'def', 'definition', 'structure', 'inductive', 'where', 'by',
	'import', 'open', 'let', 'in', 'have', 'show', 'fun', 'match', 'with', 'if',
	'then', 'else', 'do', 'return', 'for', 'section', 'namespace', 'end', 'axiom',
	'example', 'class', 'instance', 'sorry', 'Prop', 'Type', 'Sort', 'abbrev',
	'variable', 'universe', 'private', 'protected', 'noncomputable', 'partial',
	'unsafe', 'mutual', 'set_option'
]);

const PROOF_ROLES = new Set(['theorem', 'lemma', 'proposition', 'corollary', 'example']);

function escapeRegExp(str: string): string {
	return str.replace(/[.*+?^${}()|[\]\\]/g, '\\$&');
}

function normalizeNewlines(text: string): string {
	return text.replace(/\r\n/g, '\n');
}

function ensureTrailingNewline(text: string): string {
	return text.endsWith('\n') ? text : `${text}\n`;
}

function isIdentChar(ch: string | undefined): boolean {
	return ch !== undefined && /[A-Za-z0-9_']/.test(ch);
}

function identifierExistsInCode(code: string, ident: string): boolean {
	const re = new RegExp(`(?<![A-Za-z0-9_'])${escapeRegExp(ident)}(?![A-Za-z0-9_'])`);
	return re.test(code);
}

/**
 * Single shared Lean lexer pass that distinguishes executable Lean code from line comments
 * (`-- ...`), nested block comments (`/- ... -/`), string literals (`"..."`), and optionally
 * `import`/`open` header lines. Used by both `renameSymbolInDocument` and offline symbol scanning.
 */
function transformLeanCodeOutsideCommentsAndStrings(
	code: string,
	opts: { skipImportOpen?: boolean; stripIgnored?: boolean },
	onCodeSlice?: (slice: string) => string
): string {
	const normalized = normalizeNewlines(code);
	const n = normalized.length;
	let out = '';
	let codeBuf = '';
	let i = 0;
	let blockDepth = 0;
	let inLine = false;
	let inString = false;
	let lineStart = true;
	let skipLine = false;

	const flushCode = () => {
		if (!codeBuf) return;
		out += onCodeSlice ? onCodeSlice(codeBuf) : codeBuf;
		codeBuf = '';
	};
	const emitIgnored = (s: string) => {
		if (!opts.stripIgnored) out += s;
	};

	while (i < n) {
		const ch = normalized[i];
		const next = normalized[i + 1];

		if (ch === '\n') {
			flushCode();
			out += ch;
			i += 1;
			inLine = false;
			lineStart = true;
			skipLine = false;
			continue;
		}
		if (inLine) {
			emitIgnored(ch);
			i += 1;
			continue;
		}
		if (inString) {
			if (ch === '\\' && i + 1 < n) {
				emitIgnored(ch + normalized[i + 1]);
				i += 2;
				continue;
			}
			emitIgnored(ch);
			if (ch === '"') inString = false;
			i += 1;
			continue;
		}
		if (blockDepth > 0) {
			if (ch === '/' && next === '-') {
				blockDepth += 1;
				emitIgnored('/-');
				i += 2;
			} else if (ch === '-' && next === '/') {
				blockDepth -= 1;
				emitIgnored('-/');
				i += 2;
			} else {
				emitIgnored(ch);
				i += 1;
			}
			continue;
		}
		if (lineStart) {
			if (ch === ' ' || ch === '\t') {
				codeBuf += ch;
				i += 1;
				continue;
			}
			lineStart = false;
			if (opts.skipImportOpen && /^(import|open)\b/.test(normalized.slice(i))) {
				flushCode();
				skipLine = true;
			}
		}
		if (skipLine) {
			emitIgnored(ch);
			i += 1;
			continue;
		}
		if (ch === '-' && next === '-') {
			flushCode();
			inLine = true;
			emitIgnored('--');
			i += 2;
			continue;
		}
		if (ch === '/' && next === '-') {
			flushCode();
			blockDepth = 1;
			emitIgnored('/-');
			i += 2;
			continue;
		}
		if (ch === '"') {
			flushCode();
			inString = true;
			emitIgnored(ch);
			i += 1;
			continue;
		}
		codeBuf += ch;
		i += 1;
	}
	flushCode();
	return out;
}

// ---------------------------------------------------------------------------
// Correspondence & Provenance (`NodeId` + `DocumentRevision` + `CorrespondenceMap`)
// ---------------------------------------------------------------------------

export function createNodeId(kind: 'decl' | 'step', sequence: number): NodeId {
	return `${kind}_${sequence}`;
}

export function nextNodeSequence(correspondence?: CorrespondenceMap): number {
	if (!correspondence) return 1;
	let max = 0;
	for (const id of Object.keys(correspondence)) {
		const m = id.match(/^(?:decl|step)_(\d+)$/);
		if (m) max = Math.max(max, Number(m[1]));
	}
	return max + 1;
}

export function cloneCorrespondenceMap(map?: CorrespondenceMap): CorrespondenceMap {
	if (!map) return {};
	const out: CorrespondenceMap = {};
	for (const [k, v] of Object.entries(map)) {
		out[k] = {
			...v,
			authoredSpan: { ...v.authoredSpan },
			leanRange: { ...v.leanRange }
		};
	}
	return out;
}

export function upsertCorrespondence(
	map: CorrespondenceMap,
	entry: StepCorrespondence
): CorrespondenceMap {
	const next = cloneCorrespondenceMap(map);
	next[entry.nodeId] = {
		...entry,
		authoredSpan: { ...entry.authoredSpan },
		leanRange: { ...entry.leanRange }
	};
	return next;
}

function mapProvenanceStatus(prov: ProvenanceRecord): StepCorrespondenceStatus {
	if (prov.verified || prov.status === 'verified') return 'verified';
	if (prov.status === 'ambiguous') return 'ambiguous';
	if (prov.status === 'error' || prov.status === 'rejected' || prov.status === 'unresolved') {
		return 'error';
	}
	if (prov.status === 'stale') return 'stale';
	return 'pending';
}

export function applyProvenanceToCorrespondence(
	map: CorrespondenceMap,
	provenance: ProvenanceRecord,
	authoredText: string,
	declName?: string
): CorrespondenceMap {
	return upsertCorrespondence(map, {
		nodeId: provenance.nodeId,
		documentRevision: provenance.documentRevision,
		authoredText,
		authoredSpan: { start: provenance.authoredSpanStart, end: provenance.authoredSpanEnd },
		leanRange: { startLine: provenance.leanStartLine, endLine: provenance.leanEndLine },
		parsedKind: provenance.parsedKind || 'step',
		status: mapProvenanceStatus(provenance),
		...(declName ? { declName } : {})
	});
}

export function findCorrespondenceAtLine(
	map: CorrespondenceMap,
	line: number,
	declName?: string
): StepCorrespondence | null {
	let best: StepCorrespondence | null = null;
	for (const entry of Object.values(map)) {
		if (declName && entry.declName && entry.declName !== declName) continue;
		if (line >= entry.leanRange.startLine && line <= entry.leanRange.endLine) {
			if (
				!best ||
				entry.leanRange.endLine - entry.leanRange.startLine <=
					best.leanRange.endLine - best.leanRange.startLine
			) {
				best = entry;
			}
		}
	}
	return best;
}

/**
 * Reconciles `CorrespondenceMap` across a line-range edit `[startLine, endLine]` replaced by
 * `newLineCount` lines (for pure insertions before `startLine`, pass `endLine = startLine - 1`).
 * - Nodes strictly before `startLine` are preserved untouched.
 * - Nodes intersecting `[startLine, endLine]` are either removed (`removeIntersecting`) or marked `'stale'`.
 * - Nodes after `endLine` are shifted by `delta`, and marked `'stale'` when `markDownstreamStale` is true.
 */
export function reconcileCorrespondenceOnRangeEdit(
	map: CorrespondenceMap | undefined,
	startLine: number,
	endLine: number,
	newLineCount: number,
	nextRevision: DocumentRevision,
	opts?: { removeIntersecting?: boolean; markDownstreamStale?: boolean }
): { correspondence: CorrespondenceMap; invalidatedIds: NodeId[]; removedIds: NodeId[] } {
	const removed = endLine >= startLine ? endLine - startLine + 1 : 0;
	const delta = newLineCount - removed;
	const next: CorrespondenceMap = {};
	const invalidatedIds: NodeId[] = [];
	const removedIds: NodeId[] = [];

	if (!map) return { correspondence: next, invalidatedIds, removedIds };

	for (const [id, entry] of Object.entries(map)) {
		const { startLine: s, endLine: e } = entry.leanRange;
		// Strictly before the edit
		if (e < startLine) {
			next[id] = {
				...entry,
				authoredSpan: { ...entry.authoredSpan },
				leanRange: { startLine: s, endLine: e }
			};
			continue;
		}
		// Intersecting a replaced/deleted range
		if (removed > 0 && s <= endLine && e >= startLine) {
			if (opts?.removeIntersecting) {
				removedIds.push(id);
				continue;
			}
			invalidatedIds.push(id);
			next[id] = {
				...entry,
				documentRevision: nextRevision,
				status: 'stale',
				authoredSpan: { ...entry.authoredSpan },
				leanRange: {
					startLine: Math.min(s, startLine),
					endLine: Math.max(startLine, e + delta)
				}
			};
			continue;
		}
		// Strictly after the edit (or at/after pure insertion point)
		const shiftedStart = Math.max(0, s + delta);
		const shiftedEnd = Math.max(shiftedStart, e + delta);
		const markStale = Boolean(opts?.markDownstreamStale);
		if (markStale) invalidatedIds.push(id);
		next[id] = {
			...entry,
			documentRevision: markStale ? nextRevision : entry.documentRevision,
			status: markStale ? 'stale' : entry.status,
			authoredSpan: { ...entry.authoredSpan },
			leanRange: { startLine: shiftedStart, endLine: shiftedEnd }
		};
	}

	return { correspondence: next, invalidatedIds, removedIds };
}

/** Lightweight FNV-1a 32-bit hash for validating persisted correspondence against Lean code. */
export function computeCodeHash(code: string): string {
	const normalized = normalizeNewlines(code);
	let hash = 0x811c9dc5;
	for (let i = 0; i < normalized.length; i++) {
		hash ^= normalized.charCodeAt(i);
		hash = Math.imul(hash, 0x01000193);
	}
	return (hash >>> 0).toString(16).padStart(8, '0');
}

/**
 * Derives the wire `AuthoredOverlay[]` array purely from `CorrespondenceMap` entries
 * representing live authored proof steps (`parsedKind === 'step' && status !== 'stale'`).
 */
export function deriveAuthoredOverlays(map?: CorrespondenceMap): AuthoredOverlay[] {
	if (!map) return [];
	const overlays: AuthoredOverlay[] = [];
	for (const entry of Object.values(map)) {
		if (entry.parsedKind !== 'step') continue;
		if (entry.status === 'stale' || entry.status === 'error') continue;
		const text = entry.authoredText.trim();
		if (!text) continue;
		const { startLine, endLine } = entry.leanRange;
		if (!Number.isInteger(startLine) || !Number.isInteger(endLine) || startLine < 0 || endLine < startLine) {
			continue;
		}
		const correspondence: AuthoredOverlay['correspondence'] =
			entry.status === 'unverified_reword'
				? 'unverified_reword'
				: entry.status === 'disputed'
					? 'disputed'
					: 'verified';
		overlays.push({
			nodeId: entry.nodeId,
			leanStartLine: startLine,
			leanEndLine: endLine,
			authoredText: entry.authoredText,
			correspondence
		});
	}
	overlays.sort(
		(a, b) =>
			a.leanStartLine - b.leanStartLine ||
			a.leanEndLine - b.leanEndLine ||
			a.nodeId.localeCompare(b.nodeId)
	);
	return overlays;
}

export function reconcileCorrespondenceOnRename(
	map: CorrespondenceMap | undefined,
	oldName: string,
	newName: string,
	nextRevision: DocumentRevision
): CorrespondenceMap {
	if (!map) return {};
	const next: CorrespondenceMap = {};
	const escaped = escapeRegExp(oldName);
	const nameRe = new RegExp(`(?<![A-Za-z0-9_'\\\\])${escaped}(?![A-Za-z0-9_'])`, 'g');
	const qualifiedSuffix = `.${oldName}`;
	for (const [id, entry] of Object.entries(map)) {
		const exactDecl = entry.declName === oldName;
		const qualifiedDecl = Boolean(entry.declName && entry.declName.endsWith(qualifiedSuffix));
		const nextDeclName = exactDecl
			? newName
			: qualifiedDecl && entry.declName
				? `${entry.declName.slice(0, -oldName.length)}${newName}`
				: entry.declName;
		nameRe.lastIndex = 0;
		const mentionsSymbol = nameRe.test(entry.authoredText);
		const nextAuthoredText = mentionsSymbol
			? entry.authoredText.replace(nameRe, newName)
			: entry.authoredText;
		const touched = exactDecl || qualifiedDecl || mentionsSymbol;
		next[id] = {
			...entry,
			nodeId: entry.nodeId,
			declName: nextDeclName,
			authoredText: nextAuthoredText,
			documentRevision: touched ? nextRevision : entry.documentRevision,
			status: touched ? 'stale' : entry.status,
			authoredSpan: {
				start: entry.authoredSpan.start,
				end: mentionsSymbol ? nextAuthoredText.length : entry.authoredSpan.end
			},
			leanRange: { ...entry.leanRange }
		};
	}
	return next;
}

// ---------------------------------------------------------------------------
// Document Editing Primitives
// ---------------------------------------------------------------------------

/**
 * Converts an English title (e.g. `"Reflexivity of inclusion"`) into a clean,
 * valid Lean identifier (`reflexivity_of_inclusion`), avoiding collisions and keywords.
 */
export function slugifyTitleToIdent(
	title: string,
	fallback = 'statement',
	existingCode?: string
): string {
	const cleanSlug = (raw: string): string =>
		raw
			.normalize('NFKD')
			.replace(/[\u0300-\u036f]/g, '')
			.replace(/\$/g, ' ')
			.replace(/\\[A-Za-z]+/g, ' ')
			.toLowerCase()
			.replace(/[^a-z0-9]+/g, '_')
			.replace(/^_+|_+$/g, '')
			.replace(/_+/g, '_');

	let base = cleanSlug(title) || cleanSlug(fallback) || 'statement';
	if (/^[0-9]/.test(base)) {
		base = `${cleanSlug(fallback) || 'item'}_${base}`;
	}
	if (LEAN_RESERVED_KEYWORDS.has(base)) {
		base = `${base}_decl`;
	}
	if (!existingCode || !identifierExistsInCode(existingCode, base)) return base;

	let suffix = 2;
	while (identifierExistsInCode(existingCode, `${base}_${suffix}`)) {
		suffix += 1;
	}
	return `${base}_${suffix}`;
}

function extendPastAttachedCitation(lines: string[], endLine: number): number {
	let idx = endLine;
	if (idx + 1 < lines.length && /^\s*distill_citation\b/.test(lines[idx + 1])) {
		idx += 1;
		while (idx + 1 < lines.length && /^\s+\S/.test(lines[idx + 1])) {
			idx += 1;
		}
	}
	return idx;
}

/**
 * Inserts a new Lean block at the bottom (`afterLine === null`), top (`afterLine < 0`,
 * after `import`/`open`), or after a specific 0-based line. Advances `documentRevision`
 * and shifts downstream `CorrespondenceMap` entries when `ctx` is supplied.
 */
export function insertBlockAtLine(
	code: string,
	afterLine: number | null,
	leanSnippet: string,
	ctx?: CorrespondenceContext
): {
	code: string;
	insertedStartLine: number;
	addedLines: number;
	documentRevision: DocumentRevision;
	correspondence: CorrespondenceMap;
} {
	const normalizedCode = normalizeNewlines(code);
	const trimmedSnippet = normalizeNewlines(leanSnippet).trim();
	const baseRev = ctx?.documentRevision ?? 0;
	if (!trimmedSnippet) {
		return {
			code: normalizedCode,
			insertedStartLine: afterLine ?? 0,
			addedLines: 0,
			documentRevision: baseRev,
			correspondence: cloneCorrespondenceMap(ctx?.correspondence)
		};
	}

	const snippetLines = trimmedSnippet.split('\n');
	const oldLines = normalizedCode.length === 0 ? [] : normalizedCode.replace(/\n$/, '').split('\n');

	let nextLines: string[];
	let insertedStartLine: number;

	if (afterLine === null) {
		let lastNonEmpty = oldLines.length - 1;
		while (lastNonEmpty >= 0 && oldLines[lastNonEmpty].trim() === '') lastNonEmpty -= 1;
		const prefix = lastNonEmpty >= 0 ? oldLines.slice(0, lastNonEmpty + 1) : [];
		nextLines = prefix.length > 0 ? [...prefix, '', ...snippetLines] : [...snippetLines];
		insertedStartLine = prefix.length > 0 ? prefix.length + 1 : 0;
	} else if (afterLine < 0) {
		let headerEnd = -1;
		for (let i = 0; i < oldLines.length; i++) {
			const t = oldLines[i].trim();
			if (/^(import|open)\b/.test(t)) headerEnd = i;
			else if (t === '' && headerEnd >= 0) continue;
			else break;
		}
		const before = headerEnd >= 0 ? oldLines.slice(0, headerEnd + 1) : [];
		let restStart = headerEnd + 1;
		while (restStart < oldLines.length && oldLines[restStart].trim() === '') restStart += 1;
		const after = oldLines.slice(restStart);

		nextLines = before.length > 0 ? [...before, ''] : [];
		insertedStartLine = nextLines.length;
		nextLines.push(...snippetLines);
		if (after.length > 0) nextLines.push('', ...after);
	} else {
		const clampedAfter = Math.min(afterLine, Math.max(0, oldLines.length - 1));
		const effectiveAfter = extendPastAttachedCitation(oldLines, clampedAfter);
		const before = oldLines.slice(0, effectiveAfter + 1);
		let restStart = effectiveAfter + 1;
		while (restStart < oldLines.length && oldLines[restStart].trim() === '') restStart += 1;
		const after = oldLines.slice(restStart);

		nextLines = [...before];
		if (before.length > 0 && before[before.length - 1].trim() !== '') nextLines.push('');
		insertedStartLine = nextLines.length;
		nextLines.push(...snippetLines);
		if (after.length > 0) nextLines.push('', ...after);
	}

	const addedLines = nextLines.length - oldLines.length;
	const nextRevision = baseRev + 1;
	const { correspondence } = reconcileCorrespondenceOnRangeEdit(
		ctx?.correspondence,
		insertedStartLine,
		insertedStartLine - 1,
		Math.max(0, addedLines),
		nextRevision,
		{ markDownstreamStale: false }
	);

	return {
		code: ensureTrailingNewline(nextLines.join('\n')),
		insertedStartLine,
		addedLines,
		documentRevision: nextRevision,
		correspondence
	};
}

/**
 * Deletes a declaration or passage covering `[startLine, endLine]` (0-based inclusive),
 * including any attached `distill_citation`, removes deleted nodes from `CorrespondenceMap`,
 * and marks downstream nodes `'stale'` since they may depend on the deleted declaration.
 */
export function deleteDeclRange(
	code: string,
	startLine: number,
	endLine: number,
	ctx?: CorrespondenceContext
): {
	code: string;
	removedLines: number;
	actualRemovedStartLine: number;
	actualRemovedEndLine: number;
	documentRevision: DocumentRevision;
	correspondence: CorrespondenceMap;
} {
	const normalizedCode = normalizeNewlines(code);
	const oldLines = normalizedCode.replace(/\n$/, '').split('\n');
	const baseRev = ctx?.documentRevision ?? 0;
	if (oldLines.length === 0) {
		return {
			code: normalizedCode,
			removedLines: 0,
			actualRemovedStartLine: 0,
			actualRemovedEndLine: -1,
			documentRevision: baseRev,
			correspondence: cloneCorrespondenceMap(ctx?.correspondence)
		};
	}

	const start = Math.max(0, Math.min(startLine, oldLines.length - 1));
	const end = extendPastAttachedCitation(oldLines, Math.max(start, Math.min(endLine, oldLines.length - 1)));

	const before = oldLines.slice(0, start);
	const after = oldLines.slice(end + 1);
	let trimmedBefore = 0;
	while (before.length > 0 && before[before.length - 1].trim() === '') {
		before.pop();
		trimmedBefore += 1;
	}
	let trimmedAfter = 0;
	while (after.length > 0 && after[0].trim() === '') {
		after.shift();
		trimmedAfter += 1;
	}

	const nextLines: string[] = [...before];
	const insertedBlank = before.length > 0 && after.length > 0 ? 1 : 0;
	if (insertedBlank > 0) nextLines.push('');
	if (after.length > 0) nextLines.push(...after);

	let actualRemovedStartLine = start - trimmedBefore;
	let actualRemovedEndLine = end + trimmedAfter;
	let replacementLineCount = insertedBlank;
	if (insertedBlank === 1 && trimmedBefore > 0) {
		actualRemovedStartLine += 1;
		replacementLineCount = 0;
	} else if (insertedBlank === 1 && trimmedAfter > 0) {
		actualRemovedEndLine -= 1;
		replacementLineCount = 0;
	}
	const removedLines = oldLines.length - nextLines.length;
	const nextRevision = baseRev + 1;
	const { correspondence } = reconcileCorrespondenceOnRangeEdit(
		ctx?.correspondence,
		actualRemovedStartLine,
		actualRemovedEndLine,
		replacementLineCount,
		nextRevision,
		{ removeIntersecting: true, markDownstreamStale: true }
	);

	return {
		code: nextLines.length > 0 ? ensureTrailingNewline(nextLines.join('\n')) : '',
		removedLines,
		actualRemovedStartLine,
		actualRemovedEndLine,
		documentRevision: nextRevision,
		correspondence
	};
}

function splitHeaderAndProofBody(blockLines: string[]): {
	headerLines: string[];
	bodyLines: string[];
	trailingCitationLines: string[];
	isTacticProof: boolean;
} {
	let endIdx = blockLines.length;
	const trailingCitationLines: string[] = [];
	for (let i = blockLines.length - 1; i >= 0; i--) {
		if (/^\s*distill_citation\b/.test(blockLines[i])) {
			trailingCitationLines.unshift(...blockLines.slice(i, endIdx));
			endIdx = i;
			break;
		}
		if (blockLines[i].trim() !== '' && !/^\s+/.test(blockLines[i])) break;
	}
	const core = blockLines.slice(0, endIdx);
	while (core.length > 0 && core[core.length - 1].trim() === '') core.pop();

	for (let i = 0; i < core.length; i++) {
		const match = core[i].match(/^(.*?:\=\s*by)\b(.*)$/);
		if (match) {
			const headerLines = [...core.slice(0, i), match[1]];
			const inlineAfterBy = match[2].trim();
			const rest = core.slice(i + 1);
			const bodyLines = inlineAfterBy ? [`  ${inlineAfterBy}`, ...rest] : rest;
			return { headerLines, bodyLines, trailingCitationLines, isTacticProof: true };
		}
	}

	return { headerLines: core, bodyLines: [], trailingCitationLines, isTacticProof: false };
}

/**
 * Replaces a Passage, Note, Definition, or Concept in full, OR for a Theorem/Lemma
 * replaces ONLY its header (`theorem ... := by`) while preserving its existing proof body.
 * Marks modified & downstream correspondence entries `'stale'` and increments `documentRevision`.
 */
export function replaceDeclHeaderOrPassage(
	code: string,
	declRole: string,
	startLine: number,
	endLine: number,
	newLeanSnippet: string,
	ctx?: CorrespondenceContext
): { code: string; documentRevision: DocumentRevision; correspondence: CorrespondenceMap } {
	const normalizedCode = normalizeNewlines(code);
	const lines = normalizedCode.replace(/\n$/, '').split('\n');
	const nextRevision = (ctx?.documentRevision ?? 0) + 1;
	if (lines.length === 0) {
		return {
			code: ensureTrailingNewline(normalizeNewlines(newLeanSnippet).trim()),
			documentRevision: nextRevision,
			correspondence: cloneCorrespondenceMap(ctx?.correspondence)
		};
	}

	const start = Math.max(0, Math.min(startLine, lines.length - 1));
	const end = Math.max(start, Math.min(endLine, lines.length - 1));
	const effectiveEnd = extendPastAttachedCitation(lines, end);
	const newSnippetLines = normalizeNewlines(newLeanSnippet).trim().split('\n');

	let replacementLines: string[];
	let preservedTacticHeaderInfo: {
		existingHeaderEnd: number;
		headerDelta: number;
	} | null = null;
	if (!PROOF_ROLES.has(declRole.trim().toLowerCase())) {
		replacementLines = newSnippetLines;
	} else {
		const existingBlock = lines.slice(start, effectiveEnd + 1);
		const existing = splitHeaderAndProofBody(existingBlock);
		const incoming = splitHeaderAndProofBody(newSnippetLines);
		if (existing.isTacticProof) {
			const newHeader = [...incoming.headerLines];
			if (!incoming.isTacticProof && newHeader.length > 0) {
				const last = newHeader[newHeader.length - 1].replace(/:=\s*.*$/, '').trimEnd();
				newHeader[newHeader.length - 1] = `${last} := by`;
			}
			const preservedBody = existing.bodyLines.length > 0 ? existing.bodyLines : ['  sorry'];
			const citation =
				incoming.trailingCitationLines.length > 0
					? incoming.trailingCitationLines
					: existing.trailingCitationLines;
			replacementLines = [...newHeader, ...preservedBody, ...citation];
			preservedTacticHeaderInfo = {
				existingHeaderEnd: start + existing.headerLines.length - 1,
				headerDelta: newHeader.length - existing.headerLines.length
			};
		} else {
			const existingText = existingBlock.join('\n');
			const eqIdx = existingText.indexOf(':=');
			if (eqIdx >= 0 && incoming.isTacticProof) {
				const tail = existingText.slice(eqIdx);
				const incomingHeader = incoming.headerLines
					.join('\n')
					.replace(/\s*:=\s*by\s*$/, '')
					.trimEnd();
				replacementLines = `${incomingHeader} ${tail}`.split('\n');
			} else {
				replacementLines = newSnippetLines;
			}
		}
	}

	const nextLines = [
		...lines.slice(0, start),
		...replacementLines,
		...lines.slice(effectiveEnd + 1)
	];
	let correspondence: CorrespondenceMap;
	if (preservedTacticHeaderInfo && ctx?.correspondence) {
		const { existingHeaderEnd, headerDelta } = preservedTacticHeaderInfo;
		const totalDelta = replacementLines.length - (effectiveEnd - start + 1);
		const nextCorr: CorrespondenceMap = {};
		for (const [id, entry] of Object.entries(ctx.correspondence)) {
			const { startLine: s, endLine: e } = entry.leanRange;
			if (e < start) {
				nextCorr[id] = {
					...entry,
					authoredSpan: { ...entry.authoredSpan },
					leanRange: { startLine: s, endLine: e }
				};
			} else if (s > existingHeaderEnd && e <= effectiveEnd) {
				// Preserved proof-body step: shift by headerDelta and mark stale until Lean re-verifies
				const shiftedStart = Math.max(start, s + headerDelta);
				const shiftedEnd = Math.max(shiftedStart, e + headerDelta);
				nextCorr[id] = {
					...entry,
					documentRevision: nextRevision,
					status: 'stale',
					authoredSpan: { ...entry.authoredSpan },
					leanRange: { startLine: shiftedStart, endLine: shiftedEnd }
				};
			} else if (s <= effectiveEnd && e >= start) {
				// Header / enclosing declaration
				nextCorr[id] = {
					...entry,
					documentRevision: nextRevision,
					status: 'stale',
					authoredSpan: { ...entry.authoredSpan },
					leanRange: {
						startLine: Math.min(s, start),
						endLine: Math.max(start, e + totalDelta)
					}
				};
			} else {
				// Strictly downstream declarations/steps
				const shiftedStart = Math.max(0, s + totalDelta);
				const shiftedEnd = Math.max(shiftedStart, e + totalDelta);
				nextCorr[id] = {
					...entry,
					documentRevision: nextRevision,
					status: 'stale',
					authoredSpan: { ...entry.authoredSpan },
					leanRange: { startLine: shiftedStart, endLine: shiftedEnd }
				};
			}
		}
		correspondence = nextCorr;
	} else {
		correspondence = reconcileCorrespondenceOnRangeEdit(
			ctx?.correspondence,
			start,
			effectiveEnd,
			replacementLines.length,
			nextRevision,
			{ removeIntersecting: false, markDownstreamStale: true }
		).correspondence;
	}

	return {
		code: ensureTrailingNewline(nextLines.join('\n')),
		documentRevision: nextRevision,
		correspondence
	};
}

/**
 * Whole-identifier token rename across a Lean document, skipping comments, strings,
 * and `import`/`open` header lines. Updates `CorrespondenceMap` and advances `documentRevision`.
 */
export function renameSymbolInDocument(
	code: string,
	oldName: string,
	newName: string,
	ctx?: CorrespondenceContext
): {
	code: string;
	replacements: number;
	documentRevision: DocumentRevision;
	correspondence: CorrespondenceMap;
} {
	const normalizedCode = normalizeNewlines(code);
	const from = oldName.trim();
	const to = newName.trim();
	const baseRev = ctx?.documentRevision ?? 0;
	if (!from || !to || from === to) {
		return {
			code: normalizedCode,
			replacements: 0,
			documentRevision: baseRev,
			correspondence: cloneCorrespondenceMap(ctx?.correspondence)
		};
	}

	let replacements = 0;
	const out = transformLeanCodeOutsideCommentsAndStrings(
		normalizedCode,
		{ skipImportOpen: true, stripIgnored: false },
		(slice) => {
			let res = '';
			let i = 0;
			while (i < slice.length) {
				if (
					slice.startsWith(from, i) &&
					!isIdentChar(i > 0 ? slice[i - 1] : undefined) &&
					!isIdentChar(slice[i + from.length])
				) {
					res += to;
					replacements += 1;
					i += from.length;
				} else {
					res += slice[i];
					i += 1;
				}
			}
			return res;
		}
	);

	const nextRevision = replacements > 0 ? baseRev + 1 : baseRev;
	const correspondence =
		replacements > 0
			? reconcileCorrespondenceOnRename(ctx?.correspondence, from, to, nextRevision)
			: cloneCorrespondenceMap(ctx?.correspondence);

	return { code: out, replacements, documentRevision: nextRevision, correspondence };
}

/**
 * Inserts a Lean tactic step immediately before or after `targetLine` (0-based),
 * matching surrounding indentation and Lean proof bullets (`·` / `.`).
 */
export function insertStepAtLine(
	code: string,
	targetLine: number,
	leanTactic: string,
	position: 'before' | 'after'
): string {
	const normalizedCode = normalizeNewlines(code);
	const rawLines = normalizeNewlines(leanTactic).split('\n');
	while (rawLines.length > 0 && rawLines[0].trim() === '') rawLines.shift();
	while (rawLines.length > 0 && rawLines[rawLines.length - 1].trim() === '') rawLines.pop();
	if (rawLines.length === 0) return normalizedCode;

	const nonEmptyIndents = rawLines
		.filter((l) => l.trim().length > 0)
		.map((l) => (l.match(/^(\s*)/)?.[1] ?? '').length);
	const commonIndent = nonEmptyIndents.length > 0 ? Math.min(...nonEmptyIndents) : 0;
	const tacticLines = rawLines.map((l) =>
		l.trim().length > 0 ? l.slice(commonIndent).trimEnd() : ''
	);

	const hadTrailingNewline = normalizedCode.endsWith('\n');
	const lines = (hadTrailingNewline ? normalizedCode.slice(0, -1) : normalizedCode).split('\n');
	if (lines.length === 0) return tacticLines.join('\n');

	const idx = Math.max(0, Math.min(targetLine, lines.length - 1));
	const target = lines[idx];

	const bulletMatch = target.match(/^(\s*)([·.])(\s+)(.*)$/);
	if (bulletMatch) {
		const [, leadingSpaces, bulletChar, spacing, restOfLine] = bulletMatch;
		const bodyIndent = `${leadingSpaces}${' '.repeat(bulletChar.length + spacing.length)}`;
		if (position === 'before') {
			const firstNew = `${leadingSpaces}${bulletChar}${spacing}${tacticLines[0]}`;
			const extraNew = tacticLines.slice(1).map((l) => (l.length > 0 ? `${bodyIndent}${l}` : ''));
			const shiftedTarget = `${bodyIndent}${restOfLine}`;
			lines.splice(idx, 1, firstNew, ...extraNew, shiftedTarget);
		} else {
			lines.splice(
				idx + 1,
				0,
				...tacticLines.map((l) => (l.length > 0 ? `${bodyIndent}${l}` : ''))
			);
		}
	} else {
		const indent = target.match(/^(\s*)/)?.[1] ?? '  ';
		const indented = tacticLines.map((l) => (l.length > 0 ? `${indent}${l}` : ''));
		lines.splice(position === 'before' ? idx : idx + 1, 0, ...indented);
	}

	const joined = lines.join('\n');
	return hadTrailingNewline ? ensureTrailingNewline(joined) : joined;
}

/**
 * Inserts a tactic step at `targetLine` and reconciles `CorrespondenceMap` + `documentRevision`,
 * shifting and marking downstream proof steps `'stale'`.
 */
export function insertStepAtLineWithCorrespondence(
	code: string,
	targetLine: number,
	leanTactic: string,
	position: 'before' | 'after',
	ctx?: CorrespondenceContext
): {
	code: string;
	insertedLine: number;
	addedLines: number;
	documentRevision: DocumentRevision;
	correspondence: CorrespondenceMap;
} {
	const nextCode = insertStepAtLine(code, targetLine, leanTactic, position);
	const oldCount = normalizeNewlines(code).split('\n').length;
	const newCount = nextCode.split('\n').length;
	const addedLines = newCount - oldCount;
	const insertedLine = position === 'before' ? targetLine : targetLine + 1;
	const nextRevision = (ctx?.documentRevision ?? 0) + (addedLines !== 0 ? 1 : 0);
	const { correspondence } = reconcileCorrespondenceOnRangeEdit(
		ctx?.correspondence,
		insertedLine,
		insertedLine - 1,
		Math.max(0, addedLines),
		nextRevision,
		{ markDownstreamStale: true }
	);
	return { code: nextCode, insertedLine, addedLines, documentRevision: nextRevision, correspondence };
}

// ---------------------------------------------------------------------------
// Undo / Redo History (with `DocumentRevision` & `CorrespondenceMap`)
// ---------------------------------------------------------------------------

function cloneSnapshot(snap: DocumentSnapshot): DocumentSnapshot {
	return {
		code: snap.code,
		title: snap.title,
		documentRevision: snap.documentRevision ?? 0,
		correspondence: cloneCorrespondenceMap(snap.correspondence)
	};
}

function correspondenceEqual(a?: CorrespondenceMap, b?: CorrespondenceMap): boolean {
	const ka = Object.keys(a ?? {});
	const kb = Object.keys(b ?? {});
	if (ka.length !== kb.length) return false;
	for (const k of ka) {
		const va = a?.[k];
		const vb = b?.[k];
		if (!va || !vb) return false;
		if (
			va.nodeId !== vb.nodeId ||
			va.documentRevision !== vb.documentRevision ||
			va.authoredText !== vb.authoredText ||
			va.authoredSpan.start !== vb.authoredSpan.start ||
			va.authoredSpan.end !== vb.authoredSpan.end ||
			va.leanRange.startLine !== vb.leanRange.startLine ||
			va.leanRange.endLine !== vb.leanRange.endLine ||
			va.parsedKind !== vb.parsedKind ||
			va.status !== vb.status ||
			va.declName !== vb.declName
		) {
			return false;
		}
	}
	return true;
}

function snapshotsEqual(a: DocumentSnapshot, b: DocumentSnapshot): boolean {
	if (a.code !== b.code || a.title !== b.title) return false;
	return correspondenceEqual(a.correspondence, b.correspondence);
}

export function createHistory(initial: DocumentSnapshot, maxSize = 100): HistoryState {
	const rev = initial.documentRevision ?? 1;
	const present = cloneSnapshot({ ...initial, documentRevision: rev });
	return {
		past: [],
		present,
		future: [],
		maxSize: Math.max(1, maxSize),
		revision: rev
	};
}

export function pushHistory(state: HistoryState, next: DocumentSnapshot): HistoryState {
	const clonedNext = cloneSnapshot(next);
	if (snapshotsEqual(state.present, clonedNext)) {
		return state;
	}
	const nextRev = Math.max(state.revision + 1, clonedNext.documentRevision ?? 0);
	clonedNext.documentRevision = nextRev;
	const nextPast = [...state.past, cloneSnapshot(state.present)];
	if (nextPast.length > state.maxSize) {
		nextPast.splice(0, nextPast.length - state.maxSize);
	}
	return {
		past: nextPast,
		present: clonedNext,
		future: [],
		maxSize: state.maxSize,
		revision: nextRev
	};
}

export function undoHistory(state: HistoryState): HistoryState {
	if (state.past.length === 0) return state;
	const previous = state.past[state.past.length - 1];
	const nextPast = state.past.slice(0, -1);
	return {
		past: nextPast,
		present: cloneSnapshot(previous),
		future: [cloneSnapshot(state.present), ...state.future],
		maxSize: state.maxSize,
		revision: state.revision + 1
	};
}

export function redoHistory(state: HistoryState): HistoryState {
	if (state.future.length === 0) return state;
	const next = state.future[0];
	const nextFuture = state.future.slice(1);
	return {
		past: [...state.past, cloneSnapshot(state.present)],
		present: cloneSnapshot(next),
		future: nextFuture,
		maxSize: state.maxSize,
		revision: state.revision + 1
	};
}

export class UndoRedoManager {
	private state: HistoryState;

	constructor(initial: DocumentSnapshot, maxSize = 100) {
		this.state = createHistory(initial, maxSize);
	}

	get current(): DocumentSnapshot {
		return cloneSnapshot(this.state.present);
	}

	get revision(): DocumentRevision {
		return this.state.revision;
	}

	get canUndo(): boolean {
		return this.state.past.length > 0;
	}

	get canRedo(): boolean {
		return this.state.future.length > 0;
	}

	push(next: DocumentSnapshot): DocumentSnapshot {
		this.state = pushHistory(this.state, next);
		return this.current;
	}

	undo(): DocumentSnapshot | null {
		if (!this.canUndo) return null;
		this.state = undoHistory(this.state);
		return this.current;
	}

	redo(): DocumentSnapshot | null {
		if (!this.canRedo) return null;
		this.state = redoHistory(this.state);
		return this.current;
	}

	reset(initial: DocumentSnapshot): void {
		this.state = createHistory(initial, this.state.maxSize);
	}
}

// ---------------------------------------------------------------------------
// localStorage Persistence
// ---------------------------------------------------------------------------

function resolveStorage(storage?: StorageLike): StorageLike | null {
	if (storage) return storage;
	try {
		if (
			typeof globalThis !== 'undefined' &&
			'localStorage' in globalThis &&
			globalThis.localStorage
		) {
			return globalThis.localStorage;
		}
	} catch {
		return null;
	}
	return null;
}

const VALID_CORR_STATUSES = new Set<StepCorrespondenceStatus>([
	'verified',
	'unverified_reword',
	'disputed',
	'stale',
	'error',
	'ambiguous',
	'pending'
]);

function parsePersistedCorrespondence(raw: unknown, maxLineCount: number): CorrespondenceMap {
	if (!raw || typeof raw !== 'object' || Array.isArray(raw)) return {};
	const out: CorrespondenceMap = {};
	for (const [key, val] of Object.entries(raw as Record<string, unknown>)) {
		if (!val || typeof val !== 'object') continue;
		const obj = val as Record<string, unknown>;
		const span = obj.authoredSpan as Record<string, unknown> | undefined;
		const range = obj.leanRange as Record<string, unknown> | undefined;
		if (
			typeof obj.nodeId !== 'string' ||
			typeof obj.authoredText !== 'string' ||
			!span ||
			!range ||
			typeof span.start !== 'number' ||
			typeof span.end !== 'number' ||
			typeof range.startLine !== 'number' ||
			typeof range.endLine !== 'number'
		) {
			continue;
		}
		if (
			!Number.isInteger(range.startLine) ||
			!Number.isInteger(range.endLine) ||
			range.startLine < 0 ||
			range.endLine < range.startLine ||
			range.endLine >= maxLineCount
		) {
			continue;
		}
		const status: StepCorrespondenceStatus =
			typeof obj.status === 'string' && VALID_CORR_STATUSES.has(obj.status as StepCorrespondenceStatus)
				? (obj.status as StepCorrespondenceStatus)
				: 'pending';
		out[key] = {
			nodeId: obj.nodeId,
			documentRevision: typeof obj.documentRevision === 'number' ? obj.documentRevision : 0,
			authoredText: obj.authoredText,
			authoredSpan: { start: span.start, end: span.end },
			leanRange: { startLine: range.startLine, endLine: range.endLine },
			parsedKind: typeof obj.parsedKind === 'string' ? obj.parsedKind : 'step',
			status,
			...(typeof obj.declName === 'string' ? { declName: obj.declName } : {})
		};
	}
	return out;
}

export function saveDocumentToStorage(
	doc: Omit<PersistedSandboxDocument, 'savedAt' | 'codeHash'> & {
		savedAt?: string;
		codeHash?: string;
	},
	storage?: StorageLike
): PersistedSandboxDocument | null {
	const store = resolveStorage(storage);
	if (!store) return null;
	const payload: PersistedSandboxDocument = {
		code: doc.code,
		title: doc.title,
		langMode: doc.langMode,
		documentRevision: doc.documentRevision ?? 0,
		correspondence: cloneCorrespondenceMap(doc.correspondence),
		codeHash: doc.codeHash ?? computeCodeHash(doc.code),
		savedAt: doc.savedAt ?? new Date().toISOString()
	};
	try {
		store.setItem(SANDBOX_STORAGE_KEY, JSON.stringify(payload));
		return payload;
	} catch {
		return null;
	}
}

export function loadDocumentFromStorage(storage?: StorageLike): PersistedSandboxDocument | null {
	const store = resolveStorage(storage);
	if (!store) return null;
	try {
		const raw = store.getItem(SANDBOX_STORAGE_KEY);
		if (!raw) return null;
		const parsed = JSON.parse(raw) as Partial<PersistedSandboxDocument>;
		if (typeof parsed.code !== 'string') return null;
		const langMode: LangMode =
			parsed.langMode === 'english' || parsed.langMode === 'lean' || parsed.langMode === 'both'
				? parsed.langMode
				: 'english';
		const actualHash = computeCodeHash(parsed.code);
		const normalizedLines = normalizeNewlines(parsed.code).replace(/\n$/, '').split('\n');
		const hashMatches = !parsed.codeHash || parsed.codeHash === actualHash;
		const correspondence = hashMatches
			? parsePersistedCorrespondence(parsed.correspondence, normalizedLines.length)
			: {};
		return {
			code: parsed.code,
			title: typeof parsed.title === 'string' ? parsed.title : 'Untitled Document',
			langMode,
			documentRevision: typeof parsed.documentRevision === 'number' ? parsed.documentRevision : 0,
			correspondence,
			codeHash: actualHash,
			savedAt: typeof parsed.savedAt === 'string' ? parsed.savedAt : ''
		};
	} catch {
		return null;
	}
}

export function clearDocumentStorage(storage?: StorageLike): void {
	const store = resolveStorage(storage);
	if (!store) return;
	try {
		store.removeItem(SANDBOX_STORAGE_KEY);
	} catch {
		// ignore storage errors
	}
}

// ---------------------------------------------------------------------------
// Authoritative Semantic Pipeline Orchestrator & English-Only Error Sanitizer
// ---------------------------------------------------------------------------

/**
 * Strips raw Lean/RPC implementation jargon so errors and ambiguities returned by
 * `Distill.composeEnglishDecl` or `Distill.applyEnglishStep` read cleanly in English-only mode.
 */
export function sanitizeNoticeForEnglishUi(raw: string): string {
	const trimmed = raw.trim();
	if (!trimmed) return 'Could not interpret that mathematical statement. Please rephrase.';
	if (/tactic\s+['"`]?[^'"`\n]+['"`]?\s+failed/i.test(trimmed)) {
		return 'That step could not be verified from the current assumptions.';
	}
	if (/unknown\s+(?:identifier|constant|tactic)/i.test(trimmed)) {
		const m = trimmed.match(/unknown\s+(?:identifier|constant)\s+['"`]?([A-Za-z0-9_.']+)['"`]?/i);
		return m
			? `The symbol "${m[1]}" is not defined in this document yet.`
			: 'This statement references an undefined symbol or term.';
	}
	return trimmed
		.replace(/\b(?:Lean\s*4?|RPC|MetaM|InfoTree|Elab|elabTerm|TacticM)\b/gi, 'the verifier')
		.replace(/\s{2,}/g, ' ')
		.trim();
}

/**
 * Single authoritative entry point for composing English declarations (definitions, theorems,
 * lemmas, concepts, passages).
 *
 * - Whenever `rpc` is provided (Lean server live), delegates **directly** to Lean's authoritative
 *   `Distill.composeEnglishDecl` RPC and propagates its `leanCode`, `leanName`, `parsedFormula`,
 *   `nodeId`, `documentRevision`, and `error` verbatim without overriding it with frontend parsing.
 * - Falls back to minimal `@internal` offline scaffolding ONLY when `rpc` is absent or returns `null`.
 */
export async function composeAuthoritativeDecl(
	params: ComposeDeclParams & { existingCode?: string },
	rpc?: ComposeDeclRpc | null
): Promise<AuthoritativeDeclResult | null> {
	if (rpc) {
		const { existingCode: _existing, ...rpcParams } = params;
		const res = await rpc(rpcParams);
		if (res) {
			return { ...res, source: 'lean-rpc' };
		}
	}

	// Offline / disconnected fallback only
	const { kind, name, statement, extra = '', existingCode, nodeId, documentRevision } = params;
	if (kind === 'note' || kind === 'passage') {
		const body = statement.trim();
		if (!body) return null;
		const heading = extra.trim() ? `# ${extra.trim()}\n\n` : '';
		return {
			leanCode: `/-!\n${heading}${body}\n-/`,
			...(nodeId !== undefined ? { nodeId } : {}),
			...(documentRevision !== undefined ? { documentRevision } : {}),
			source: 'offline-fallback'
		};
	}
	if (kind === 'definition') {
		const def = composeEnglishDefinition(name, statement, extra, existingCode);
		if (!def) return null;
		return {
			leanCode: def.leanCode,
			leanName: def.defName,
			...(nodeId !== undefined ? { nodeId } : {}),
			...(documentRevision !== undefined ? { documentRevision } : {}),
			source: 'offline-fallback'
		};
	}
	if (kind === 'theorem' || kind === 'lemma') {
		const leanCode = composeEnglishStatement(kind, name, statement, extra, existingCode);
		if (!leanCode) return null;
		return {
			leanCode,
			...(nodeId !== undefined ? { nodeId } : {}),
			...(documentRevision !== undefined ? { documentRevision } : {}),
			source: 'offline-fallback'
		};
	}
	return null;
}

// ---------------------------------------------------------------------------
// @internal Offline Fallback Scaffolding
// Authoritative interpretation is owned by Lean `Distill.composeEnglishDecl`.
// Retained strictly for offline resilience when the Lean server is disconnected.
// ---------------------------------------------------------------------------

export type DocumentDefSymbols = {
	disjointName: string | null;
	emptySetName: string | null;
	univSetName: string | null;
	sdiffName: string | null;
};

const LATEX_TO_LEAN_RULES: Array<[RegExp, string]> = [
	[/\$\$/g, ''],
	[/\$/g, ''],
	[/\\placeholder\{[^}]*\}/g, ''],
	[/\\left\(/g, '('],
	[/\\right\)/g, ')'],
	[/\\left\\\{/g, '{'],
	[/\\right\\\}/g, '}'],
	[/\\left\[/g, '['],
	[/\\right\]/g, ']'],
	[/\^\s*\\prime\b|\\prime\b/g, "'"],
	[/\\coloneq\b|\\colon\s*=/g, ':='],
	[/:\s*\\iff\b/g, ':↔'],
	[/\\emptyset\b|\\varnothing\b/g, '∅'],
	[/\\notin\b/g, ' ∉ '],
	[/\\in\b/g, ' ∈ '],
	[/\\subseteq\b|\\subset\b/g, ' ⊆ '],
	[/\\cap\b|\\inter\b/g, ' ∩ '],
	[/\\cup\b|\\union\b/g, ' ∪ '],
	[/\\land\b|\\wedge\b/g, ' ∧ '],
	[/\\lor\b|\\vee\b/g, ' ∨ '],
	[/\\neg\b|\\lnot\b/g, '¬'],
	[/\\iff\b|\\leftrightarrow\b/g, ' ↔ '],
	[/\\implies\b|\\to\b|\\rightarrow\b/g, ' → '],
	[/\\forall\b/g, '∀ '],
	[/\\exists\b/g, '∃ '],
	[/\\neq\b|\\ne\b/g, ' ≠ '],
	[/\\le\b|\\leq\b/g, ' ≤ '],
	[/\\ge\b|\\geq\b/g, ' ≥ '],
	[/\\mid\b/g, ' | '],
	[/\\\{/g, '{'],
	[/\\\}/g, '}'],
	[/\\alpha\b/g, 'α'],
	[/\\beta\b/g, 'β'],
	[/\\gamma\b/g, 'γ'],
	[/\\[;,]/g, ' ']
];

const RESERVED_UPPER_IDENTS = new Set([
	'True', 'False', 'Prop', 'Type', 'Sort', 'Set', 'Nat', 'Int', 'Bool',
	'Disjoint', 'DisjointSets', 'And', 'Or', 'Not', 'Iff', 'Eq', 'Exists', 'Forall', 'U'
]);

/**
 * @internal offline fallback — authoritative interpretation is owned by Lean `Distill.composeEnglishDecl`.
 * Normalizes LaTeX / MathLive tokens into Lean 4 surface notation.
 */
export function normalizeMathToLean(raw: string): string {
	let s = raw
		.replace(/\^\{\s*((?:\\prime\s*)+)\}/g, (_m, primes: string) =>
			"'".repeat((primes.match(/\\prime/g) ?? []).length)
		)
		.replace(
			/\\(?:mathrm|operatorname|text)\{([^}]+)\}/g,
			(match, inner: string, offset: number, full: string) => {
				const prev = offset > 0 ? full[offset - 1] : '';
				const next = offset + match.length < full.length ? full[offset + match.length] : '';
				return `${/[A-Za-z0-9_']/.test(prev) ? ' ' : ''}${inner}${/[A-Za-z0-9_']/.test(next) ? ' ' : ''}`;
			}
		);
	for (const [re, rep] of LATEX_TO_LEAN_RULES) {
		s = s.replace(re, rep);
	}
	return s
		.replace(/,(?=\S)/g, ', ')
		.replace(/\(\s+/g, '(')
		.replace(/\s+\)/g, ')')
		.replace(/\s{2,}/g, ' ')
		.trim()
		.replace(/\{\s*([A-Za-z_][A-Za-z0-9_']*)\s*\|\s*/g, '{$1 | ')
		.replace(/\s+\}/g, '}');
}

/**
 * @internal offline fallback — authoritative interpretation is owned by Lean `Distill.composeEnglishDecl`.
 * Rewrites `LHS \setminus RHS` / `LHS ∖ RHS` with balanced operand scanning.
 */
export function rewriteBalancedSetDiff(expr: string): string {
	let s = expr.replace(/\\setminus\b/g, '∖');
	const scanOperand = (start: number, dir: -1 | 1): [number, number] | null => {
		let idx = start;
		while (idx >= 0 && idx < s.length && s[idx] === ' ') idx += dir;
		if (idx < 0 || idx >= s.length) return null;
		const ch = s[idx];
		const isDelim = dir === -1 ? ch === ')' || ch === '}' : ch === '(' || ch === '{';
		let end = idx;
		if (isDelim) {
			const pair = ch === '(' ? ')' : ch === ')' ? '(' : ch === '{' ? '}' : '{';
			let depth = 0;
			while (end >= 0 && end < s.length) {
				if (s[end] === ch) depth += 1;
				else if (s[end] === pair && --depth === 0) break;
				end += dir;
			}
			if (end < 0 || end >= s.length) return null;
		} else {
			while (end + dir >= 0 && end + dir < s.length && isIdentChar(s[end + dir])) end += dir;
		}
		return dir === -1 ? [end, idx] : [idx, end];
	};

	for (let guard = 0; guard < 12; guard++) {
		const opIdx = s.indexOf('∖');
		if (opIdx < 0) break;
		const lhsRange = scanOperand(opIdx - 1, -1);
		const rhsRange = scanOperand(opIdx + 1, 1);
		if (!lhsRange || !rhsRange) break;
		const lhs = s.slice(lhsRange[0], lhsRange[1] + 1).trim();
		const rhs = s.slice(rhsRange[0], rhsRange[1] + 1).trim();
		if (!lhs || !rhs) break;
		s = `${s.slice(0, lhsRange[0])}{x | x ∈ ${lhs} ∧ x ∉ ${rhs}}${s.slice(rhsRange[1] + 1)}`;
	}
	return s;
}

/** @internal offline fallback helper */
export function detectDocumentDefinitions(existingCode?: string): DocumentDefSymbols {
	const result: DocumentDefSymbols = {
		disjointName: null,
		emptySetName: null,
		univSetName: null,
		sdiffName: null
	};
	if (!existingCode) return result;
	const stripped = transformLeanCodeOutsideCommentsAndStrings(existingCode, { stripIgnored: true });
	const defRe = /^\s*(?:abbrev|def)\s+([A-Za-z_][A-Za-z0-9_']*)\b/gm;
	let m: RegExpExecArray | null;
	while ((m = defRe.exec(stripped)) !== null) {
		const id = m[1];
		if (!result.disjointName && /^(?:Disjoint|DisjointSets|disjoint|disjoint_sets)$/i.test(id)) {
			result.disjointName = id;
		}
		if (!result.emptySetName && /^(?:emptySet|empty_set)$/i.test(id)) result.emptySetName = id;
		if (!result.univSetName && /^(?:univSet|universal_set|U)$/i.test(id)) result.univSetName = id;
		if (!result.sdiffName && /^(?:sdiff|set_difference)$/i.test(id)) result.sdiffName = id;
	}
	return result;
}

/** @internal offline fallback helper */
export function stripParentheticalCrossRefs(input: string): string {
	return input
		.replace(
			/\s*\((?:(?:by\s+)?(?:Theorem|Proposition|Lemma|Corollary|Definition|Section|Remark|Example|Claim)\s+[0-9A-Za-z.]+|by\s+[a-zA-Z\s]+|(?:left|right)\s+(?:union|intersection)\s+inclusion|universal\s+property\s+of\s+(?:union|intersection)|reflexivity(?:\s+of\s+inclusion)?|antisymmetry(?:\s+of\s+inclusion)?|transitivity(?:\s+of\s+inclusion)?)\)/gi,
			''
		)
		.replace(/\s{2,}/g, ' ')
		.trim();
}

function extractSetVariables(expr: string, extraExcluded?: Set<string>): string[] {
	const found: string[] = [];
	const re = /(?<![A-Za-z0-9_'])([A-Z](?:'*|_?[0-9]+)?)(?![A-Za-z0-9_'])/g;
	let m: RegExpExecArray | null;
	while ((m = re.exec(expr)) !== null) {
		const name = m[1];
		if (RESERVED_UPPER_IDENTS.has(name) || extraExcluded?.has(name)) continue;
		if (!found.includes(name)) found.push(name);
	}
	return found;
}

function inferDefReturnType(body: string): 'Set α' | 'Prop' {
	const t = body.trim();
	if (t.startsWith('{') && t.endsWith('}') && t.includes('|')) {
		let depth = 0;
		for (let i = 0; i < t.length; i++) {
			if (t[i] === '{') depth += 1;
			else if (t[i] === '}' && --depth === 0 && i < t.length - 1) {
				depth = -1;
				break;
			}
		}
		if (depth === 0) return 'Set α';
	}
	let depth = 0;
	for (const ch of t) {
		if (ch === '(' || ch === '{' || ch === '[') depth += 1;
		else if (ch === ')' || ch === '}' || ch === ']') depth = Math.max(0, depth - 1);
		else if (depth === 0 && '∈∉⊆=≠∀∃→↔∧∨¬'.includes(ch)) return 'Prop';
	}
	if (/^(?:True|False|Disjoint\b|DisjointSets\b)/.test(t)) return 'Prop';
	return /[∪∩∅]/.test(t) || /\bSet\.univ\b/.test(t) ? 'Set α' : 'Prop';
}

function replaceEmptyAndUniv(
	expr: string,
	defs: DocumentDefSymbols,
	declaredSetVars: Set<string>,
	opts?: { skipUniv?: boolean; skipEmpty?: boolean }
): string {
	let s = opts?.skipEmpty ? expr : expr.replace(/∅/g, '{x | False}');
	if (!opts?.skipUniv && !declaredSetVars.has('U')) {
		s = s.replace(/(?<![A-Za-z0-9_'])U(?![A-Za-z0-9_'])/g, defs.univSetName ?? '{x | True}');
	}
	return s;
}

function looksLikeCleanLeanExpr(expr: string): boolean {
	return (
		Boolean(expr.trim()) &&
		!/\b(?:the|is|are|defined|written|sets|set|every|elements|belong|that|with|given|two|share|impossible|both|hold|holds|when|where|such|from|over|containing|only|if|then|suppose|assume|show|prove)\b/i.test(
			expr
		)
	);
}

/**
 * @internal offline fallback — authoritative interpretation is owned by Lean `Distill.composeEnglishDecl`.
 * Minimal syntax scaffold for English definitions when disconnected from Lean.
 */
export function composeEnglishDefinition(
	name: string,
	statement: string,
	extra = '',
	existingCode?: string
): { leanCode: string; defName: string } | null {
	const cleanedInput = stripParentheticalCrossRefs(statement).trim();
	if (!cleanedInput) return null;

	const defs = detectDocumentDefinitions(existingCode);
	const predMatch = cleanedInput.match(
		/(?:written\s+\$?\s*|\$\s*)(?:\\mathrm\{|\\operatorname\{)?([A-Za-z_][A-Za-z0-9_']*)\}?\s*\(([^)]+)\)/
	);
	const extractedIdent = predMatch?.[1] ?? null;
	const extractedParams = predMatch
		? predMatch[2]
				.split(',')
				.map((p) => normalizeMathToLean(p).trim())
				.filter((p) => /^[A-Za-z_][A-Za-z0-9_']*$/.test(p))
		: [];

	const rawName = name.trim();
	const defName =
		rawName && /^[A-Za-z_][A-Za-z0-9_']*$/.test(rawName)
			? rawName
			: (extractedIdent ?? slugifyTitleToIdent(rawName || cleanedInput.slice(0, 48), 'def', existingCode));

	const normSplit = cleanedInput
		.replace(/\\coloneq\b|\\colon\s*=/g, ':=')
		.replace(/:\s*\\iff\b/g, ':↔');
	let lhsRaw = '';
	let bodyRaw: string | null = null;
	const splitIdx = normSplit.indexOf(':=') >= 0 ? normSplit.indexOf(':=') : normSplit.indexOf(':↔');
	if (splitIdx >= 0) {
		lhsRaw = normSplit.slice(0, splitIdx);
		bodyRaw = normSplit.slice(splitIdx + 2);
	} else {
		const condMatch = cleanedInput.match(/(?:,\s*)?(?:if\s+and\s+only\s+if|iff|if|when)\s+(.+?)[.]?$/i);
		if (condMatch) {
			const forallIf = cleanedInput.match(
				/^for\s+(?:all|every|any)\s+\$?([a-zA-Z_][a-zA-Z0-9_']*)\$?\s*,\s*if\s+(.+?)\s*,?\s*then\s+(.+?)[.]?$/i
			);
			if (forallIf) {
				bodyRaw = `∀ ${normalizeMathToLean(forallIf[1])}, ${normalizeMathToLean(forallIf[2])} → ${normalizeMathToLean(forallIf[3])}`;
			} else {
				lhsRaw = cleanedInput.slice(0, condMatch.index ?? 0);
				bodyRaw = condMatch[1];
			}
		}
	}
	if (!bodyRaw) return null;

	const bodyNorm = bodyRaw
		.replace(/\s*\.?\s*$/, '')
		.replace(/\s+if\s+and\s+only\s+if\s+/gi, ' ↔ ')
		.replace(/\s+and\s+/gi, ' ∧ ')
		.replace(/\s+or\s+/gi, ' ∨ ');

	let leanBody = rewriteBalancedSetDiff(normalizeMathToLean(bodyNorm)).replace(/\.$/, '').trim();
	leanBody = replaceEmptyAndUniv(leanBody, defs, new Set(), {
		skipEmpty: /^(?:emptySet|empty_set)$/i.test(defName),
		skipUniv: /^(?:univSet|universal_set|U)$/i.test(defName)
	});
	if (!looksLikeCleanLeanExpr(leanBody)) return null;

	const retType = inferDefReturnType(leanBody);
	const trimmedExtra = extra.trim();
	let paramsStr: string;
	if (trimmedExtra) {
		paramsStr = trimmedExtra.includes('{α') ? trimmedExtra : `{α : Type} ${trimmedExtra}`;
	} else {
		const orderedVars =
			extractedParams.length > 0
				? [...extractedParams]
				: extractSetVariables(leanBody, new Set([defName]));
		if (lhsRaw) {
			for (const v of extractSetVariables(normalizeMathToLean(lhsRaw), new Set([defName]))) {
				if (!orderedVars.includes(v) && identifierExistsInCode(leanBody, v)) orderedVars.push(v);
			}
		}
		paramsStr = orderedVars.length > 0 ? `{α : Type} (${orderedVars.join(' ')} : Set α)` : '{α : Type}';
	}

	return { leanCode: `def ${defName} ${paramsStr} : ${retType} :=\n  ${leanBody}`, defName };
}

function splitTopLevelHypotheses(raw: string): string[] {
	const parts: string[] = [];
	let buf = '';
	let inMath = false;
	let parenDepth = 0;
	let braceDepth = 0;
	const flush = () => {
		const t = buf.trim().replace(/^[,;]+|[,;]+$/g, '').trim();
		if (t) parts.push(t);
		buf = '';
	};
	for (let i = 0; i < raw.length; i++) {
		const ch = raw[i];
		if (ch === '$') {
			inMath = !inMath;
			buf += ch;
			continue;
		}
		if (!inMath) {
			if (ch === '(') parenDepth += 1;
			else if (ch === ')') parenDepth = Math.max(0, parenDepth - 1);
			else if (ch === '{') braceDepth += 1;
			else if (ch === '}') braceDepth = Math.max(0, braceDepth - 1);
			if (parenDepth === 0 && braceDepth === 0) {
				const sep = raw.slice(i).match(/^(?:,\s+and\s+|\s+and\s+|,\s+)/i);
				if (sep) {
					flush();
					i += sep[0].length - 1;
					continue;
				}
			}
		}
		buf += ch;
	}
	flush();
	return parts;
}

/**
 * @internal offline fallback — authoritative interpretation is owned by Lean `Distill.composeEnglishDecl`.
 * Minimal syntax scaffold for English theorem/lemma headers when disconnected from Lean.
 */
export function composeEnglishStatement(
	kind: 'theorem' | 'lemma',
	name: string,
	statement: string,
	title = '',
	existingCode?: string
): string | null {
	const joined = stripParentheticalCrossRefs(statement)
		.split(/\n+/)
		.map((l) => l.trim())
		.filter(Boolean)
		.join(' ');
	if (!joined || /\b(?:natural\s+number|integer|real\s+number|Nat|Int|Prop)\b/.test(joined)) {
		return null;
	}

	const defs = detectDocumentDefinitions(existingCode);
	const declaredSetVars: string[] = [];
	const addVar = (v: string) => {
		const norm = normalizeMathToLean(v).trim();
		if (/^[A-Z](?:'*|_?[0-9]+)?$/.test(norm) && !declaredSetVars.includes(norm)) {
			declaredSetVars.push(norm);
		}
	};
	const parseVarTokens = (raw: string): string[] | null => {
		const norm = normalizeMathToLean(raw);
		if (/[⊆∈∉=∩∪↔→]/.test(norm)) return null;
		const tokens = norm.replace(/\band\b/gi, ',').split(',').map((t) => t.trim()).filter(Boolean);
		return tokens.length > 0 && tokens.every((t) => /^[A-Z](?:'*|_?[0-9]+)?$/.test(t)) ? tokens : null;
	};

	let rest = joined;
	for (let step = 0; step < 4; step++) {
		const qLead = rest.match(/^(?:For\s+(?:every|all|any)\s+sets?|Given\s+sets?)\s+(.+)$/i);
		if (qLead) {
			const afterLead = qLead[1];
			let inMath = false;
			let best: { tokens: string[]; rem: string } | null = null;
			for (let i = 0; i < afterLead.length; i++) {
				const ch = afterLead[i];
				if (ch === '$' && afterLead[i - 1] !== '\\') {
					inMath = !inMath;
					continue;
				}
				if (!inMath && (ch === ',' || ch === '.' || ch === ':')) {
					const tokens = parseVarTokens(afterLead.slice(0, i).trim());
					const rem = afterLead.slice(i + 1).trim();
					if (tokens && rem) best = { tokens, rem };
					else if (!tokens) break;
				}
			}
			if (best) {
				best.tokens.forEach(addVar);
				rest = best.rem;
				continue;
			}
		}
		const qLet = rest.match(/^Let\s+(.+?)\s+be\s+(?:a\s+)?sets?\s*[.,;]\s*(.+)$/i);
		if (qLet) {
			const tokens = parseVarTokens(qLet[1]);
			if (tokens) {
				tokens.forEach(addVar);
				rest = qLet[2].trim();
				continue;
			}
		}
		break;
	}

	// Rewrite "$A$ and $B$ are disjoint" before splitting hypotheses on "and"
	const wrapAtom = (x: string) =>
		/^[A-Za-z_][A-Za-z0-9_']*$/.test(x) ||
		(x.startsWith('{') && x.endsWith('}')) ||
		(x.startsWith('(') && x.endsWith(')'))
			? x
			: `(${x})`;
	rest = rest.replace(
		/(\$[^$]+\$|[A-Z][A-Za-z0-9_']*(?:\s*[∪∩∖]\s*[A-Z][A-Za-z0-9_']*)*)\s+and\s+(\$[^$]+\$|[A-Z][A-Za-z0-9_']*(?:\s*[∪∩∖]\s*[A-Z][A-Za-z0-9_']*)*)\s+are\s+disjoint\b/gi,
		(_m, a: string, b: string) => {
			const lhs = wrapAtom(rewriteBalancedSetDiff(normalizeMathToLean(a)).trim());
			const rhs = wrapAtom(rewriteBalancedSetDiff(normalizeMathToLean(b)).trim());
			return defs.disjointName
				? `${defs.disjointName} ${lhs} ${rhs}`
				: `(∀ x, x ∈ ${lhs} → x ∈ ${rhs} → False)`;
		}
	);

	const hypotheses: string[] = [];
	let conclusionRaw = rest;
	const supp = conclusionRaw.match(
		/^(?:Suppose|Assume)(?:\s+that)?\s+(.+?)[.,;]\s*(?:Then|Show\s+that|Prove\s+that|We\s+have|Therefore|Hence)\s+(.+)$/i
	);
	const ifThen = !supp ? conclusionRaw.match(/^If\s+(.+?)\s*,\s*then\s+(.+)$/i) : null;
	if (supp || ifThen) {
		const m = (supp ?? ifThen)!;
		hypotheses.push(...splitTopLevelHypotheses(m[1]));
		conclusionRaw = m[2].trim();
	} else {
		conclusionRaw = conclusionRaw.replace(/^(?:Then|We\s+have)\s+/i, '').trim();
	}

	const declaredSet = new Set(declaredSetVars);
	const cleanProp = (rawProp: string): string =>
		replaceEmptyAndUniv(
			rewriteBalancedSetDiff(
				normalizeMathToLean(
					rawProp
						.replace(/\s*\.?\s*$/, '')
						.replace(/\s+if\s+and\s+only\s+if\s+/gi, ' ↔ ')
						.replace(/\s+and\s+/gi, ' ∧ ')
						.replace(/\s+or\s+/gi, ' ∨ ')
				)
			),
			defs,
			declaredSet
		)
			.replace(/\.$/, '')
			.trim();

	const leanHyps = hypotheses.map(cleanProp).filter(Boolean);
	const leanConc = cleanProp(conclusionRaw);
	if (!looksLikeCleanLeanExpr(leanConc) || leanHyps.some((h) => !looksLikeCleanLeanExpr(h))) {
		return null;
	}

	const excluded = new Set(
		[defs.disjointName, defs.emptySetName, defs.univSetName, defs.sdiffName].filter(Boolean) as string[]
	);
	const allVars = [...declaredSetVars];
	for (const part of [...leanHyps, leanConc]) {
		for (const v of extractSetVariables(part, excluded)) {
			if (!allVars.includes(v)) allVars.push(v);
		}
	}

	const binders: string[] = [];
	if (allVars.length > 0 || [leanConc, ...leanHyps].some((p) => p.includes('{x |'))) {
		binders.push('{α : Type}');
	}
	if (allVars.length > 0) binders.push(`(${allVars.join(' ')} : Set α)`);
	leanHyps.forEach((h, idx) => binders.push(`(h${idx + 1} : ${h})`));

	const rawDeclName = name.trim();
	const declName =
		rawDeclName && /^[A-Za-z_][A-Za-z0-9_']*$/.test(rawDeclName)
			? rawDeclName
			: slugifyTitleToIdent(rawDeclName || title || statement.slice(0, 48), kind, existingCode);

	let leanCode = `theorem ${declName}${binders.length ? ` ${binders.join(' ')}` : ''} : ${leanConc} := by\n  sorry`;
	const trimmedTitle = title.trim();
	if (trimmedTitle) {
		leanCode += `\ndistill_citation ${declName} "${trimmedTitle.replace(/\\/g, '\\\\').replace(/"/g, '\\"')}"`;
	}
	return leanCode;
}
