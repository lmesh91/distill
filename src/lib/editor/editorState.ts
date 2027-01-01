/**
 * Explicit document editor state machine.
 *
 * Centralizes document lifecycle transitions (`loading`, `inspecting`, `edited`,
 * `ready`, `offline`, `error`), `firstPaint`, `pendingAuthorView`, version-guarded
 * inspection acceptance, and fast-typing deferral so `+page.svelte` only renders
 * state and dispatches events.
 */

import {
	countAuthoredSteps,
	createBlockHistory,
	createUnstructuredDocument,
	getDeclBlocks,
	pushBlockHistory,
	reconcileInspection,
	redoBlockHistory,
	serializeBlocks,
	undoBlockHistory,
	type BlockDocument,
	type BlockHistory
} from '../document/hybridDocument.ts';
import type { Diagnostic, DocumentInspection } from '../lean/client.ts';

export type EditorPhase = 'loading' | 'inspecting' | 'edited' | 'ready' | 'offline' | 'error';

export type EditAuthorView = 'english' | 'lean';

export interface EditorState {
	phase: EditorPhase;
	history: BlockHistory;
	inspection: DocumentInspection | null;
	diagnostics: Diagnostic[];
	leanStatus: string;
	editSeq: number;
	docVersion: number;
	inspectedVersion: number;
	pendingAuthorView: EditAuthorView | null;
	firstPaint: boolean;
	lastEditAt: number;
	lastSentSource: string;
	lastInspectedSource: string;
	errorMessage: string | null;
	/** Which of the documents that were opened is shown. Undo can go back to another one. */
	openId: string;
}

export type EditorEvent =
	| { type: 'sourceLoaded'; source: string; openId?: string }
	| { type: 'sourceSentToLean'; version?: number }
	| { type: 'leanStatusChanged'; status: string; errorMessage?: string }
	| {
			type: 'userEdited';
			view: EditAuthorView;
			nextDoc: BlockDocument;
			now: number;
			coalesceMs?: number;
	  }
	| { type: 'undo' }
	| { type: 'redo' }
	| { type: 'inspectionStarted' }
	| { type: 'inspectionArrived'; inspection: DocumentInspection | null; version?: number }
	| { type: 'diagnosticsArrived'; diagnostics: Diagnostic[] }
	| { type: 'docMutatedLocally'; nextDoc: BlockDocument }
	| { type: 'offline'; message?: string };

/**
 * What was not checked in `before`, at the lines where it is in `after`. Notes about lines that have changed are left out:
 * nobody knows yet whether they still hold, or whether this is the same document at all.
 */
function openQuestions(
	accounting: DocumentInspection['accounting'],
	before: string,
	after: string
): DocumentInspection['accounting'] {
	if (!accounting) return undefined;
	const [old, now] = [before.split('\n'), after.split('\n')];
	const least = Math.min(old.length, now.length);
	let above = 0;
	while (above < least && old[above] === now[above]) above++;
	let below = 0;
	while (below < least - above && old.at(-1 - below) === now.at(-1 - below)) below++;
	const unchecked = accounting.unchecked.flatMap((u) => {
		if (u.line < above) return [u];
		return u.line >= old.length - below ? [{ ...u, line: u.line + now.length - old.length }] : [];
	});
	return { ...accounting, unchecked, isVerified: false };
}

/** Create the initial editor state for a source string before Lean connects. */
export function createEditorState(initialSource: string): EditorState {
	const history = createBlockHistory(createUnstructuredDocument(initialSource));
	return {
		phase: 'loading',
		history,
		inspection: null,
		diagnostics: [],
		leanStatus: 'Connecting…',
		editSeq: 0,
		docVersion: 0,
		inspectedVersion: -1,
		pendingAuthorView: null,
		firstPaint: true,
		lastEditAt: 0,
		lastSentSource: serializeBlocks(history.present),
		lastInspectedSource: '',
		errorMessage: null,
		openId: ''
	};
}

/**
 * Return the remaining milliseconds to defer applying an inspection result while
 * the user is actively typing, or `0` if it may be applied immediately.
 */
export function inspectionDeferRemainingMs(
	state: EditorState,
	now: number,
	quietWindowMs = 250
): number {
	if (state.lastEditAt <= 0) return 0;
	const elapsed = now - state.lastEditAt;
	return elapsed < quietWindowMs ? quietWindowMs + 10 - elapsed : 0;
}

function hasFatalDiagnostic(diags: Diagnostic[]): boolean {
	return diags.some((d) => d.severity === 1);
}

function classifyLeanStatus(
	status: string,
	state: EditorState,
	errorMessage?: string
): { phase: EditorPhase; errorMessage: string | null } {
	const lower = status.toLowerCase();
	if (lower.includes('offline') || lower.includes('disconnect') || lower.includes('unavailable')) {
		return { phase: 'offline', errorMessage: errorMessage ?? status };
	}
	if (lower.includes('error') || lower.includes('fail')) {
		return { phase: 'error', errorMessage: errorMessage ?? status };
	}
	if (lower.includes('connect') || lower.includes('start') || lower.includes('boot')) {
		return { phase: 'loading', errorMessage: null };
	}
	if (lower.includes('check') || lower.includes('busy') || lower.includes('inspect')) {
		return { phase: state.phase === 'edited' ? 'edited' : 'inspecting', errorMessage: null };
	}
	if (lower.includes('done') || lower.includes('ready')) {
		if (state.lastSentSource !== state.lastInspectedSource && state.inspectedVersion >= 0) {
			return { phase: 'edited', errorMessage: null };
		}
		if (hasFatalDiagnostic(state.diagnostics)) {
			return { phase: 'error', errorMessage: null };
		}
		return { phase: state.firstPaint ? 'inspecting' : 'ready', errorMessage: null };
	}
	return { phase: state.phase, errorMessage: state.errorMessage };
}

/** Pure transition function for the Distill document editor state machine. */
export function reduceEditorState(state: EditorState, event: EditorEvent): EditorState {
	const next = transition(state, event);
	const { present } = next.history;
	const isBackOrForth = (event.type === 'undo' || event.type === 'redo') && next !== state;
	const openId = (isBackOrForth ? present.openId : undefined) ?? next.openId;
	if ((present.openId ?? '') === openId && next.openId === openId) return next;
	return { ...next, openId, history: { ...next.history, present: { ...present, openId } } };
}

function transition(state: EditorState, event: EditorEvent): EditorState {
	switch (event.type) {
		case 'sourceLoaded': {
			// Undo goes back to what was open before.
			const history = pushBlockHistory(state.history, createUnstructuredDocument(event.source));
			const serialized = serializeBlocks(history.present);
			return {
				...state,
				phase: state.phase === 'offline' ? 'offline' : 'loading',
				history,
				inspection: null,
				diagnostics: [],
				openId: event.openId ?? state.openId,
				editSeq: state.editSeq + 1,
				inspectedVersion: -1,
				pendingAuthorView: null,
				firstPaint: true,
				lastEditAt: 0,
				lastSentSource: serialized,
				lastInspectedSource: '',
				errorMessage: state.phase === 'offline' ? state.errorMessage : null
			};
		}

		case 'sourceSentToLean':
			if (typeof event.version === 'number' && event.version > state.docVersion) {
				return { ...state, docVersion: event.version };
			}
			return state;

		case 'leanStatusChanged': {
			const next = classifyLeanStatus(event.status, state, event.errorMessage);
			return {
				...state,
				leanStatus: event.status,
				phase: next.phase,
				errorMessage: next.errorMessage
			};
		}

		case 'userEdited': {
			const nextSerialized = serializeBlocks(event.nextDoc);
			if (nextSerialized === state.lastSentSource) return state;
			const coalesceMs = event.coalesceMs ?? 350;
			const nextDecls = getDeclBlocks(event.nextDoc);
			const curDecls = getDeclBlocks(state.history.present);
			const canCoalesce =
				event.now - state.lastEditAt < coalesceMs &&
				state.history.past.length > 0 &&
				event.nextDoc.blocks.length === state.history.present.blocks.length &&
				nextDecls.length === curDecls.length &&
				nextDecls.every(
					(d, i) => countAuthoredSteps(d.steps) === countAuthoredSteps(curDecls[i]?.steps ?? [])
				);
			const history = canCoalesce
				? { ...state.history, present: event.nextDoc, future: [] }
				: pushBlockHistory(state.history, event.nextDoc);
			return {
				...state,
				phase: 'edited',
				history,
				editSeq: state.editSeq + 1,
				pendingAuthorView: event.view,
				lastEditAt: event.now,
				lastSentSource: serializeBlocks(history.present),
				errorMessage: null
			};
		}

		case 'undo': {
			const prev = undoBlockHistory(state.history);
			if (!prev) return state;
			return {
				...state,
				phase: 'edited',
				history: prev,
				editSeq: state.editSeq + 1,
				pendingAuthorView: null,
				lastEditAt: 0,
				lastSentSource: serializeBlocks(prev.present)
			};
		}

		case 'redo': {
			const next = redoBlockHistory(state.history);
			if (!next) return state;
			return {
				...state,
				phase: 'edited',
				history: next,
				editSeq: state.editSeq + 1,
				pendingAuthorView: null,
				lastEditAt: 0,
				lastSentSource: serializeBlocks(next.present)
			};
		}

		case 'inspectionStarted':
			return {
				...state,
				phase: state.phase === 'edited' ? 'edited' : 'inspecting'
			};

		case 'inspectionArrived': {
			if (state.phase === 'offline') return state;
			if (
				typeof event.version === 'number' &&
				(event.version < state.docVersion || event.version < state.inspectedVersion)
			) {
				// Ignore stale inspection result from an earlier document version.
				return state;
			}
			const before = state.inspection;
			if (event.inspection && !event.inspection.isDraft && before?.isDraft) {
				const isSame = event.inspection.declarations === before.declarations;
				// Lean has confirmed what is there already.
				if (isSame && event.version === state.inspectedVersion)
					return { ...state, inspection: event.inspection };
			}
			// What was not checked before is shown until it is known what is not checked now.
			const inspection = event.inspection?.isDraft
				? {
						...event.inspection,
						accounting: openQuestions(
							before?.accounting,
							state.lastInspectedSource,
							serializeBlocks(state.history.present)
						)
					}
				: event.inspection;
			const serializedNow = serializeBlocks(state.history.present);
			const reconciled = reconcileInspection(state.history.present, inspection, state.diagnostics);
			const nextPhase: EditorPhase = hasFatalDiagnostic(state.diagnostics) ? 'error' : 'ready';
			const acceptedVersion = typeof event.version === 'number' ? event.version : state.docVersion;
			return {
				...state,
				phase: nextPhase,
				history: { ...state.history, present: reconciled },
				inspection,
				inspectedVersion: acceptedVersion,
				pendingAuthorView: null,
				firstPaint: false,
				lastInspectedSource: serializedNow,
				errorMessage: null
			};
		}

		case 'diagnosticsArrived': {
			const canUseInspection =
				serializeBlocks(state.history.present) === state.lastInspectedSource
					? state.inspection
					: null;
			const nextHistory =
				event.diagnostics.length > 0 || state.inspection !== null
					? {
							...state.history,
							present: reconcileInspection(
								state.history.present,
								canUseInspection,
								event.diagnostics
							)
						}
					: state.history;
			let nextPhase = state.phase;
			if (state.phase === 'ready' && hasFatalDiagnostic(event.diagnostics)) {
				nextPhase = 'error';
			} else if (
				state.phase === 'error' &&
				!hasFatalDiagnostic(event.diagnostics) &&
				!state.firstPaint
			) {
				nextPhase = 'ready';
			}
			return {
				...state,
				phase: nextPhase,
				history: nextHistory,
				diagnostics: event.diagnostics
			};
		}

		case 'docMutatedLocally':
			return {
				...state,
				history: { ...state.history, present: event.nextDoc }
			};

		case 'offline':
			return {
				...state,
				phase: 'offline',
				errorMessage: event.message ?? 'Lean server offline'
			};
	}
}
