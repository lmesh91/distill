/**
 * Between the text that an editor shows and the document that it stands for.
 *
 * An editor does not always show the newest text of its view: while somebody types, a new translation
 * waits. So an edit is always read against the text that was really on the screen.
 */
import type { ViewUpdate } from '@codemirror/view';
import {
	applyBlockOp,
	mapViewChangeToOp,
	type BlockDocument,
	type ProjectedView,
	type ViewChange
} from '../document/hybridDocument.ts';

/** The lines that an update of an editor changes, and the text that they were changed in. */
export function viewChangeOf(update: ViewUpdate): ViewChange {
	const [oldDoc, newDoc] = [update.startState.doc, update.state.doc];
	let [from, to] = [oldDoc.lines, -1];
	let [newFrom, newTo] = [newDoc.lines, -1];
	update.changes.iterChanges((fromA, toA, fromB, toB) => {
		from = Math.min(from, oldDoc.lineAt(fromA).number - 1);
		to = Math.max(to, oldDoc.lineAt(toA).number);
		newFrom = Math.min(newFrom, newDoc.lineAt(fromB).number - 1);
		newTo = Math.max(newTo, newDoc.lineAt(toB).number);
	});
	const base = {
		fullText: newDoc.toString(),
		oldLineCount: oldDoc.lines,
		shownText: oldDoc.toString()
	};
	if (to < 0) return { fromLine: 0, toLineExclusive: 0, replacementLines: [], ...base };
	const replacementLines: string[] = [];
	for (let n = newFrom + 1; n <= newTo; n++) replacementLines.push(newDoc.line(n).text);
	return { fromLine: from, toLineExclusive: to, replacementLines, ...base };
}

/** The smallest change that makes `next` of `text`, so that the cursor stays where it is. */
export function changeTo(text: string, next: string): { from: number; to: number; insert: string } {
	const shorter = Math.min(text.length, next.length);
	let from = 0;
	while (from < shorter && text[from] === next[from]) from++;
	let same = 0;
	while (same < shorter - from && text[text.length - 1 - same] === next[next.length - 1 - same])
		same++;
	// Both halves of a character such as 𝔸 go together.
	const isHalf = (s: string, i: number) => (s.charCodeAt(i) & 0xfc00) === 0xdc00;
	if (from > 0 && (isHalf(text, from) || isHalf(next, from))) from--;
	if (same > 0 && isHalf(text, text.length - same)) same--;
	return { from, to: text.length - same, insert: next.slice(from, next.length - same) };
}

const maxRemembered = 12;

/** The last few texts that one view can be showing, with the documents that they are of. */
export function createShownTexts() {
	let shown: { doc: BlockDocument; proj: ProjectedView; source: string }[] = [];
	return {
		remember(doc: BlockDocument, proj: ProjectedView, source: string) {
			if (shown[0]?.proj === proj) return;
			shown = [{ doc, proj, source }, ...shown.slice(0, maxRemembered - 1)];
		},
		/**
		 * The document after `change`, or `null` if it is not known what the change was made in. Only the
		 * translations can differ between texts of the same source, and Lean gives them again.
		 */
		edit(change: ViewChange, source: string): BlockDocument | null {
			const base = shown.find(
				(s) => s.source === source && (change.shownText ?? shown[0].proj.text) === s.proj.text
			);
			if (!base) return null;
			const op = mapViewChangeToOp(base.doc, base.proj.view, base.proj, change);
			return op ? applyBlockOp(base.doc, op) : base.doc;
		}
	};
}
