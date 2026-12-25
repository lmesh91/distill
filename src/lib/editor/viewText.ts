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
	projectView,
	serializeBlocks,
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
	const isPaste = update.transactions?.some(
		(tr) => tr.isUserEvent('input.paste') || tr.isUserEvent('input.drop')
	);
	const base = {
		fullText: newDoc.toString(),
		oldLineCount: oldDoc.lines,
		shownText: oldDoc.toString(),
		...(isPaste && { isPasted: true })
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

/** The lines that differ between two texts, as one change. */
function lineChange(text: string, next: string): ViewChange {
	const [lines, nextLines] = [text.split('\n'), next.split('\n')];
	const shorter = Math.min(lines.length, nextLines.length);
	let from = 0;
	while (from < shorter && lines[from] === nextLines[from]) from++;
	let same = 0;
	while (same < shorter - from && lines.at(-1 - same) === nextLines.at(-1 - same)) same++;
	return {
		fromLine: from,
		toLineExclusive: lines.length - same,
		replacementLines: nextLines.slice(from, nextLines.length - same),
		fullText: next,
		oldLineCount: lines.length,
		shownText: text
	};
}

const maxRemembered = 12;

/** The last few texts that one view can be showing, with the documents that they are of. */
export function createShownTexts() {
	let shown: { doc: BlockDocument; proj: ProjectedView; source: string }[] = [];
	/** What the author's last edit made of the text, and of the document. */
	let typed: { doc: BlockDocument; source: string; text: string } | undefined;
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
			if (shown.length === 0) return null;
			const text = change.shownText ?? shown[0].proj.text;
			let base = shown.find((s) => s.source === source && s.proj.text === text);
			let made = change;
			if (!base && typed?.source === source && typed.text === text) {
				// The document does not write all that was typed as it was typed, and the author goes on in that
				// text. So what is new is all that differs from what the document has.
				const proj = projectView(typed.doc, shown[0].proj.view);
				base = { doc: typed.doc, proj, source };
				made = lineChange(proj.text, change.fullText);
			}
			if (!base) return null;
			const op = mapViewChangeToOp(base.doc, base.proj.view, base.proj, made);
			const doc = op ? applyBlockOp(base.doc, op) : base.doc;
			typed = { doc, source: serializeBlocks(doc), text: change.fullText };
			return doc;
		}
	};
}
