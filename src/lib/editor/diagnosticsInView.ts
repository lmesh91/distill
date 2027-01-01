/** Where the messages of Lean are shown in a view that has other lines than the source */
import type { Diagnostic } from '../lean/client.ts';

/** Each message once, wherever it starts on its line */
export function deduplicateDiagnostics(diags: Diagnostic[]): Diagnostic[] {
	const keyOf = (d: Diagnostic) => `${d.range.start.line}:${d.severity}:${d.message.trim()}`;
	return diags.filter((d, i) => diags.findIndex((e) => keyOf(e) === keyOf(d)) === i);
}

/** Something that is no formula. `ab` and `gcd` can be parts of one. */
const WORDS =
	/[a-z]{4,}|\b(?:by|so|we|is|are|if|or|and|the|for|let|then|this|that|some|with|both|since)\b/i;
const hasWords = (text: string) => WORDS.test(text.replace(/\\[a-z]+/gi, ''));

/**
 * The part `[from, to)` of a line, or its whole sentence if the part is only a formula. The page draws a formula as one picture, so nothing could be
 * underlined in it, and a mistake would have no mark.
 */
function withWords(line: string, from: number, to: number): [number, number] {
	if (hasWords(line.slice(from, to))) return [from, to];
	const begins = [
		...line.slice(0, from).matchAll(/(?:^|(?<!\b(?:i\.e|e\.g|cf|resp))\.)\s+(?=\S|$)/g)
	];
	const inner = line[to - 1] === '.' ? to - 1 : to;
	const ends = line.slice(inner).search(/\.(?=\s|$)/);
	const end = ends < 0 ? line.trimEnd().length : inner + ends;
	let start: number;
	// "Case 1. x = 2." has its words in the sentence before.
	do {
		const begin = begins.pop();
		start = begin ? begin.index + begin[0].length : 0;
	} while (begins.length > 0 && !hasWords(line.slice(start, end)));
	return [start, end];
}

/**
 * The messages with the lines of a view. `map` says which lines of it a line of the source has. With `source`, the words of the view can be others than
 * those of the source. If they are the same, a message is about the sentence that it was about there, and otherwise about its whole line.
 */
export function mapDiagnosticsToView(
	diags: Diagnostic[],
	map: Map<number, number[]>,
	viewLines: string[],
	source?: string[]
): Diagnostic[] {
	const out: Diagnostic[] = [];
	for (const d of diags) {
		const mapped = map.get(d.range.start.line);
		if (!mapped || mapped.length === 0) continue;
		const startLine = mapped[0];
		if (source) {
			const lineText = viewLines[startLine] ?? '';
			const { start, end } = d.range;
			const written = source[start.line] ?? '';
			const about = written
				.slice(start.character, end?.line === start.line ? end.character : undefined)
				.trim();
			const at = lineText.indexOf(about);
			// Half a sentence without its first word says less than all of the line.
			if (about.includes(' ') && at >= 0 && lineText.indexOf(about, at + 1) < 0) {
				const [from, to] = withWords(lineText, at, at + about.length);
				out.push({
					...d,
					sourceRange: d.range,
					range: {
						start: { line: startLine, character: from },
						end: { line: startLine, character: to }
					}
				});
				continue;
			}
			const lead = lineText.length - lineText.trimStart().length;
			out.push({
				...d,
				sourceRange: d.range,
				range: {
					start: { line: startLine, character: lead },
					end: {
						line: startLine,
						character: Math.min(lineText.length, Math.max(lead + 1, lineText.trimEnd().length))
					}
				}
			});
		} else {
			const endMapped = Math.max(
				startLine,
				d.range.end ? (map.get(d.range.end.line)?.[0] ?? startLine) : startLine
			);
			out.push({
				...d,
				range: {
					start: { line: startLine, character: d.range.start.character },
					end: d.range.end ? { line: endMapped, character: d.range.end.character } : undefined
				}
			});
		}
	}
	return out;
}
