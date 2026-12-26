/** Where the messages of Lean are shown in a view that has other lines than the source */
import type { Diagnostic } from '../lean/client.ts';

/** Each message once, wherever it starts on its line */
export function deduplicateDiagnostics(diags: Diagnostic[]): Diagnostic[] {
	const keyOf = (d: Diagnostic) => `${d.range.start.line}:${d.severity}:${d.message.trim()}`;
	return diags.filter((d, i) => diags.findIndex((e) => keyOf(e) === keyOf(d)) === i);
}

/**
 * The messages with the lines of a view. `map` says which lines of it a line of the source has. With `fullLineSpan`, a message is about its whole
 * line, since the words of the view are not those of the source.
 */
export function mapDiagnosticsToView(
	diags: Diagnostic[],
	map: Map<number, number[]>,
	viewLines: string[],
	fullLineSpan: boolean
): Diagnostic[] {
	const out: Diagnostic[] = [];
	for (const d of diags) {
		const mapped = map.get(d.range.start.line);
		if (!mapped || mapped.length === 0) continue;
		const startLine = mapped[0];
		if (fullLineSpan) {
			const lineText = viewLines[startLine] ?? '';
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
