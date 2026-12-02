import type { Segment } from './parse.ts';

export type DialogueUnit = { delay: number } & (
	| { kind: 'character'; text: string }
	| { kind: 'formatted'; segment: Exclude<Segment, { kind: 'text' }> }
);

/** Reserve the complete layout; reveal graphemes and whole math/code fragments in reading order. */
export function dialogueTimeline(segments: Segment[]) {
	const units: DialogueUnit[] = [];
	const graphemes = new Intl.Segmenter(undefined, { granularity: 'grapheme' });
	let elapsed = 0;
	for (const segment of segments) {
		if (segment.kind === 'text') {
			for (const { segment: text } of graphemes.segment(segment.text)) {
				units.push({ kind: 'character', text, delay: elapsed });
				elapsed += /[.!?\n]/u.test(text) ? 150 : /[,;:]/u.test(text) ? 80 : 24;
			}
		} else {
			units.push({ kind: 'formatted', segment, delay: elapsed });
			elapsed += 180;
		}
	}
	// Even very long descriptions finish within 4.2 seconds; no endless typing or blinking.
	const scale = elapsed > 4200 ? 4200 / elapsed : 1;
	return {
		units: units.map((unit) => ({ ...unit, delay: Math.round(unit.delay * scale) })),
		duration: Math.round(elapsed * scale)
	};
}

export interface DialogueLine {
	number?: number;
	segments: Segment[];
	label: 'Goal' | 'Example proof' | 'Description';
	units: DialogueUnit[];
	duration: number;
}

/** Number only provided example-proof lines; prose may wrap into unnumbered dialogue chunks. */
export function dialogueLines(
	goal: Segment[],
	description: Segment[],
	exampleProof: Segment[] = []
): DialogueLine[] {
	const lines: DialogueLine[] = [];
	let proofNumber = 0;
	for (const [label, segments] of [
		['Goal', goal],
		['Example proof', exampleProof],
		['Description', description]
	] as const) {
		let current: Segment[] = [];
		let length = 0;
		const flush = () => {
			if (current.length)
				lines.push({
					number: label === 'Example proof' ? ++proofNumber : undefined,
					label,
					segments: current,
					...dialogueTimeline(current)
				});
			current = [];
			length = 0;
		};
		for (const segment of segments) {
			if (segment.kind !== 'text') {
				const block = segment.kind === 'math' ? segment.display : segment.block;
				if (block) flush();
				current.push(segment);
				length += 24;
				if (block) flush();
				continue;
			}
			for (const word of segment.text.match(/\n|[^\S\n]+|[^\s]+/gu) ?? []) {
				if (word === '\n') {
					flush();
					continue;
				}
				if (!current.length && /^\s+$/u.test(word)) continue;
				if (label !== 'Example proof' && length >= 86 && !/^\s+$/u.test(word)) flush();
				const last = current.at(-1);
				if (last?.kind === 'text') last.text += word;
				else current.push({ kind: 'text', text: word });
				length += Array.from(word).length;
			}
		}
		flush();
	}
	return lines;
}
