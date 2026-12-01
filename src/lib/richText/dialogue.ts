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
