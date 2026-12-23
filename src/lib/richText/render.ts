/** Rich text as page elements, for the parts of the editor that are not Svelte components. */
import katex from 'katex';
import type { AtomInfo } from '../lean/client.ts';
import type { Segment } from './parse.ts';

/** `mark` is called with the element of every atom, to show that it can be pointed at. */
export function renderSegments(
	segments: Segment[],
	mark?: (element: HTMLElement, atom: AtomInfo) => void
): DocumentFragment {
	const frag = document.createDocumentFragment();
	for (const segment of segments) {
		if (segment.kind === 'text') {
			frag.append(segment.text);
			continue;
		}
		const span = document.createElement(segment.kind === 'code' ? 'code' : 'span');
		if (segment.kind === 'atom') {
			span.append(renderSegments(segment.children, mark));
			mark?.(span, segment.atom);
		} else if (segment.kind === 'code') {
			span.className = 'cm-distill-hover-inline-code';
			span.textContent = segment.code;
		} else {
			span.className = 'cm-distill-katex';
			katex.render(segment.tex, span, { throwOnError: false, strict: false });
		}
		frag.append(span);
	}
	return frag;
}
