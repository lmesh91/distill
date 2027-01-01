import { EditorSelection, type Extension } from '@codemirror/state';
import { keymap, type EditorView } from '@codemirror/view';

/** Where a place can be drawn, from above and from the left. */
export interface Drawn {
	top: number;
	left: number;
}

/**
 * Where a line wraps, one place of the text is two on the screen: the end of a row and the start of the next one. `end` or `start` is where the arrow key goes that
 * came from the height `from`: to the next row in its direction. If both are on the way, the nearer row is meant, and if none is, nothing is wrong.
 */
export function rowMeant(
	from: number,
	isDown: boolean,
	end: Drawn,
	start: Drawn
): 'end' | 'start' | undefined {
	if (Math.abs(end.top - start.top) < 2) return;
	const isOnTheWay = (at: Drawn) => (isDown ? at.top > from + 2 : at.top < from - 2);
	const [endFits, startFits] = [isOnTheWay(end), isOnTheWay(start)];
	if (endFits && startFits) return isDown ? 'end' : 'start';
	return endFits ? 'end' : startFits ? 'start' : undefined;
}

/** The arrow keys up and down, for rows that begin with a formula. CodeMirror takes the place before one for the end of the row above, and draws the cursor there. */
export function cursorRow(): Extension {
	/**
	 * What is between two rows, such as an open explanation, gets its real height when it is drawn, and that can be after the editor has scrolled. So this looks
	 * again after each time that it had to scroll.
	 */
	const keepInSight = (view: EditorView, tries = 5) =>
		requestAnimationFrame(() =>
			view.requestMeasure({
				key: keepInSight,
				read: ({ state, scrollDOM }) => {
					const { head, assoc } = state.selection.main;
					const at = view.coordsAtPos(head, assoc || 1);
					const box = scrollDOM.getBoundingClientRect();
					if (!at) return 0;
					return at.bottom > box.bottom
						? at.bottom - box.bottom + 5
						: Math.min(at.top - box.top, 0);
				},
				write: (missing, { scrollDOM }) => {
					if (!missing) return;
					scrollDOM.scrollTop += missing;
					if (tries > 0) keepInSight(view, tries - 1);
				}
			})
		);
	const move = (isDown: boolean) => (view: EditorView) => {
		const { main: before, ranges } = view.state.selection;
		keepInSight(view);
		if (ranges.length > 1 || !before.empty) return false;
		const moved = view.moveVertically(before, isDown);
		const from = view.coordsAtPos(before.head, before.assoc < 0 ? -1 : 1)?.top;
		const [end, start] = [view.coordsAtPos(moved.head, -1), view.coordsAtPos(moved.head, 1)];
		if (from === undefined || !end || !start) return false;
		const meant = rowMeant(from, isDown, end, start);
		const assoc = meant === 'end' ? -1 : 1;
		// CodeMirror takes the same place for no move, also where it is in two rows.
		const isSame = moved.head === before.head;
		if (!meant || (moved.assoc === assoc && !isSame)) return false;
		const { head, bidiLevel, goalColumn } = moved;
		view.dispatch({
			selection: EditorSelection.create([
				EditorSelection.cursor(head, assoc, bidiLevel ?? undefined, goalColumn)
			]),
			scrollIntoView: true,
			userEvent: 'select'
		});
		return true;
	};
	return keymap.of([
		{ key: 'ArrowDown', run: move(true) },
		{ key: 'ArrowUp', run: move(false) }
	]);
}
