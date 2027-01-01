import { cursorLineDown, cursorLineUp } from '@codemirror/commands';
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
	const move = (isDown: boolean) => (view: EditorView) => {
		const before = view.state.selection.main;
		const from = view.coordsAtPos(before.head, before.assoc < 0 ? -1 : 1)?.top;
		if (!(isDown ? cursorLineDown : cursorLineUp)(view)) return false;
		const { main, ranges } = view.state.selection;
		const [end, start] = [view.coordsAtPos(main.head, -1), view.coordsAtPos(main.head, 1)];
		if (from === undefined || ranges.length > 1 || !main.empty || !end || !start) return true;
		const meant = rowMeant(from, isDown, end, start);
		const assoc = meant === 'end' ? -1 : 1;
		if (meant && main.assoc !== assoc)
			view.dispatch({
				selection: EditorSelection.create([
					EditorSelection.cursor(main.head, assoc, main.bidiLevel ?? undefined, main.goalColumn)
				])
			});
		return true;
	};
	return keymap.of([
		{ key: 'ArrowDown', run: move(true) },
		{ key: 'ArrowUp', run: move(false) }
	]);
}
