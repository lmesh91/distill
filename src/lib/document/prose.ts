const LEAN_CMD_RE = /^(?:import|open|namespace|end|section|variable|universe|attribute|infixl?|infixr|prefix|postfix|notation|syntax|macro|set_option|export|mutual|deriving|private|protected|noncomputable|distill|theorem|lemma|example|def|inductive|structure|class|instance|axiom|abbrev|proof|where)\b|^(?:@\[|#[a-zA-Z]|--|\/-|-\/|\|)/;
const DECL_HDR_RE = /^(?:@\[[^\]]+\]\s*)?(?:(?:private|protected|noncomputable)\s+)?(?:distill\s+)?(?:theorem|lemma|example|def|inductive|structure|class|instance|axiom|abbrev)\b/;

export function isTopLevelProseLine(line: string): boolean {
	const t = line.trim();
	if (!t) return false;
	if (/^\s/.test(line)) return false;
	return !LEAN_CMD_RE.test(t);
}

export function wrapProseLinesForLean(lines: string[], trackDecls = false): string[] {
	const out: string[] = [];
	let inBlockComment = false;
	let inDecl = false;
	for (const line of lines) {
		const t = line.trim();
		if (inBlockComment) {
			out.push(line);
			if (t.includes('-/')) inBlockComment = false;
			continue;
		}
		if (t.startsWith('/-')) {
			out.push(line);
			if (!t.includes('-/')) inBlockComment = true;
			continue;
		}
		if (trackDecls) {
			if (inDecl) {
				if (!t || /^\s/.test(line) || /^(?:proof|where|\|)/.test(t)) {
					out.push(line);
					continue;
				}
				inDecl = false;
			}
			if (DECL_HDR_RE.test(t)) {
				inDecl = true;
				out.push(line);
				continue;
			}
		}
		if (t && !/^\s/.test(line) && !LEAN_CMD_RE.test(t)) {
			out.push(`/-! ${line.replace(/-\//g, '- /')} -/`);
		} else {
			out.push(line);
		}
	}
	return out;
}

export function unwrapDocCommentLines(lines: string[]): string[] {
	return lines.map((line) => {
		const m = line.match(/^\s*\/-!? ?(.*?) -\/$/);
		return m ? m[1].replace(/- \//g, '-/') : line;
	});
}

export function hasActiveDistillEnglishOpen(lines: string[]): boolean {
	let inBlockComment = false;
	for (const rawLine of lines) {
		let line = rawLine;
		if (inBlockComment) {
			const endIdx = line.indexOf('-/');
			if (endIdx < 0) continue;
			line = line.slice(endIdx + 2);
			inBlockComment = false;
		}
		// Strip inline block comments and detect unclosed block comments
		while (true) {
			const startIdx = line.indexOf('/-');
			if (startIdx < 0) break;
			const endIdx = line.indexOf('-/', startIdx + 2);
			if (endIdx < 0) {
				line = line.slice(0, startIdx);
				inBlockComment = true;
				break;
			}
			line = line.slice(0, startIdx) + line.slice(endIdx + 2);
		}
		const commentIdx = line.indexOf('--');
		if (commentIdx >= 0) line = line.slice(0, commentIdx);
		if (/^\s*open\b.*\bDistill\.English\b/.test(line)) return true;
	}
	return false;
}
