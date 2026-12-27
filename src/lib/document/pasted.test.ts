import test from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import {
	applyBlockOp,
	mapViewChangeToOp,
	projectView,
	serializeBlocks,
	type BlockDocument
} from './hybridDocument.ts';

const lean = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../../../lean');
const files = ['Tests', 'Distill/Library', 'Distill/English', 'Distill/Core', 'Survey']
	.map((folder) => path.join(lean, folder))
	.filter((folder) => fs.existsSync(folder))
	.flatMap((folder) =>
		fs.readdirSync(folder).flatMap((f) => (f.endsWith('.lean') ? [path.join(folder, f)] : []))
	);

/** What Lean says that a command can start with */
const commandWords = (
	'run_cmd run_meta run_elab builtin_initialize initialize register_option elab_rules macro_rules declare_syntax_cat ' +
	'simproc dsimproc omit include seal unseal opaque wording lean_form reprove prefer_lean unlock_limits ' +
	'#check #eval #print #guard_msgs #guard #reduce #synth proof_method distill_in_full tactic_extension ' +
	'binder_predicate recommended_spelling deriving public meta nonrec #exit tactic_internals'
).split(' ');

/** The code of a file without its comments. This does not use what is tested here. */
function codeOf(source: string): string {
	let out = '';
	for (let i = 0; i < source.length;) {
		if (source.startsWith('--', i)) while (i < source.length && source[i] !== '\n') i++;
		else if (source.startsWith('/-', i)) {
			const start = i;
			const isDoc = source.startsWith('/--', i);
			for (let depth = 0; i < source.length;) {
				if (source.startsWith('/-', i)) depth++;
				else if (source.startsWith('-/', i)) depth--;
				else {
					i++;
					continue;
				}
				i += 2;
				if (depth === 0) break;
			}
			if (isDoc) out += source.slice(start, i);
		} else if (source[i] === '"') {
			let end = i + 1;
			while (end < source.length && source[end] !== '"') end += source[end] === '\\' ? 2 : 1;
			out += source.slice(i, end + 1);
			i = end + 1;
		} else out += source[i++];
	}
	return (
		out
			.split('\n')
			.map((l) => l.trimEnd())
			// A document without these gets them.
			.filter((l) => l && l !== 'import Distill' && l !== 'open Distill Distill.English')
			.join('\n')
	);
}

const empty = (isRead: boolean): BlockDocument => ({
	structuredFromLean: isRead,
	commandWords,
	blocks: [{ id: 'pre', kind: 'prelude', rawLines: [''] }]
});

function added(doc: BlockDocument, text: string): BlockDocument {
	const shown = projectView(doc, 'english');
	const op = mapViewChangeToOp(doc, 'english', shown, {
		fromLine: shown.lines.length - 1,
		toLineExclusive: shown.lines.length,
		replacementLines: (shown.lines.at(-1) + text).split('\n'),
		fullText: shown.text + text
	});
	return op ? applyBlockOp(doc, op) : doc;
}

test('a file of Lean that is pasted into Document view keeps all of its code', () => {
	assert.ok(files.length > 100, 'there are files to paste');
	for (const file of files) {
		const source = fs.readFileSync(file, 'utf8').trimEnd();
		for (const isRead of [true, false])
			assert.equal(
				codeOf(serializeBlocks(added(empty(isRead), source))),
				codeOf(source),
				path.relative(lean, file)
			);
	}
});

test('a file of Lean that is typed line by line keeps all of its code', () => {
	const short = files.filter((f) => fs.statSync(f).size < 6000);
	for (const file of short) {
		const source = fs.readFileSync(file, 'utf8').trimEnd();
		let doc = empty(true);
		source.split('\n').forEach((line, i) => {
			if (i > 0) doc = added(doc, '\n');
			if (line) doc = added(doc, line);
		});
		assert.equal(codeOf(serializeBlocks(doc)), codeOf(source), path.relative(lean, file));
	}
});
