# Distill on the command line

`lake exe distill` translates Lean files without the editor. Run it in `lean/`:

```sh
lake exe distill Distill/Levels/Demo.lean
```

It prints the English of every declaration. You can give it several files.

| Option    | What it does                                                                                     |
| --------- | ------------------------------------------------------------------------------------------------ |
| `--json`  | Prints what `Distill.inspect` sends to the editor, one line for each file, with the file's name  |
| `--check` | Prints only the steps that Distill cannot explain, with file and line, and fails if there is one |

It also fails when Lean reports an error in a file. The errors go to the standard error output. The exit code is 1 when it fails, and 2 when the options are wrong.

## Is it verified?

```sh
lake exe distill verify proof.lean          # for people
lake exe distill verify --json proof.lean   # for programs, one line of JSON for each file
```

This is the way to ask without the editor, for a script, for CI, or for an agent that writes proofs. A file is verified under the same conditions as in the editor. The exit code is 0 if every file is verified, 1 if one is not, and 2 if one could not be checked at all.

**Files that other people have written:** Lean runs programs that a file has, such as `#eval` and `run_cmd`, while it checks the file. A program can do whatever you can do on your computer, and change every answer. So `verify` looks for them first. If it finds something that could be one, it does not check the file, says so, and the file counts as not verified. If you trust the file, use `--trust`. A file can also be flagged that has no program, since this looks at words and not at what they do. The other commands on this page run every program.

```json
{
	"file": "proof.lean",
	"verified": false,
	"reasons": ["line 4: theorem subset: it depends on sorry"],
	"declarations": [{ "name": "subset", "line": 4, "status": "partial" }],
	"problems": [
		{
			"severity": "error",
			"message": "'x' is an element and 'B' is a set, so 'x ⊆ B' does not make sense. Did you mean 'x ∈ B'?",
			"line": 10,
			"column": 8,
			"endLine": 10,
			"endColumn": 13,
			"offers": []
		}
	]
}
```

Lines and columns count from 1, and a column is a character. An offer is a sentence that Distill can read and that may have been meant: to accept it, put its `newText` in its place. A warning does not keep a file from being verified by itself, and `reasons` says what does.

The files do not have to import `Distill`. What a file does import has to be built, and Lean has to find it: run `lake exe distill` in a project that has the file's imports. Give it files with the same imports in one call: they are imported once, so homework takes about a second and 0.2 GB before its proofs are checked. Each time the imports change from one file to the next, another process checks the files from there on.

## How it works

`checkFile` in `lean/Distill/Translation/File.lean` lets Lean check the file, as if it began with `import Distill`. `TranslatedDocument.update` then translates it, as in the editor. A file that `Distill` itself imports, such as one of Lean's library, would clash with its own names. It is checked against its own imports, and translated with the names and sentences of `Distill`.

`lake exe survey` uses the same functions to measure how much of Lean's library is explained.
