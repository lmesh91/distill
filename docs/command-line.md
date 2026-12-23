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

The files do not have to import `Distill`. What a file does import has to be built, and Lean has to find it: run `lake exe distill` in a project that has the file's imports. Imports that `Distill` does not have itself are loaded for each file, which takes a few seconds and up to 2 GB, so give only a few such files at a time.

## How it works

`checkFile` in `lean/Distill/Translation/File.lean` lets Lean check the file, as if it began with `import Distill`. `TranslatedDocument.update` then translates it, as in the editor. A file that `Distill` itself imports, such as one of Lean's library, would clash with its own names. It is checked against its own imports, and translated with the names and sentences of `Distill`.

`lake exe survey` uses the same functions to measure how much of Lean's library is explained.
