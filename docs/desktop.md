# The desktop app

This is about how the app is made. [Installing it](install.md) is for whoever uses it.

The sandbox in a window of its own, with Lean on the same computer. It needs no account, no server and no network, and somebody without Lean can use it. It is the same page as `/app/lean` on the site, and the same Lean package.

## What is shared, and what is not

| Part                                            | Where                                                                                        |
| ----------------------------------------------- | -------------------------------------------------------------------------------------------- |
| The sandbox, its editors, the language client   | `src/lib/`, as on the site                                                                   |
| Lean and Distill's Lean code                    | `lean/`, as on the site                                                                      |
| Running a language server                       | `relay/leanServer.ts`, used by the relay and the app                                         |
| Bubblewrap's arguments                          | `src/lib/server/leanSandbox.ts`, used for submissions and by the app                         |
| What the sandbox needs from where it runs       | `Platform` in `src/lib/platform/platform.ts`                                                 |
| … on the site                                   | `src/lib/platform/web.ts`: a WebSocket to the relay, uploads and downloads, `sessionStorage` |
| … in the app                                    | `desktop/app/platform.ts`: `window.distill`, which `desktop/shell/preload.ts` provides       |
| The page around the sandbox                     | `desktop/app/routes/`, a SvelteKit project whose `$lib` is `src/lib`                         |
| The program: window, menu, files, starting Lean | `desktop/shell/`                                                                             |

A component never asks whether it is in the app. If something has to differ, it becomes a part of `Platform`, or a place that the page fills: the app has no bar but the sandbox's, and puts the logo and the switch for dark mode there (`barStart` and `barEnd`). Music, sounds and their controls belong to the levels, so the site provides them, and the app has none.

## Working on it

`lake` has to be on PATH, as for the site.

```sh
npm install
cd desktop && npm install
npm run lean      # Lean and Distill for the app, in desktop/dist/lean. Again when lean/ has changed
npm run build     # the page and the program
npm start
npm test          # starts the real app; on a server, xvfb-run -a npm test
npm run package   # the packages for this system, in desktop/dist/packages
```

`DISTILL_APP=path/to/the/packed/program npm test` tests a package.

## Lean in the app

The app comes with Lean, so it works without a network from the first start. `desktop/scripts/stage-lean.ts` takes `lean`, its shared library and the compiled `Init`, `Std` and `Lean`: `import Distill` needs almost all of them, and any Lean document here can import the rest. Lake, the C compiler, the sources and the `.ilean` files stay out.

The app starts `lean --server` with Distill's compiled code as a plugin, where the relay starts `lake serve`. So there is no Lake project at the user's side, and nothing is built or written there.

## Files and drafts

Every document that is edited or came from a file is a draft as well. When the app opens again it goes on with the one that was open.

### One owner

The text on the page, the draft, the file and what the bar says can only be right together. So one module in the main process knows all of them, `desktop/shell/documents.ts`. For each document it has the text on the page, the draft on the disk, what Distill last read from the file or wrote to it, what is in the file now, and what is just being written. The page says what it shows, in a pause and otherwise every 0.7 seconds, and shows what it is told.

Each fact has one place:

| What                                              | Where                                          |
| ------------------------------------------------- | ---------------------------------------------- |
| The text of a document                            | its draft, one file in `drafts`                |
| Its file, what was in there, and whose text it is | `documents.json`                               |
| What is in the file now                           | the file, which is looked at again each second |

How they are to each other is never written down. The functions in `desktop/shell/state.ts` work it out each time, and everything else follows from them: what the bar says, which notices there are, what a start opens and what closing the window asks.

| The bar      | What is so                                                                    |
| ------------ | ----------------------------------------------------------------------------- |
| Saved        | The file has the text that is on the page                                     |
| Edited       | The file has what Distill last read or saved, and the page has something else |
| File changed | The file has something that Distill did not write there from this document    |
| Not saved    | The file is gone, or there is no file, and no draft can be written            |
| Draft        | The document is in no file                                                    |

If something about documents has to change, it changes there, and not in a component. `state.test.ts` has a table of all states. `sequences.test.ts` plays random sequences of typing, opening, saving, other programs, full disks and crashes, and checks after each step that no text is lost without a question and that the bar is right. It names the seed when it fails: `SEED=12 node --test desktop/shell/sequences.test.ts`, and `SEEDS=10000` tries more of them.

A component sees this as a `Desk` (`src/lib/platform/platform.ts`). The site has another one, `src/lib/platform/tabDesk.ts`, since a browser has several tabs with the same drafts, and no files. `tabDesk.test.ts` plays random sequences with two tabs and one storage. When the page speaks to its desk is in `src/lib/platform/showing.ts`, for both.

### Files that hang

A drive of another computer can hang for minutes, and whoever has asked it hangs, too: Node has four places for such questions, and a process that waits for one cannot even end. So the author's files are read and written by a process of their own, `desktop/shell/helper.ts`, which `files.ts` speaks to. If three of its questions have had no answer for two seconds, it is left alone, and another one is started. Drafts and `documents.json` are the app's own files, and stay in the main process, so nothing that the author's drives do can hold them up. A save is not waited for by anything else either: only what comes before and after it has its turn with the other work on files, and after five seconds the author hears that it is not done.

### What it does

- **Opening a file again**, from the menu, by dropping it on the window or by another name of it, gives the same document. If the author has changes that are not in the file, they see those, and the file is one click away. If the file has changed as well, the file opens, and the changes are one click away.
- **A start** shows the text that was there last. If the author had changed nothing since it was in the file, and the file has something newer, it shows the file. An older text stays in the list, and the author hears of it if it was theirs.
- **Closing the window** waits until the page has said what it shows, and until files and drafts are written (`desktop/shell/closing.ts`). What is typed meanwhile is written, too. If a draft cannot be, the person can save the document, stay, or close without it, and all documents that this is about are named. If the page is busy for two seconds, or a file takes ten, the person can wait, go back to the document or close anyway. Whatever hangs, they are never stuck.
- **A full disk** is noticed, the older version stays until the new one is there, and the app goes on trying. Deleting drafts makes room at once.
- **Saving** puts a new file in the place of the old one, so there is the old text or the new one if the disk is full or the computer stops (`desktop/shell/write.ts`). Where that is not possible, the app says so and asks. It is noted before what will be written, so what a crash leaves is cleared away at the next start, or kept if it is the only copy. If the author saves elsewhere while a save hangs, and Distill ends before that, a hidden `.distill-….new` stays next to the first file. Byte order marks and line ends that the author did not touch stay as they were. Extended attributes and access lists do not.
- **A draft that is damaged** is not deleted. The app says so, and shows where it is.
- **Opening from the system,** such as "Open with" or a file after the command, reaches the window that is there (`given` in `desktop/shell/main.ts`). The app offers itself for `.lean` on macOS and Linux, and leaves the program that is set for it.

The page never sees a path. It only has a name for each document.

## Two kinds of protection

Two things in the app are called a sandbox elsewhere, and they have nothing to do with each other:

|                        | The window                                                                                                                                                                | Lean                                                                                         |
| ---------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | -------------------------------------------------------------------------------------------- |
| What could go wrong    | A mistake in the page lets a document run JavaScript                                                                                                                      | A document contains a program, and Lean runs it. That is no mistake: Lean is made for it     |
| What stands in the way | Chromium's sandbox, and Electron's settings: no Node in the page, a preload script with a few functions, a content security policy, no navigation, windows or permissions | A sandbox of the system around Lean's processes, where there is one: `desktop/shell/lean.ts` |
| Where                  | Every system                                                                                                                                                              | Linux with Bubblewrap, macOS with `sandbox-exec`, Windows with Distill's `confine.exe`       |
| In the app             | Not mentioned                                                                                                                                                             | A shield in the bar if it does not hold, and Help → About this Distill                       |

**The first says nothing about the second.** Lean is a program of its own beside the window, and the window's sandbox does not hold it. In this file, "the sandbox" is the one around Lean.

## Lean documents can run programs

`#eval`, `run_cmd`, macros and tactics in a document run as soon as Lean checks it, with everything that Lean may do. In the app that is somebody's own computer, so:

- **Lean runs in a sandbox where there is one.** It can read itself, write to empty folders that are deleted afterwards, and has no network. Linux has this with [Bubblewrap](https://github.com/containers/bubblewrap), macOS has `sandbox-exec`, and for Windows Distill brings [its own](#the-sandbox-for-windows). When it starts, the app has Lean try to read and to write a file outside, and only relies on a sandbox in which both fail. `desktop.yaml` tests this on all three.
- **Without one, the app only shows what is not the author's own.** It can be read and edited, but Lean does not get it, so there is no translation and no result. Linux without Bubblewrap is such a case. "Check it…" asks whether the person trusts the author. If they agree, nothing holds the document back.
- **If the app cannot find out in time,** it only shows any document at all until the person agrees or has it try again. It tries for 20 seconds, and then once more for 90, since the first start after installing can be slow.

The decision is made in one place, `desktop/shell/gate.ts`, where text goes to Lean.

### What a report has

Help → About this Distill shows and copies the version, the system, whether there is a sandbox, and the last errors from `log.txt` in the app's folder (`desktop/shell/details.ts`). None of it is text of a document, but an error can name a file, with `~` for the person's folder. Nothing is sent. The window opens one address in the browser without a question, the form for a new issue of Distill. For a link in a document (`desktop/shell/links.ts`), it first shows where the link leads.

Help → Licences opens the licences of the npm packages and fonts that are in the app. The build writes the list from what it has put in (`desktop/scripts/licences.ts`), and fails if one of them has no text.

### Whose text it is

The main process keeps this for each document, and it holds for its drafts, after an edit, when it is saved and opened again, and after a restart. What is not known counts as somebody else's.

- **A new document** is the author's own, with everything that they type.
- **A document from a file** is not, unless Distill has saved exactly this text for the author, or they have allowed it.
- **Text that is pasted or dropped into an own document** changes nothing if it cannot run anything: English, and plain definitions and theorems with their proofs. If it can, the document is not the author's own any more. After an undo it is checked again, and after a redo it is not.
- **Text that was copied in the app** from an own document changes nothing. From somebody else's document it counts as pasted from outside.
- **Files** that are dropped or pasted into the window are opened, as in the File menu. Their text does not go into the document that is open.

What counts as able to run something is in `desktop/shell/programs.ts`. The paste is judged with the command that it stands in, and it counts if there is one of these in it, also in a comment:

- a command such as `#eval`, `#guard`, `run_cmd`, `initialize`, `macro`, `syntax`, `elab` or `simproc`, or any other with `#` that does more than show something
- `by_elab`, `run_tac`, `native_decide`, `bv_decide`, `unsafe`, `include_str`, or a type of programs such as `IO` or `MetaM`
- an attribute that is not on a list of those that only describe a theorem, such as `simp` and `ext`, and a setting that is not about proofs
- Distill's commands that teach it new words, and a string with `\x`, `\u` or a line end that is left out, which could hide a word

This goes by words and does not understand the text, so it errs towards asking. `desktop/e2e/words.ts` asks Lean for its commands and attributes, and fails when there is one that nobody has looked at. A file is never judged in this way: a mistake in the list should cost as little as possible.

### Memory and time

Lean gets half of the computer's memory for the editor's documents, but at least 2 GB and at most 8 GB, and five minutes for one version of a document. After that the app ends it, says why, and leaves the document as it is. "Check it again" goes on, usually after an edit. After ten seconds the author can also stop it by hand. `desktop/shell/limits.ts` has the numbers.

On Linux and macOS the app looks at the memory of Lean's processes twice a second, and every three seconds while nothing is checked, so a document can go over the limit for a moment. On every system Lean has a limit of its own as well, which it checks only while it interprets or elaborates. On Windows the sandbox limits all of them together. The computer's processors are not limited.

### What the sandbox around Lean leaves open

On Linux, Lean can read the system's libraries (`/usr/lib` and the like), and `/proc/self/mountinfo` tells it in which folder Distill is installed. It cannot see the app's environment, open files or other processes. Its two folders are in memory and hold 64 MB each.

On macOS, Lean can also ask for the size and the dates of a file whose path it knows (`file-read-metadata`), and has what Apple's `system.sb` allows every program, such as the version of the system. It cannot read what is in the files, or list a folder.

### The sandbox for Windows

Windows can confine a process without administrator rights, but has no command for it. So the app brings one, `desktop/confine/confine.c`, which `npm run lean` compiles on Windows with `gcc`:

- `confine allow FOLDER…` puts into the permissions of Lean's folders that the sandbox may read them. Every file has them, so this takes a while. It is done at the first start, and again if Lean does not work in the sandbox, since an update may have brought new files.
- `confine run --write FOLDER --memory MEGABYTES -- lean.exe …` starts Lean in an [AppContainer](https://learn.microsoft.com/en-us/windows/win32/secauthz/implementing-an-appcontainer) and a [job](https://learn.microsoft.com/en-us/windows/win32/procthread/job-objects), and hands on its three streams. The container has no network, and opens only what names it, or what all apps from the store may read, such as Windows itself and `Program Files`. The job limits the memory of all processes together, and ends every one of them when `confine` ends, however that happens.

If anything goes wrong, `confine` ends, and Lean is not started. The app then has Lean try to get out, as on the other systems, so a mistake leads to "only shows documents" and not to a false promise.

`desktop/confine/confine.test.ts` tries with Node what a program could do: read, change and list files, start another process, and reach this computer or the network. Each attempt is first seen to work without the sandbox. It runs on Windows, in the job `confine` of `desktop.yaml`.

What it leaves open: drives without permissions, such as many USB sticks, are not protected by them. Windows gives the container a folder for temporary files in `AppData\Local\Packages`, which stays. The clipboard is not blocked by the job, because Windows does not allow that for an app that is in another job.

## Packages

The workflow `Desktop packages` (`.github/workflows/desktop.yaml`) makes them on Linux, on macOS for both kinds of processors, and on Windows. On each it runs the tests of the app against the package that it has just made, on Linux after installing it. **A package is only kept with the run if the tests have run on its own system and passed.** A few of them have to pass on every system, so leaving tests out is not enough (`desktop/scripts/package-tests.ts`), and a list of what was tested comes with each package. The workflow runs for a pull request from `dev` to `main`, for a branch `desktop/…`, for a tag `desktop-v…` and by hand. It publishes nothing. For Linux there is a `.deb`, for macOS a `.dmg` for each kind of processor, and for Windows an installer that needs no administrator.

Lean's library is most of the size: the `.deb` has 590 MB, and 2.7 GB when it is installed. More than half of it is `.olean.private`, which holds Lean's own proofs and definitions. Lean refuses to import its library without these files.

### Opening a package without a certificate

There is no Apple Developer ID and no certificate for Windows, so both systems warn whoever opens the app. The tests of the packed app pass on Linux, macOS and Windows, on the machines of GitHub. **No person has installed it on a Mac or on Windows yet**, and the tests do not see what the systems ask at the first start. These are the steps to give to a tester.

**macOS** (Apple says the same in [Open apps safely on your Mac](https://support.apple.com/102445)):

1. Get the file for your Mac: `arm64` for Apple silicon (M1 and later), `x64` for Intel. Open the `.dmg` and drag Distill into Applications.
2. Open Distill. macOS says that Apple could not check it for malicious software. Click **Done**, and not "Move to Trash".
3. Open System Settings → Privacy & Security, scroll down to the line about Distill, and click **Open Anyway**.
4. Confirm, with your password if macOS asks for it. After that Distill opens like any other app, until you install a new version.

On a Mac that a school or company manages, step 3 may not be there. If macOS says that the app is damaged, tell us: that would be a mistake in the package.

**Windows** shows "Windows protected your PC". Click **More info**, then **Run anyway**.

Why the Mac build is still signed: on Apple silicon [every program needs a signature](https://developer.apple.com/documentation/macos-release-notes/macos-big-sur-11_0_1-universal-apps-release-notes), but one that names nobody is enough. electron-builder signs nothing if it finds no certificate, so `electron-builder.yml` asks for this kind (`identity: '-'`), for the app and for each program and library of Lean in it. The workflow checks these signatures, and starts the packed app.

### What is known and left as it is

- A file whose lines all end with a lone carriage return, as on very old Macs, opens, but Lean does not finish with it. It can be stopped, and the file stays as it is.
- A file of a megabyte opens, but typing in it is slow. More than 5 MB is refused, unless Distill has saved it.
- Undo goes back past the opening of a file, to the document before it.
- In a folder where Distill may write to a file but not make a new one, it asks once for each file and session whether to write over it in place.
- If `documents.json` cannot be written, the app says so and tries again. If a document has moved to another file meanwhile, the record is deleted rather than left wrong. Until it can be written, the next start knows no files: it opens the last draft and asks where to save it.
- What was typed in the last second before the computer stops can be missing.
- If another program writes to a file, the bar can go on saying "Saved" for up to a second.
- Drafts from builds before the first beta are not taken over.

### What a tester has to try

The packages are made and tested by GitHub's machines. These things need a person:

- **Ubuntu 24.04 and later, from the installed `.deb`:** does the app start without a shield in the bar, which would be a warning? Ubuntu restricts what Bubblewrap needs. The workflow starts the app with that restriction, and its pictures show the bar, but does not insist on it. If there is a shield, the app still works, and only shows what is not the author's own.
- **macOS:** the steps above, that there is no shield, checking a proof, and saving a file.
- **Windows:** everything: the start, checking a proof, opening and saving, that a file from somebody else is checked in the sandbox, that a document with too much memory is stopped, that text is not lost when the disk is full, and that no Lean is left when the app is closed.

### Signing, for later

With these secrets in the repository, the same workflow signs the packages, and the warnings go away.

| Secret                                                     | What it is                                                     |
| ---------------------------------------------------------- | -------------------------------------------------------------- |
| `MAC_CERTIFICATE`, `MAC_CERTIFICATE_PASSWORD`              | A "Developer ID Application" certificate as a `.p12` in Base64 |
| `APPLE_ID`, `APPLE_APP_SPECIFIC_PASSWORD`, `APPLE_TEAM_ID` | For notarizing, which macOS asks for besides the signature     |
| `WINDOWS_CERTIFICATE`, `WINDOWS_CERTIFICATE_PASSWORD`      | A certificate for signing code as a `.pfx` in Base64           |
