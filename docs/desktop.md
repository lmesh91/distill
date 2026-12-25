# The desktop app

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

Every document that is edited or came from a file is a draft as well, in the page's storage, which is written to the disk at once. When the app opens again it goes on with the one that was open. The bar shows the name of the file and "Saved", "Edited", or "Draft" for a document that is in no file.

The page never sees a path. The main process has a record of each document (`desktop/shell/documents.ts`, in `documents.json`): its file, what was in there when they were last the same, and whether its programs may run. The page and its drafts only have the name of the record. So two drafts of one file cannot write over each other, and the app notices when another program has changed the file.

A file is saved by putting a new one in its place, so it has the old text or the new one if the disk is full or the computer stops (`desktop/shell/write.ts`). Where that is not possible, the app says so and asks. Byte order marks and line ends that the author did not touch stay as they were. Extended attributes and access lists do not.

## Lean files can run programs

`#eval`, `run_cmd`, macros and tactics in a file run as soon as Lean checks it, with everything that Lean may do. In the app that is somebody's own computer, so:

- **Lean runs in a sandbox where there is one.** It can read itself, write to empty folders that are deleted afterwards, and has no network. Linux has this with [Bubblewrap](https://github.com/containers/bubblewrap), and macOS with `sandbox-exec`. When it starts, the app has Lean try to read and to write a file outside, and only relies on a sandbox in which both fail. So far this has only been seen to work on Linux.
- **Without one, a document from a file is shown and not checked** until the person agrees. Windows has no such command, so this is always so there. If the person agrees, nothing holds the file back.
- **If the app cannot find out in time,** it asks before it checks any document at all.
- The shield in the bar says which of these it is.

The decision is made in one place, `desktop/shell/gate.ts`, where text goes to Lean. It goes by the document's record, so a draft of somebody else's file stays theirs, also after an edit, a restart or without the record. Text that is typed or pasted into an own document counts as the author's. Files that are dropped or pasted into the window are refused, and have to be opened in the File menu.

What the sandbox does not do:

- It does not limit time or memory, unlike the one for submissions. A document that keeps Lean busy can be stopped after ten seconds. On Linux its two folders are in memory and hold 64 MB each.
- On Linux, Lean can still read the system's libraries (`/usr/lib` and the like), and `/proc/self/mountinfo` tells it in which folder Distill is installed. It cannot see the app's environment, open files or other processes.

The page is kept in by the usual means of Electron: an isolated and sandboxed page without Node, a preload script with a few functions, a content security policy that allows no script from elsewhere, no navigation, no new windows and no permissions.

## Packages

The workflow `Desktop packages` (`.github/workflows/desktop.yaml`) makes them on each system, runs the test on the packed app, and keeps them with the run. It is started by hand or by a tag `desktop-v…`, and publishes nothing. For Linux there is a `.deb`, for macOS a `.dmg` for each kind of processor, and for Windows an installer that needs no administrator.

Lean's library is most of the size: the `.deb` has 590 MB, and 2.7 GB when it is installed. More than half of it is `.olean.private`, which holds Lean's own proofs and definitions. Lean refuses to import its library without these files.

### Opening a package without a certificate

There is no Apple Developer ID and no certificate for Windows, so both systems warn whoever opens the app. **Nobody has tried this on a Mac or on Windows yet.** These are the steps to give to a tester.

**macOS** (Apple says the same in [Open apps safely on your Mac](https://support.apple.com/102445)):

1. Get the file for your Mac: `arm64` for Apple silicon (M1 and later), `x64` for Intel. Open the `.dmg` and drag Distill into Applications.
2. Open Distill. macOS says that Apple could not check it for malicious software. Click **Done**, and not "Move to Trash".
3. Open System Settings → Privacy & Security, scroll down to the line about Distill, and click **Open Anyway**.
4. Confirm, with your password if macOS asks for it. After that Distill opens like any other app, until you install a new version.

On a Mac that a school or company manages, step 3 may not be there. If macOS says that the app is damaged, tell us: that would be a mistake in the package.

**Windows** shows "Windows protected your PC". Click **More info**, then **Run anyway**.

Why the Mac build is still signed: on Apple silicon [every program needs a signature](https://developer.apple.com/documentation/macos-release-notes/macos-big-sur-11_0_1-universal-apps-release-notes), but one that names nobody is enough. electron-builder signs nothing if it finds no certificate, so `electron-builder.yml` asks for this kind (`identity: '-'`), for the app and for each program and library of Lean in it. The workflow checks these signatures, and starts the packed app.

### What a tester has to try

These cannot be seen from the workflows or from Linux:

- **Ubuntu 24.04 and later, from the installed `.deb`:** does the app start, and does the shield say "Your files are protected"? Ubuntu restricts what Bubblewrap needs, and both workflows switch that off, so they would not notice. If the shield says "not protected", the app still works, and asks.
- **macOS:** the steps above, the shield, checking a proof, and saving a file.
- **Windows:** everything: the start, checking a proof, opening and saving, that a file from somebody else is not checked before the question, and that no Lean is left when the app is closed.

### Signing, for later

With these secrets in the repository, the same workflow signs the packages, and the warnings go away.

| Secret                                                     | What it is                                                     |
| ---------------------------------------------------------- | -------------------------------------------------------------- |
| `MAC_CERTIFICATE`, `MAC_CERTIFICATE_PASSWORD`              | A "Developer ID Application" certificate as a `.p12` in Base64 |
| `APPLE_ID`, `APPLE_APP_SPECIFIC_PASSWORD`, `APPLE_TEAM_ID` | For notarizing, which macOS asks for besides the signature     |
| `WINDOWS_CERTIFICATE`, `WINDOWS_CERTIFICATE_PASSWORD`      | A certificate for signing code as a `.pfx` in Base64           |
