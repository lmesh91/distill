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

A component never asks whether it is in the app. If something has to differ, it becomes a part of `Platform`.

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

Drafts are kept in the page's storage, as in a browser, and are written to the disk at once. When the app opens again it goes on with the draft that was open. The page never sees a path: `desktop/shell/files.ts` gives it a name for each file that the person has chosen, and it can only write to those.

## Lean files can run programs

`#eval`, `run_cmd`, macros and tactics in a file run as soon as Lean checks it, with everything that Lean may do. In the app that is somebody's own computer, so:

- **Lean runs in a sandbox where there is one.** It can read itself, write to an empty folder that is deleted afterwards, and has no network. Linux has this with [Bubblewrap](https://github.com/containers/bubblewrap), and macOS with `sandbox-exec`. At every start the app has Lean try to read and to write a file outside, and only relies on a sandbox in which both fail. So far this has only been seen to work on Linux.
- **Without one, the app asks before it opens a file** that it has not saved or been allowed to open before. Windows has no such command, so the app always asks there. If the person agrees, nothing holds the file back.
- **Text that is pasted is not asked about.** Files that are dropped or pasted into the window are refused, and have to be opened in the File menu.
- The sandbox does not limit time or memory, unlike the one for submissions.

The page is kept in by the usual means of Electron: an isolated and sandboxed page without Node, a preload script with five functions, a content security policy that allows no script from elsewhere, no navigation, no new windows and no permissions.

## Packages

The workflow `Desktop packages` (`.github/workflows/desktop.yaml`) makes them on each system, runs the test on the packed app, and keeps them with the run. It is started by hand or by a tag `desktop-v…`, and publishes nothing. For Linux there is a `.deb`, for macOS a `.dmg` for each kind of processor, and for Windows an installer that needs no administrator.

Lean's library is most of the size: the `.deb` has 590 MB, and 2.7 GB when it is installed. More than half of it is `.olean.private`, which holds Lean's own proofs and definitions. Lean refuses to import its library without these files.

To sign them, add these secrets to the repository. Without them the packages are made, and macOS and Windows warn whoever opens them.

| Secret                                                     | What it is                                                     |
| ---------------------------------------------------------- | -------------------------------------------------------------- |
| `MAC_CERTIFICATE`, `MAC_CERTIFICATE_PASSWORD`              | A "Developer ID Application" certificate as a `.p12` in Base64 |
| `APPLE_ID`, `APPLE_APP_SPECIFIC_PASSWORD`, `APPLE_TEAM_ID` | For notarizing, which macOS asks for besides the signature     |
| `WINDOWS_CERTIFICATE`, `WINDOWS_CERTIFICATE_PASSWORD`      | A certificate for signing code as a `.pfx` in Base64           |
