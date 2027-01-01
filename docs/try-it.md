# Trying Distill without installing it

[GitHub Codespaces](https://github.com/features/codespaces) can run Distill on a machine of GitHub, with Lean. You open it in the browser, also on a phone.

1. Open `https://github.com/codespaces/new?repo=lmesh91/distill`, choose the branch, and press **Create codespace**.
2. The first time, wait until the terminal says `Distill is at https://…/e2e-lean`. It installs Lean and builds everything, which takes a while. Later starts take about a minute.
3. Open that address. It is the editor by itself: no account, no database, no levels.

To see newer work, run `git pull && scripts/try/prepare.sh && scripts/try/start.sh` in the terminal.

Only the GitHub account that owns the codespace can open the address, because the port is private. **Leave it private:** a document can contain programs, and whoever opens the page can run them on that machine.

A codespace stops by itself after half an hour without use. It uses the free hours of the account that has created it, so stop or delete it at [github.com/codespaces](https://github.com/codespaces) when you are done.
