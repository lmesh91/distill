# Installing the Distill app

The app has everything in it: Distill, and the program that checks the proofs. You need no account and no network, and you do not have to know what Lean is.

You can also [try Distill without installing anything](try-it.md).

## Before you begin

- Distill needs **3 GB** of free space, and a computer with at least 8 GB of memory.
- **There is no public download yet.** If you test Distill, you got a link or a file from us. Choose the one for your computer:

| Your computer                          | The file ends with |
| -------------------------------------- | ------------------ |
| A Mac with Apple silicon (M1 or later) | `mac-arm64.dmg`    |
| A Mac with an Intel processor          | `mac-x64.dmg`      |
| Windows 10 or 11                       | `win-x64.exe`      |
| Ubuntu or Debian                       | `linux-amd64.deb`  |

On a Mac, the Apple menu → About This Mac says which one it is.

## On a Mac

1. Open the `.dmg`, and drag Distill into Applications.
2. Open Distill. macOS says that Apple could not check it. Click **Done**, and not "Move to Trash". Distill has no certificate from Apple yet, and this is what macOS says of every such app.
3. Open System Settings → Privacy & Security, scroll down to the line about Distill, and click **Open Anyway**.
4. Confirm it, with your password if macOS asks.

You do this once for each version. On a Mac that a school or company manages, step 3 may not be there.

## On Windows

1. Open the file. If Windows says "Windows protected your PC", click **More info**, then **Run anyway**. Distill has no certificate for Windows yet either.
2. Distill installs for you alone, so you need no administrator, and then opens.

## On Ubuntu or Debian

Open a terminal in the folder with the file:

```sh
sudo apt install ./Distill-*.deb
```

This also installs Bubblewrap, which keeps programs in a document away from your files.

## The first start

**The first start can take a minute or two**, above all on Windows, where a virus scanner reads every part of the app once. You can write meanwhile. Later starts take a few seconds. If Distill says that your computer took too long, click **Try again**.

A document from somebody else can contain programs. Distill keeps them away from your files. If your computer does not allow that, a shield at the top says so, and Distill asks before it checks such a document.

Then write [your first proof](first-proof.md), or click on the question mark: it opens a document with an example of everything.

## Where your work is

Distill keeps a draft of everything that you write, also if you never save it. You find the drafts in the File menu, and the folder with Help → **Show my drafts**. File → **Save** writes the document to a file of your own, which you can send to somebody.

## A new version, and removing Distill

Install the new version over the old one. Your drafts stay.

- **Mac:** drag Distill from Applications to the Trash.
- **Windows:** Settings → Apps → Installed apps → Distill → Uninstall.
- **Ubuntu or Debian:** `sudo apt remove distill-desktop`

Your drafts stay there, too. If you want nothing to be left, open their folder with Help → **Show my drafts** first. Everything that Distill keeps is in the folder above it, so delete that one after you have removed Distill.

## If something does not work

- **A sentence is not read, or a step is not accepted:** File → **Report a problem…**. It fills in a form on GitHub, which you read before you send it.
- **Distill itself does something wrong:** Help → **About this Distill** has a button that copies what we need to know: the version, your system, and the last errors. It has no text of your documents, but an error can name a file. Put it into the report.
- **It does not open at all:** tell us what your system says, best with a picture.
