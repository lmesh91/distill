#!/bin/sh
# Prepares lean/mathlib/ in a new git worktree: Mathlib is shared with the main checkout (7 GB, only
# read), and what is already built of Distill is copied. Run it once, from anywhere in the worktree.
set -e
here=$(git rev-parse --show-toplevel)
main=$(dirname "$(git rev-parse --path-format=absolute --git-common-dir)")
[ "$here" != "$main" ] || { echo "this is the main checkout"; exit 1; }
mkdir -p "$here/lean/mathlib/.lake"
[ -e "$here/lean/mathlib/.lake/packages" ] || ln -s "$main/lean/mathlib/.lake/packages" "$here/lean/mathlib/.lake/packages"
[ -e "$here/lean/.lake" ] || cp -r --reflink=auto "$main/lean/.lake" "$here/lean/.lake"
cd "$here/lean/mathlib" && lake build DistillMathlib DistillMathlibTests
