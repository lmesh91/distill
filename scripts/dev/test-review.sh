#!/bin/bash
# test-review.sh: whether review.py notices a change after the review, and only then. In a repository of its own.
set -eu
review=$(cd "$(dirname "$0")" && pwd)/review.py
temp=$(mktemp -d); trap 'rm -rf "$temp"' EXIT
export GIT_CONFIG_GLOBAL=/dev/null GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
cd "$temp"; git init -q -b dev; mkdir docs
seq 1 40 > a; echo x > b; echo ledger > docs/REVIEWS.md; git add .; git commit -qm start
git update-ref refs/remotes/origin/dev dev; git checkout -qb topic
yes() { python3 "$review" check origin/dev > /dev/null || { echo "FAILED: $1 should count as reviewed"; exit 1; }; }
no() { if python3 "$review" check origin/dev > /dev/null; then echo "FAILED: $1 should not count as reviewed"; exit 1; fi; }
commit() { git add -A; git commit -qm "$1"; }
sed -i 's/^20$/twenty/' a; commit change; no "a change without a review"
python3 "$review" record "nothing" > /dev/null; yes "the reviewed change"
echo more >> docs/REVIEWS.md; commit ledger; yes "a line in the ledger"
git checkout -q dev; sed -i '1i zero' a; echo y > c; commit other; git update-ref refs/remotes/origin/dev dev
git checkout -q topic; git merge -q dev -m merge; yes "a merge of dev"
sed -i 's/^twenty$/  twenty/' a; commit space; no "a change of spaces"
git reset -q --hard HEAD~1; yes "the change without that"
printf '\0\1' > d; commit binary; no "a new binary file"
python3 "$review" record "nothing" > /dev/null; yes "the binary file"
printf '\0\2' > d; commit binary2; no "another content of a binary file"
git reset -q --hard HEAD~1; mkdir lean; echo z > lean/x; chmod +x lean/x; commit new; no "a new file"
python3 "$review" record "nothing" > /dev/null; yes "the new file"; chmod -x lean/x; commit mode; no "another mode of a file"
git reset -q --hard HEAD~1; echo dirty >> b
if python3 "$review" record "nothing" > /dev/null; then echo "FAILED: recorded with changes that are not committed"; exit 1; fi
echo "review.py notices every change after a review."
