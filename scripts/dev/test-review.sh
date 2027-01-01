#!/bin/bash
# test-review.sh: whether review.py notices every change after a review, and only those. In a repository of its own.
set -eu
review=$(cd "$(dirname "$0")" && pwd)/review.py
temp=$(mktemp -d); trap 'rm -rf "$temp"' EXIT
export GIT_CONFIG_GLOBAL=/dev/null GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
cd "$temp"; git init -q -b dev; mkdir docs
block() { printf 'job:\n  a: 1\n  v: %s\n  b: 2\n' "$1"; }
seq 1 40 > a; { block no; block no; } > same; echo x > b; echo ledger > docs/REVIEWS.md; echo doc > docs/other.md; git add .; git commit -qm start
dev() { git update-ref refs/remotes/origin/dev dev; }
dev; git checkout -qb topic
yes() { python3 "$review" check origin/dev > /dev/null || { echo "FAILED: $1 should count as reviewed"; exit 1; }; }
no() { if python3 "$review" check origin/dev > /dev/null; then echo "FAILED: $1 should not count as reviewed"; exit 1; fi; }
commit() { git add -A; git commit -qm "$1"; }
record() { python3 "$review" record HEAD "nothing" > /dev/null; }
back() { git reset -q --hard "$good"; yes "the change without that"; }
no "nothing at all"
sed -i 's/^20$/twenty/' a; sed -i '3s/no/yes/' same; commit change; no "a change without a review"
record; good=$(git rev-parse HEAD); yes "the reviewed change"
echo more >> docs/REVIEWS.md; commit ledger; yes "a line in the ledger"; back
echo more >> docs/other.md; commit docs; no "another file in docs/"; mkdir -p sub; (cd sub && no "another file, seen from a folder"); back
sed -i '3s/yes/no/;7s/no/yes/' same; commit moved; no "the same edit in another place"; back
sed -i 's/^twenty$/  twenty/' a; commit space; no "a change of spaces"; back
sed -i 's/$/\r/' b; commit crlf; no "other line ends"; back
git mv b c; commit renamed; no "a new name"; back
printf '\0\1' > d; commit binary; no "a new binary file"; back
chmod +x b; commit mode; no "another mode of a file"; back
# The author has gone on while the reviewer worked.
given=$(git rev-parse HEAD); echo next >> b; commit "the next piece"; python3 "$review" record "$given" "nothing" > /dev/null; no "what came after the reviewed commit"; back
# Two branches have each written a line in the ledger, and nothing else is in conflict.
echo mine >> docs/REVIEWS.md; commit row; record; git checkout -q dev; echo theirs >> docs/REVIEWS.md; commit row; dev; git checkout -q topic
git merge -q dev -m merge > /dev/null 2>&1 || { printf 'ledger\nmine\ntheirs\n' > docs/REVIEWS.md; commit rows; }; yes "a conflict in the ledger alone"; back
# What comes with dev: near the change, a new name for a changed file, and a conflict.
git checkout -q dev; sed -i 's/^18$/eighteen/' a; echo y > e; git mv same other; commit other; dev
git checkout -q topic; yes "a branch behind dev"; git merge -q dev -m merge > /dev/null; yes "a merge of dev"
echo extra >> e; git commit -qa --amend --no-edit; no "an edit inside of the merge"; git reset -q --hard HEAD~1; git reset -q --hard "$good"
git checkout -q dev; sed -i 's/^20$/20 and more/' a; commit conflict; dev; git checkout -q topic
git merge -q dev -m merge > /dev/null 2>&1 || { git checkout -q --ours a; commit resolved; }; no "a conflict that somebody has resolved"
record; yes "the resolved conflict after another review"
git reset -q --hard "$good"
for name in --all --output=x "a b" nowhere HEAD~1..HEAD; do
	if python3 "$review" check "$name" > /dev/null 2>&1 || python3 "$review" record "$name" "nothing" > /dev/null 2>&1; then echo "FAILED: $name is no commit"; exit 1; fi
done
[[ ! -e x ]]; yes "the change after that"
# A report that holds a record of something nobody has reviewed, and a hook that takes the record away
echo unseen >> b; commit unseen; python3 "$review" record HEAD~1 "$(printf 'a pasted report\n\nAI-review: %s no blocker\n' "$(git rev-parse HEAD)")" > /dev/null; no "a record inside of a message"; git reset -q --hard "$good"
hooks=$(git rev-parse --git-path hooks); mkdir -p "$hooks"; printf '#!/bin/sh\nsed -i /^AI-review/d "$1"\n' > "$hooks/commit-msg"; chmod +x "$hooks/commit-msg"
if python3 "$review" record HEAD "nothing" > /dev/null 2>&1; then echo "FAILED: a record that is not there counts as made"; exit 1; fi
rm "$hooks/commit-msg"; git reset -q --hard "$good"
# What Codex says: says LOGIN TYPE COMMIT STATUS OPEN [TEXT BEFORE IT]
says() {
	printf '[[{"user":{"login":"somebody","type":"User"},"body":null}],[{"user":{"login":"%s","type":"%s"},"body":"%s<!-- codex-pull-request-review-summary -->\\n<!-- codex-review-state:v1 {\\"code_review\\":{\\"commit_sha\\":\\"%s\\",\\"has_unresolved_findings\\":%s,\\"status\\":\\"%s\\"}} -->\\nmore"}]]' "$1" "$2" "${6:-}" "$3" "$5" "$4"
}
codex() { # codex EXPECTED WHAT, with the comments on standard input
	code=0; python3 "$review" codex origin/dev > /dev/null || code=$?
	[[ $code = "$1" ]] || { echo "FAILED: $2 gives $code and not $1"; exit 1; }
}
bot="chatgpt-codex-connector[bot]"; here=$(git rev-parse HEAD)
says "$bot" Bot "$here" completed false | codex 0 "a review of this change"
says "$bot" Bot "$here" completed true | codex 1 "a finding that is open"
says "$bot" Bot "$here" completed null | codex 1 "nothing said about findings"
says "$bot" Bot "$here" running false | codex 3 "a review that is running"
says "$bot" Bot "$(git rev-parse origin/dev)" completed false | codex 3 "a review of something else"
says "$bot" Bot "--all" completed false | codex 3 "a name that is no hash"
says "$bot" User "$here" completed false | codex 3 "a person with that name"
says somebody Bot "$here" completed false | codex 3 "another bot"
says "$bot" Bot "$here" completed false "a quote: " | codex 3 "a state that Codex quotes"
{ says "$bot" Bot "$here" completed false; says "$bot" Bot "$(git rev-parse origin/dev)" completed true; } | jq -s add | codex 1 "an open finding in an earlier version"
echo '[[]]' | codex 3 "no comment"
says "$bot" Bot "$here" completed false | sed 's/code_review/security_review/' | codex 3 "a review of security alone"
echo '{"message":"Server Error"}' | codex 3 "an error of GitHub"
echo | codex 3 "no answer"
echo '[[{"user":null,"body":"x"}]]' | codex 3 "a comment of nobody"
{ says "$bot" Bot "$here" completed false; says "$bot" Bot "$here" completed true; } | jq -s add | codex 1 "two comments, one with a finding"
says "$bot" Bot "$here" completed false | sed 's/"}} -->/"},\\"security_review\\":{\\"commit_sha\\":\\"'"$here"'\\",\\"has_unresolved_findings\\":true,\\"status\\":\\"completed\\"}} -->/' | codex 1 "an open finding of a review of security"
echo later >> b; commit later; says "$bot" Bot "$here" completed false | codex 3 "a change after the review"; git reset -q --hard "$here"
echo dirty >> b
if python3 "$review" record HEAD "nothing" > /dev/null; then echo "FAILED: recorded with changes that are not committed"; exit 1; fi
echo "review.py notices every change after a review."
