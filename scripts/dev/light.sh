#!/bin/bash
# light.sh [SUITE...]: what a change waits for. Builds Distill and runs the suites that find most mistakes, and the
# ones that are named, such as `light.sh StepSize`. CI runs everything.
. "$(dirname "$0")/common.sh"
{ # Read as a whole, since the file can be edited while it runs.
if [[ -z "$IN_RUN" ]]; then IN_RUN=1 exec "$(dirname "$0")/run.sh" light "$0" "$@"; fi
suites=(Counterexamples Mutations Pictures SameTheorem SameMeaning AuthorsMeaning Accounting Definitions LeanDetails "$@")
(fetch_target) || true # Offline, or in a fork without dev, the tests of the app just run.
if ! git -C "$ROOT" diff --quiet "origin/$TARGET" -- src; then
	# Some of these look at the source of the app, such as the one that keeps the parsing of Lean in one place.
	(cd "$ROOT" && node --test $(find src/lib tests/lib -name '*.test.ts' ! -path 'src/lib/server/*') > "$DEV/light-app.log" 2>&1) ||
		{ grep -A12 '^✖\|^not ok' "$DEV/light-app.log" | head -60; exit 1; }
fi
# These take a second, and CI is the wrong place to find out.
python3 "$ROOT/scripts/make-reference.py" --check || exit 1
python3 "$ROOT/scripts/dev/imports.py" --check || exit 1
cd "$ROOT/lean" || exit 1
log=$DEV/light-$(basename "$ROOT").log
export LEAN_ABORT_ON_PANIC=1
lake build Distill "${suites[@]/#/Tests.}" > "$log" 2>&1
code=$?
if [[ $code != 0 ]]; then
	grep -A12 '^error' "$log" | cut -c1-900 | head -120
elif grep -q PANIC "$log"; then
	grep -m5 PANIC "$log"
	code=1
else
	echo "All light suites pass."
	touch .lake/works
fi
echo "Everything that was printed: $log"
exit $code
exit
}
