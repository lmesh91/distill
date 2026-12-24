#!/bin/bash
# light.sh [SUITE...]: what a change waits for. Builds Distill and runs the suites that find most mistakes, and the
# ones that are named, such as `light.sh StepSize`. CI runs everything.
. "$(dirname "$0")/common.sh"
if [ -z "$IN_RUN" ]; then IN_RUN=1 exec "$(dirname "$0")/run.sh" light "$0" "$@"; fi
suites=(Counterexamples Mutations Pictures SameTheorem SameMeaning AuthorsMeaning Accounting Definitions LeanDetails "$@")
cd "$ROOT/lean" || exit 1
log=$DEV/light-$(basename "$ROOT").log
export LEAN_ABORT_ON_PANIC=1
lake build Distill "${suites[@]/#/Tests.}" > "$log" 2>&1
code=$?
if [ $code != 0 ]; then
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
