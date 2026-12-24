#!/bin/bash
# timing.sh [COMMITS]: how long work in this worktree waited before each of the last commits on this branch (3 if
# nothing is given). Time in which several commands ran is counted once, and only the part of a command that lies
# between two commits belongs to the later one. Work in the background and failures are shown on their own.
. "$(dirname "$0")/common.sh"
printf 'blocked\tof that failed\tbackground\tcommit\n'
report() { # FROM TO LABEL
	sort -n "$DEV/timing.tsv" 2> /dev/null | awk -F'\t' -v from="$1" -v to="$2" -v label="$3" -v tree="$ROOT" '
		# Lines from before the worktree was written down have no eighth field.
		NF >= 8 && $8 != tree { next }
		{ start = $1 > from ? $1 : from; end = $2 < to ? $2 : to }
		start >= end { next }
		{ add($3, start, end); if ($3 == "blocking" && $4 != 0) add("failed", start, end) }
		# The intervals come in the order in which they start.
		function add(kind, start, end) {
			if (start < last[kind]) start = last[kind]
			if (end > start) { total[kind] += end - start; last[kind] = end }
		}
		END { printf "%.1f min\t%.1f min\t%.1f min\t%s\n", total["blocking"] / 60, total["failed"] / 60, total["background"] / 60, label }'
}
to=$(date +%s); label="(not committed)"
while read -r time commit title; do
	report "$time" "$to" "$label"
	to=$time; label="$commit $title"
done < <(git log -"$((${1:-3} + 1))" --format='%ct %h %s')
