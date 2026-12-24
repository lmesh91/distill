#!/bin/bash
# timing.sh [COMMITS]: how long work waited before each of the last commits on this branch (3 if nothing is given).
. "$(dirname "$0")/common.sh"
until=$(date +%s)
printf 'blocked\tbackground\tcommit\n'
report() { # FROM TO LABEL
	awk -F'\t' -v from="$1" -v to="$2" -v label="$3" '
		$2 > from && $2 <= to { t[$3] += $2 - $1 }
		END { printf "%.1f min\t%.1f min\t%s\n", t["blocking"] / 60, t["background"] / 60, label }' "$DEV/timing.tsv"
}
to=$until; label="(not committed)"
while read -r time commit title; do
	report "$time" "$to" "$label"
	to=$time; label="$commit $title"
done < <(git log -"$((${1:-3} + 1))" --format='%ct %h %s')
