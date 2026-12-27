#!/bin/bash
# bg.sh NAME COMMAND...  start a job and return at once. It fails if the job dies right away.
# bg.sh status           every job, without waiting
# bg.sh log NAME         the end of what a job printed
# bg.sh wait NAME        wait until a job ends, once there is nothing else to do
#
# One job at a time, since two cores are not enough for more. `ALONGSIDE=1` is for one that only waits for something
# else, such as `gh run watch`.
. "$(dirname "$0")/common.sh"
{ # Read as a whole, since the file can be edited while it runs.

# After a restart of the machine, another process can have the number of a job that was running then.
is_running() {
	local age
	[[ ! -e "$1/exit" ]] && [[ -e "$1/pid" ]] || return 1
	age=$(ps -o etimes= -p "$(cat "$1/pid")" 2> /dev/null) || return 1
	[[ $(($(date +%s) - age)) -le $(($(cat "$1/start") + 5)) ]]
}

# describe JOB: one line about it
describe() {
	local start end state
	start=$(cat "$1/start")
	if [[ -e "$1/exit" ]]; then
		end=$(cat "$1/end")
		state="exit $(cat "$1/exit")"
	elif is_running "$1"; then
		end=$(date +%s)
		state="running"
	else
		end=$(date +%s)
		state="KILLED"
	fi
	printf '%-10s %-24s %s  %4d s  %s\n' "$state" "$(basename "$1")" "$(date -d "@$start" +%H:%M:%S)" $((end - start)) \
		"$(cut -c1-90 "$1/command" | head -1)"
}

case $1 in
'' | -h | --help) sed -n '2,8p' "$0"; exit 2 ;;
status)
	for job in $(ls -t "$JOBS"); do describe "$JOBS/$job"; done
	exit 0 ;;
log) tail -n "${3:-30}" "$JOBS/$2/log"; exit ;;
wait)
	job=$JOBS/$2
	[[ -d "$job" ]] || { echo "There is no job '$2'."; exit 2; }
	start=$(date +%s)
	if is_running "$job"; then tail --pid="$(cat "$job/pid")" -f /dev/null; fi
	log_time blocking "wait for $2" "$start" "$(date +%s)" "$(cat "$job/exit" 2> /dev/null || echo killed)"
	describe "$job"
	tail -n 15 "$job/log"
	exit "$(cat "$job/exit" 2> /dev/null || echo 1)" ;;
esac

name=$1; shift
[[ $# -ge 1 ]] || { echo "What should '$name' run?"; exit 2; }
for other in "$JOBS"/*; do
	if is_running "$other"; then
		if [[ "$(basename "$other")" = "$name" ]]; then echo "'$name' is still running."; exit 1; fi
		if [[ -z "$ALONGSIDE" ]] && [[ ! -e "$other/alongside" ]]; then
			echo "'$(basename "$other")' is still running. One heavy job at a time."
			exit 1
		fi
	fi
done
job=$JOBS/$name
rm -rf "$job"; mkdir -p "$job"
echo "$PWD\$ $*" > "$job/command"
[[ -z "$ALONGSIDE" ]] || touch "$job/alongside"
date +%s > "$job/start"
(
	"$@" > "$job/log" 2>&1 < /dev/null
	code=$?
	date +%s > "$job/end"
	log_time background "$name" "$(cat "$job/start")" "$(cat "$job/end")" "$code"
	echo "$code" > "$job/exit"
) > /dev/null 2>&1 < /dev/null &
echo $! > "$job/pid"
disown
# A wrong command ends at once, and nobody would notice before looking for its result.
for _ in 1 2 3 4 5 6; do
	sleep 0.2
	[[ -e "$job/exit" ]] && break
done
if [[ -e "$job/exit" ]] && [[ "$(cat "$job/exit")" != 0 ]]; then
	echo "'$name' FAILED at once (exit $(cat "$job/exit")):"
	tail -n 20 "$job/log"
	exit 1
fi
describe "$job"
exit
}
