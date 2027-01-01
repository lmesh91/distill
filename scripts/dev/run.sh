#!/bin/bash
# run.sh NAME COMMAND...: run something in the foreground, and write down how long it blocked.
. "$(dirname "$0")/common.sh"
[[ $# -ge 2 ]] || { sed -n 2p "$0"; exit 2; }
name=$1; shift
start=$(date +%s)
"$@"
code=$?
end=$(date +%s)
log_time blocking "$name" "$start" "$end" "$code"
echo "[$name: exit $code after $((end - start)) s]"
exit $code
