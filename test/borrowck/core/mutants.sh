#!/bin/bash
# T12: runs mutants.jl to its end, one process at a time.
#
#     test/borrowck/core/mutants.sh JULIA OUT FILES "TESTS IN ONE PROCESS" "TESTS IN A PROCESS OF THEIR OWN" [FIRST] [LAST]
#
# for example `mutants.sh usr/bin/julia /tmp/gate gate kernel.jl types.jl,records.jl`.
# What is in MUTANTS_ARGS is added to the options of the first tests, such as `--quick` for account.jl, or `--mutants=3000` for verify.jl.
# OUT/hot.log is what the first tests say about each change, and OUT/fresh.log what the others say about those that survived. A process that needs too much
# time for a change (180 s) or too much memory (5 GB) is stopped, and the change counts as noticed.
set -u
julia=$1 out=$2 files=$3 hot=$4 fresh=$5 first=${6:-1} last=${7:-999999}
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$out/dump"
"$julia" --startup-file=no "$here/mutants.jl" --files="$files" --dump="$out/dump" >/dev/null || exit 1
n=$(wc -l < "$out/dump/list.txt"); [ "$last" -lt "$n" ] && n=$last

watch() { # stops the process $1 if it is too large
    while kill -0 "$1" 2>/dev/null; do
        kb=$(awk '/VmRSS/ {print $2}' "/proc/$1/status" 2>/dev/null)
        [ "${kb:-0}" -gt 5000000 ] && kill -KILL "$1"
        sleep 1
    done
}
i=$first
while [ "$i" -le "$n" ]; do
    # a new process now and then, as the tests become slower with each change
    to=$((i + 39)); [ "$to" -gt "$n" ] && to=$n
    "$julia" --startup-file=no "$here/mutants.jl" --files="$files" --tests="$hot" --from="$i" --to="$to" --limit=180 ${MUTANTS_ARGS:-} >> "$out/hot.log" 2>> "$out/hot.err" &
    p=$!; watch $p & w=$!
    wait $p; r=$?; wait $w
    at=$(grep '^# [0-9]' "$out/hot.log" | tail -1 | cut -c3-)
    [ $r = 0 ] && { i=$((to + 1)); continue; }
    # did it stop in the middle of a change, or before the first one?
    if tail -1 "$out/hot.log" | grep -q "^# $at\$" && [ "$at" -ge "$i" ]; then
        echo "killed   $(sed -n "${at}s/^[0-9]* //p" "$out/dump/list.txt")  the process ended with $r" >> "$out/hot.log"
        i=$((at + 1))
    elif [ "$at" -ge "$i" ]; then i=$((at + 1))
    else echo "the tests do not pass without a change, see $out/hot.err" >&2; exit 1; fi
done
[ -z "$fresh" ] && exit 0
awk '/^# [0-9]/ {i=$2} /^SURVIVES/ {print i}' "$out/hot.log" | while read -r i; do
    line=$(sed -n "${i}s/^[0-9]* //p" "$out/dump/list.txt")
    said=SURVIVES
    for t in ${fresh//,/ }; do
        BORROWCK_CORE_WITH="${line%%:*}=$out/dump/$i.jl" JULIA_TEST_FAILFAST=1 timeout 600 "$julia" --startup-file=no "$here/$t" --mutant > "$out/fresh.out" 2>&1 < /dev/null ||
            { said="killed  "; line="$line  $t: $(grep -m1 -A3 'Test Failed\|Got exception\|ERROR' "$out/fresh.out" | tr -s ' \n' ' ' | cut -c1-150)"; break; }
    done
    echo "# $i"; echo "$said $line"
done >> "$out/fresh.log"
