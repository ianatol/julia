#!/bin/sh
# Run borrowck-verify on the examples here and in test/borrowck/certificates, and compare with the verdict in their first line.
# Usage: run.sh [FILE...]
here=$(cd "$(dirname "$0")" && pwd) || exit 2
bin=$here/../.lake/build/bin/borrowck-verify
[ -x "$bin" ] || { echo "$bin is missing, run 'lake build'"; exit 2; }
[ $# -gt 0 ] || set -- "$here"/*.bck "$here"/../../../test/borrowck/certificates/*.bck
bad=0 n=0
for f in "$@"; do
  case $(head -n 1 "$f") in
    "# verdict: accept") want=0 ;;
    "# verdict: reject") want=1 ;;
    "# verdict: malformed") want=2 ;;
    *) echo "FAIL $f: no verdict in the first line"; bad=1; continue ;;
  esac
  out=$("$bin" "$f"); rc=$?
  n=$((n + 1))
  if [ $rc -eq $want ]; then echo "PASS $(basename "$f")"; else echo "FAIL $f (exit code $rc, expected $want)"; bad=1; fi
  echo "$out" | sed 's/^/     /'
done
echo "$n files"
exit $bad
