#!/bin/sh
# Run borrowck-verify on every example here: accept_* must be accepted, reject_* must not.
cd "$(dirname "$0")" || exit 2
bad=0
for f in accept_*.bck reject_*.bck; do
  out=$(../.lake/build/bin/borrowck-verify -v "$f"); rc=$?
  case $f in accept_*) want=0 ;; *) want=1 ;; esac
  if [ $rc -eq $want ]; then echo "PASS $f"; else echo "FAIL $f (exit code $rc)"; bad=1; fi
  echo "$out" | sed 's/^/     /'
done
exit $bad
