#!/bin/bash
set -euo pipefail
grep -q SELF_TEST_PASS logs/baseline.log
rc=0
for name in Slice Trade; do
    if lean -j1 "$name.lean"; then echo "passed $name"; else rc=1; fi
done
bash pack.sh > logs/pack.log 2>&1
exit "$rc"
