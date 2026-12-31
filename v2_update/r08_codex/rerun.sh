#!/bin/bash
set -euo pipefail
for job in partial2 quaternary1; do
  ./cpu bash -c 'cd "frontier/$1"; python3 -B entry.py' -- "$job" >"logs/$job.raw"
  grep -E 'DONE|DIRECTION|CAP4|COMPLETE' "logs/$job.raw"
done
cmp <(grep WITNESS logs/p1-0.log) <(grep WITNESS logs/partial2.raw)
