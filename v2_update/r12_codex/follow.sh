#!/bin/bash
set -euo pipefail
grep -q 'SELF_TEST_PASS' logs/baseline.log
g++ -std=c++20 -O3 -march=native pair.cpp -o scratch/pair
for h in 71 26 46 6; do
  echo "core 1 h $h"
  scratch/pair 1 "$h" 78124 40 >"logs/check$h.log"
  tail -3 "logs/check$h.log"
  if grep -q '^SOLVED' "logs/check$h.log"; then exit 0; fi
done
bash snake.sh
