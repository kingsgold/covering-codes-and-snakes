#!/bin/bash
set -euo pipefail
./cpu g++ -O3 -std=c++17 -march=native frontier/partial2/r07_pi/partial.cpp -o frontier/partial2/r07_pi/partial
for slack in 1 2 3; do
  for i in {0..5}; do
    log=logs/p$slack-$i.log
    ./cpu python3 -B front.py "$slack" "$i" > "$log"
    grep -E 'DIRECTION|LINE_CAP|DONE' "$log"
    if grep -q 'WITNESS' "$log"; then exit 0; fi
  done
done
