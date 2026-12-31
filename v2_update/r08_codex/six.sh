#!/bin/bash
set -euo pipefail
g++ -O3 -std=c++17 -march=native repair.cpp -o scratch/repair
for i in 0 3 4 5 1 2; do
    scratch/repair $i 30000000 6 < scratch/s$i > logs/six$i.log
    tail -1 logs/six$i.log
    if grep -q FOUND logs/six$i.log; then break; fi
done
