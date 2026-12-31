#!/bin/bash
set -euo pipefail
g++ -O3 -std=c++17 -march=native repair.cpp -o scratch/repair
for i in 0 3 4 5 1 2; do
    scratch/repair $i 8000000 7 < scratch/s$i > logs/repair$i.log
    tail -1 logs/repair$i.log
    if grep -q FOUND logs/repair$i.log; then break; fi
done
