#!/bin/bash
set -euo pipefail
grep -qi 'pass' logs/baseline.log
python3 -B structure.py > logs/structure.log
g++ -std=c++20 -O3 -march=native scan.cpp -o scratch/scan
scratch/scan 1350 140 1201 0 1 2 3 > logs/scan.log
grep "^dir " logs/scan.log | sort -k10,10n | sed -n "1,12p"
