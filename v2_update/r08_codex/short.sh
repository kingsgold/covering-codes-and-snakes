#!/bin/bash
set -euo pipefail
python3 -B tables.py
g++ -O3 -march=native -std=c++17 shortlist.cpp -o scratch/shortlist
for i in {0..5}; do
  scratch/shortlist 32 < scratch/inc$i | sort -n > scratch/s$i
  cut -d' ' -f1 scratch/s$i | uniq -c
done
