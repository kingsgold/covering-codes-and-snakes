#!/bin/bash
# Launch with ./cpu bash reproduce.sh from the sprint folder.
# Redo the beam and the four-orbit exchange in a clean subdirectory.
set -euo pipefail
base=$PWD
out=$(mktemp -d "$TMPDIR/repro.XXXXXXXX")
cd "$out"
mkdir scratch
g++ -std=c++20 -O3 -march=native "$base/scan.cpp" -o scan
g++ -std=c++20 -O3 -march=native "$base/exchange.cpp" -o exchange
g++ -std=c++20 -O3 -march=native "$base/patch.cpp" -o patch
./scan 1350 140 1201 1 >scan.log
./exchange 420 26 >exchange.log
./patch 18 7 71 >patch.log
python3 -B "$base/construct.py" exchange.log
python3 -B "$base/construct.py" patch.log records/free
for f in records/*.json records/*.yml records/*.txt records/free/*; do cmp "$f" "$base/$f"; done
echo 'Search replay matched both witnesses byte for byte'
