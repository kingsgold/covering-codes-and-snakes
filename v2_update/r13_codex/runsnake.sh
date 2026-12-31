#!/bin/bash
set -euo pipefail
grep -q SELF_TEST_PASS logs/baseline.log
g++ -O3 -march=native -std=c++20 lift.cpp -o bin/lift
g++ -O3 -march=native -std=c++20 ends.cpp -o bin/ends
dir=../r07_pi/gains/q5a/records
bin/lift 202613 1800 "$dir"/snake-in-the-box-13-lower-2952.txt ../r01/baselines/certs/snake-in-the-box-13-lower-2950.txt
bin/ends 336 38000 14 "$dir"/snake-in-the-box-14-lower-5870.txt
