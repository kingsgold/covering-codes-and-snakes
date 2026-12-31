#!/bin/bash
set -euo pipefail
grep -q SELF_TEST_PASS logs/baseline.log
grep -q '"size":155,"holes":\[\]' logs/baseline.log
g++ -std=c++20 -O3 -march=native five.cpp -o bin/five
bin/five 2500 4500 71 26 6 11 1
bash four.sh
