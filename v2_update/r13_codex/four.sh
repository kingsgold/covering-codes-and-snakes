#!/bin/bash
set -euo pipefail
grep -q SELF_TEST_PASS logs/baseline.log
g++ -O3 -std=c++20 -march=native four.cpp -o bin/four
bin/four 71 26 6 11 1
