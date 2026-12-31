#!/bin/bash
set -euo pipefail
grep -q SELF_TEST_PASS logs/baseline.log
g++ -O3 -march=native -std=c++20 packing.cpp -o bin/packing
bin/packing 155 3800 11 9 13
