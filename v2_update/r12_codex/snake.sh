#!/bin/bash
set -euo pipefail
grep -q 'SELF_TEST_PASS' logs/baseline.log
g++ -std=c++20 -O3 -march=native bridge.cpp -o scratch/bridge
scratch/bridge 1205 14 220000 ../r07_pi/gains/q5a/records/snake-in-the-box-14-lower-5870.txt | tee logs/bridge.log
