#!/bin/bash
set -euo pipefail
g++ -std=c++20 -O3 -march=native symmetry.cpp -o bin/symmetry
bin/symmetry 460 11400
bash vacant.sh > logs/vacant.log 2>&1
