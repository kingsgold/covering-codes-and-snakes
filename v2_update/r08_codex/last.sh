#!/bin/bash
set -euo pipefail
g++ -O3 -std=c++17 -march=native repair.cpp -o scratch/final_six
grep ' 78125727808 ' scratch/s5 | scratch/final_six 5 1500000000 6 | tee logs/final_six.log
