#!/bin/bash
set -euo pipefail
python3 -B construct.py logs/patch.log records/free
g++ -O3 -std=c++20 -march=native plane_patch.cpp -o scratch/plane_patch
scratch/plane_patch | tee logs/plane_patch.log
