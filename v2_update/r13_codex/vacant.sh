#!/bin/bash
set -euo pipefail
g++ -O3 -std=c++20 -march=native vacant.cpp -o bin/vacant
dir=../r07_pi/gains/q5a/records
bin/vacant 413 14 130000 "$dir"/snake-in-the-box-14-lower-5870.txt
bin/vacant 515 13 46000 "$dir"/snake-in-the-box-13-lower-2952.txt
