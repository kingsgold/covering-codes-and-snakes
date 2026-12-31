#!/bin/bash
set -euo pipefail
python3 -B ../verify.py --self-test
g++ -std=c++20 -O3 -march=native ../r12_codex/verify_full.cpp -o bin/baseline
python3 -B -c 'import sys,json; print(*json.load(sys.stdin)["seeds"],sep="\n")' < ../r12_codex/records/covering-code-5-10-5-upper-155.json | bin/baseline
lean --version
