#!/bin/bash
set -euo pipefail
g++ -O3 -std=c++20 verify_full.cpp -o scratch/verify_full
python3 -B construct.py "$1"
python3 -B make_proof.py
export LEAN_PATH="$PWD"
lean -j1 -o Cover.olean Cover.lean >logs/compile.log
leanchecker -v Cover >logs/replay.log
