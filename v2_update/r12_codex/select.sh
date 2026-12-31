#!/bin/bash
set -euo pipefail
g++ -std=c++20 -march=native -O3 planes.cpp -o scratch/planes
scratch/planes >logs/planes.log
for f in logs/planes.log logs/exchange.log logs/follow.log logs/patch.log; do
    if [[ -s $f ]] && grep -q "^SOLVED" "$f"; then
        bash rebuild.sh "$f"
        exit 0
    fi
done
echo "No short construction available yet" >&2
exit 1
