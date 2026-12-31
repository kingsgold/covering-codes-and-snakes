#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
./cpu python3 -B audit.py | tee logs/cold.log
