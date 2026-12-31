#!/bin/bash
set -euo pipefail
python3 -B merge.py
python3 -B audit.py
