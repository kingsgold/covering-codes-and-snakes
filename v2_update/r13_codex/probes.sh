#!/bin/bash
set -euo pipefail
grep -q SELF_TEST_PASS logs/baseline.log
lean -j1 Trade.lean
