#!/bin/bash
set -euo pipefail
unset LEAN_NUM_THREADS
"$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean" -j1 FixedPrefix.lean
