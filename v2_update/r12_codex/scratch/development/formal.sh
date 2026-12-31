#!/bin/bash
set -euo pipefail
export LEAN_PATH="$PWD"
lean --version
lean -j1 -o Line.olean Line.lean
leanchecker -v Line
