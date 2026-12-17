#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
TOOLCHAIN_BIN="${LEAN4_BIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin}"
if [[ -d "$TOOLCHAIN_BIN" ]]; then
  export PATH="$TOOLCHAIN_BIN:$PATH"
fi

mkdir -p "$SCRIPT_DIR/build"
cd "$SCRIPT_DIR"
export LEAN_PATH="$SCRIPT_DIR/build"

echo "=== Forbidden-token scan (excluding comments) ==="
python3 - <<'PY' "$SCRIPT_DIR/QuaternaryCoveringEvenOneV2.lean"
import re, sys
from pathlib import Path

text = Path(sys.argv[1]).read_text()
text = re.sub(r"/-.*?-/", " ", text, flags=re.S)
text = re.sub(r"--.*", " ", text)
hits = re.findall(r"\b(?:sorry|admit|native_decide|unsafe|implemented_by|extern|axiom)\b", text)
if hits:
    print(f"FORBIDDEN_TOKEN_FOUND: {hits}")
    sys.exit(1)
print("OK clean (code): QuaternaryCoveringEvenOneV2.lean")
PY

echo "=== Compile & leanchecker -v ==="
lean -o "build/QuaternaryCoveringEvenOneV2.olean" "QuaternaryCoveringEvenOneV2.lean"
leanchecker -v QuaternaryCoveringEvenOneV2

echo "=== Axiom check ==="
cat > "$SCRIPT_DIR/build/CheckAxioms.lean" <<'EOF'
import QuaternaryCoveringEvenOneV2

#check @QuaternaryCoveringEvenOneV2.k4_even_one_bound_45
#print axioms QuaternaryCoveringEvenOneV2.k4_even_one_bound_45
#check @QuaternaryCoveringEvenOneV2.k4_8_1_lower
#print axioms QuaternaryCoveringEvenOneV2.k4_8_1_lower
#check @QuaternaryCoveringEvenOneV2.k4_10_1_lower
#print axioms QuaternaryCoveringEvenOneV2.k4_10_1_lower
#check @QuaternaryCoveringEvenOneV2.k4_12_1_lower
#print axioms QuaternaryCoveringEvenOneV2.k4_12_1_lower
EOF
lean "$SCRIPT_DIR/build/CheckAxioms.lean"
echo "LEAN_ALL_PASS modules=1"
