#!/usr/bin/env bash
set -euo pipefail

PYTHON="${PYTHON:-python3}"

echo "=== [Layer 1] Zero-float AST + FLINT-Arb certification ==="
"$PYTHON" -u verify/verify_zero_float.py

echo "=== [Layer 2] 50-digit mpmath independent verification ==="
"$PYTHON" -u verify/hp_check.py

echo "=== [Layer 3] pytest -W error (with adversarial negative controls) ==="
"$PYTHON" -m pytest -W error -v

echo "=== [Layer 4] Lean 4.36.0 Init-only build & axiom audit ==="
(
  cd lean
  lake build
  AXIOMS_OUT="$(lake env lean AuditAxioms.lean 2>&1)"
  echo "$AXIOMS_OUT"
  if echo "$AXIOMS_OUT" | grep -qE "Classical\.choice|sorryAx|native_decide|ofReduceBool|trustCompiler"; then
    echo "ERROR: Forbidden Lean axiom detected!"
    exit 1
  fi
)

echo "=== [Layer 5] LaTeX build & 0-warning audit ==="
(
  cd paper
  pdflatex -interaction=nonstopmode -halt-on-error main.tex >/dev/null
  pdflatex -interaction=nonstopmode -halt-on-error main.tex >/dev/null
  pdflatex -interaction=nonstopmode -halt-on-error main.tex >/dev/null
  if grep -qE "Warning:|Overfull \\\\hbox|Underfull \\\\hbox|Overfull \\\\vbox|Underfull \\\\vbox" main.log; then
    echo "ERROR: LaTeX warnings or box overflows detected!"
    grep -E "Warning:|Overfull \\\\hbox|Underfull \\\\hbox|Overfull \\\\vbox|Underfull \\\\vbox" main.log
    exit 1
  fi
)

echo "ALL_FIVE_LAYERS_PASS"
