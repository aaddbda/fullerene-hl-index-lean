#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
MODE="${1:---check}"

# Locate Python with mpmath without hardcoding user home paths
if [[ -n "${PYTHON:-}" ]]; then
  PY="$PYTHON"
elif python3 -c "import mpmath" >/dev/null 2>&1; then
  PY="python3"
elif [[ -x "$ROOT/../.venv/bin/python" ]] && "$ROOT/../.venv/bin/python" -c "import mpmath" >/dev/null 2>&1; then
  PY="$ROOT/../.venv/bin/python"
else
  PY="python3"
fi

export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"

echo "=== Track 7 Verification ($MODE) ==="
echo "ROOT: $ROOT"
echo "PYTHON: $PY"

# 1. Path-hygiene audit (no leaked absolute user-home paths)
echo "[1/6] Checking path hygiene..."
HOME_PAT="${HOME%/}"
LEAKS=$(grep -rn "$HOME_PAT" \
  "$ROOT/docs" "$ROOT/src" "$ROOT/lean/Track7HLIndex" "$ROOT/lean/Track7HLIndex.lean" \
  "$ROOT/paper" "$ROOT/logs" "$ROOT/README.md" "$ROOT/CITATION.cff" "$ROOT/verify.sh" \
  --exclude-dir=third_party --exclude="hl_scanner" --exclude="*.pdf" --exclude="*.log" 2>/dev/null || true)
# Also scan text logs specifically
LOG_LEAKS=$(grep -rn "$HOME_PAT" "$ROOT/logs" 2>/dev/null || true)
if [[ -n "$LEAKS" || -n "$LOG_LEAKS" ]]; then
  echo "FAIL: Found hardcoded home path leak:"
  [[ -n "$LEAKS" ]] && echo "$LEAKS"
  [[ -n "$LOG_LEAKS" ]] && echo "$LOG_LEAKS"
  exit 1
fi
echo "  OK: zero hardcoded home-path leaks"

# 2. Forbidden Lean token check
echo "[2/6] Checking Lean source hygiene..."
BAD_LEAN=$(grep -rnE "sorry|admit|native_decide|unsafe|implemented_by|^axiom " \
  "$ROOT/lean/Track7HLIndex" "$ROOT/lean/Track7HLIndex.lean" 2>/dev/null || true)
if [[ -n "$BAD_LEAN" ]]; then
  echo "FAIL: Found forbidden Lean token(s):"
  echo "$BAD_LEAN"
  exit 1
fi
echo "  OK: zero sorry/admit/native_decide/unsafe/implemented_by/axiom"

# 3. High-precision extremal & exact rational LDL^T check
echo "[3/6] Verifying 100-digit mpmath & rational LDL^T extremals..."
"$PY" "$ROOT/src/certify_extremals.py" --check

# 4. Lean 4.36.0 build & axiom audit
echo "[4/6] Building Lean 4 library & auditing axioms..."
if [[ -d "$ROOT/lean/.lake/packages" ]] && command -v lake >/dev/null 2>&1; then
  (
    cd "$ROOT/lean"
    lake build
    AUDIT_OUT="$(lake env lean Track7HLIndex/AxiomAudit.lean 2>&1)"
    echo "$AUDIT_OUT"
    # Verify every theorem depends strictly on [propext, Classical.choice, Quot.sound]
    BAD_AX=$(echo "$AUDIT_OUT" | grep "depends on axioms:" | \
      grep -vE "^'[^']+' depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$" || true)
    if [[ -n "$BAD_AX" ]]; then
      echo "FAIL: Unexpected axioms detected:"
      echo "$BAD_AX"
      exit 1
    fi
    CNT=$(echo "$AUDIT_OUT" | grep -cE "(depends on axioms:|does not depend on any axioms)" || true)
    if [[ "$CNT" -lt 35 ]]; then
      echo "FAIL: Expected >= 35 audited theorems, found $CNT"
      exit 1
    fi
    echo "  OK: $CNT audited declarations strictly within standard Lean axioms"
  )
else
  echo "  SKIP: lake or .lake/packages unavailable (verify logs/lean_axiom_audit.log manually)"
fi

# 5. Manuscript PDF & log check
echo "[5/6] Checking compiled manuscript PDF..."
PDF="$ROOT/paper/track7_fullerene_hl_index.pdf"
if [[ ! -s "$PDF" ]]; then
  echo "FAIL: Missing or empty $PDF"
  exit 1
fi
echo "  OK: $(basename "$PDF") ($(stat -c%s "$PDF") bytes)"

# 6. SHA-256 checksum manifest
echo "[6/6] Verifying SHA256SUMS.txt..."
if [[ -f "$ROOT/SHA256SUMS.txt" ]]; then
  (cd "$ROOT" && sha256sum -c SHA256SUMS.txt)
else
  echo "FAIL: Missing $ROOT/SHA256SUMS.txt"
  exit 1
fi

echo "=== ALL CHECKS PASSED ==="
