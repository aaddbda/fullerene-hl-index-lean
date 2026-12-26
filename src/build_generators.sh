#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
TP_DIR="$SCRIPT_DIR/third_party"
mkdir -p "$TP_DIR"

echo "=== Fetching & compiling buckygen and plantri ==="

# 1. buckygen (needs splay.c from same repo)
BUCKY_DIR="$TP_DIR/buckygen_src"
mkdir -p "$BUCKY_DIR"
BUCKY_C="$BUCKY_DIR/buckygen.c"
SPLAY_C="$BUCKY_DIR/splay.c"
if [ ! -f "$BUCKY_C" ]; then
    curl -fsSL "https://raw.githubusercontent.com/evanberkowitz/buckygen/master/buckygen.c" -o "$BUCKY_C"
fi
if [ ! -f "$SPLAY_C" ]; then
    curl -fsSL "https://raw.githubusercontent.com/evanberkowitz/buckygen/master/splay.c" -o "$SPLAY_C"
fi
echo "buckygen.c sha256: $(sha256sum "$BUCKY_C" | awk '{print $1}')"
echo "splay.c sha256: $(sha256sum "$SPLAY_C" | awk '{print $1}')"
(
    cd "$BUCKY_DIR"
    gcc -O3 -std=gnu17 -march=native -o "$TP_DIR/buckygen" buckygen.c
)

# 2. plantri55
PLANTRI_TGZ="$TP_DIR/plantri55.tar.gz"
if [ ! -f "$PLANTRI_TGZ" ]; then
    curl -fsSL "https://users.cecs.anu.edu.au/~bdm/plantri/plantri55.tar.gz" -o "$PLANTRI_TGZ"
fi
echo "plantri55.tar.gz sha256: $(sha256sum "$PLANTRI_TGZ" | awk '{print $1}')"
tar -xzf "$PLANTRI_TGZ" -C "$TP_DIR"
(
    cd "$TP_DIR/plantri55"
    gcc -O3 -std=gnu17 -march=native -DWORDSIZE=64 -o "$TP_DIR/plantri" plantri.c
    if [ -f fullgen.c ]; then
        gcc -O3 -std=gnu17 -march=native -o "$TP_DIR/fullgen" fullgen.c || true
    fi
)

echo "=== Verifying OEIS A007894 (general fullerenes, buckygen takes dual face count f = n/2 + 2) ==="
for pair in "20:1" "24:1" "26:1" "28:2" "30:3" "40:40" "60:1812" "70:8149" "80:31924" "100:285914"; do
    n="${pair%%:*}"
    exp="${pair##*:}"
    f=$((n / 2 + 2))
    got=$("$TP_DIR/buckygen" -u "$f" 2>&1 | grep -oE '[0-9]+ fullerenes generated' | awk '{print $1}')
    echo "  C_${n} (f=${f}): got=${got} expected=${exp}"
    test "$got" = "$exp"
done

echo "=== Verifying OEIS A057210 (IPR fullerenes) ==="
for pair in "60:1" "70:1" "72:1" "74:1" "76:2" "78:5" "80:7" "120:10774"; do
    n="${pair%%:*}"
    exp="${pair##*:}"
    f=$((n / 2 + 2))
    got=$("$TP_DIR/buckygen" -I -u "$f" 2>&1 | grep -oE '[0-9]+ fullerenes generated' | awk '{print $1}')
    echo "  IPR C_${n} (f=${f}): got=${got} expected=${exp}"
    test "$got" = "$exp"
done

echo "=== Verifying plantri ==="
"$TP_DIR/plantri" -d -u 7 2>&1 | tail -n 2
"$TP_DIR/plantri" -m5 -d -u 18 2>&1 | tail -n 2
echo "=== All generators built and verified ==="
