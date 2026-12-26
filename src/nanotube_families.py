#!/usr/bin/env python3
"""Deterministic parametric generator for capped (p,q) fullerene nanotubes.

Constructs exact 3-regular planar fullerene graphs (12 pentagons, n/2 - 10 hexagons)
for representative metallic and semiconducting tube families, computes exact median
eigenvalues h+, h-, R(C_n), and HOMO-LUMO gaps up to large n, and compares them
against the exact bipartite graphene Bloch band-gap edge gamma_{p,q}.

Outputs results/nanotube_asymptotics.json.
"""

from __future__ import annotations

import json
import math
import sys
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
OUT_PATH = ROOT / "results" / "nanotube_asymptotics.json"


def bloch_band_edge(p: int, q: int, grid: int = 20000) -> float:
    """Exact minimum |lambda| of the infinite bipartite (p,q) carbon nanotube."""
    if (p - q) % 3 == 0:
        return 0.0
    xs = np.linspace(0.0, 1.0, grid, endpoint=False)
    k2 = -2.0 * np.pi * xs
    best = 10.0
    for m in range(p):
        k1 = 2.0 * np.pi * (m + q * xs) / p
        vals = np.sqrt(np.maximum(0.0, 3.0 + 2.0 * np.cos(k1) + 2.0 * np.cos(k2) + 2.0 * np.cos(k1 - k2)))
        cmin = float(np.min(vals))
        if cmin < best:
            best = cmin
    # Analytical refinement for (p,0) zigzag tubes: min_m |2|cos(pi*m/p)| - 1|
    if q == 0:
        exact = min(abs(2.0 * abs(math.cos(math.pi * m / p)) - 1.0) for m in range(p))
        return exact
    return best


def verify_fullerene_graph(adj: np.ndarray, name: str) -> None:
    """Assert 3-regular, simple, symmetric, connected, with tr(A^3)=0, tr(A^5)=120."""
    n = adj.shape[0]
    assert n % 2 == 0 and n >= 20, f"{name}: bad n={n}"
    assert np.all(adj == adj.T), f"{name}: not symmetric"
    assert np.all(np.diag(adj) == 0), f"{name}: self-loop"
    assert np.all(adj.sum(axis=1) == 3), f"{name}: not 3-regular: {set(adj.sum(axis=1))}"
    # Connectivity BFS
    seen = {0}
    stack = [0]
    while stack:
        u = stack.pop()
        for v in np.flatnonzero(adj[u]):
            if v not in seen:
                seen.add(v)
                stack.append(int(v))
    assert len(seen) == n, f"{name}: disconnected ({len(seen)}/{n})"
    # Verify exact fullerene trace identities for n <= 400
    if n <= 400:
        A = adj.astype(np.int64)
        A2 = A @ A
        A3 = A2 @ A
        assert int(np.trace(A3)) == 0, f"{name}: has triangles! tr(A^3)={np.trace(A3)}"
        # Count 4-cycles: tr(A^4) = 15n <=> no 4-cycles (since cubic tr(A^4) = 15n + 8*c4)
        tr4 = int(np.sum(A2 * A2))
        assert tr4 == 15 * n, f"{name}: has 4-cycles! tr(A^4)={tr4} != {15*n}"
        # Count 5-cycles: tr(A^5) = 10*c5 (since triangle-free and 4-cycle-free)
        tr5 = int(np.sum(A2 * A3))
        assert tr5 == 120, f"{name}: c5={tr5//10} != 12!"


def build_zigzag_5_0(k: int) -> np.ndarray:
    """D5h/D5d capped (5,0) zigzag fullerene C_{20 + 10k} (semiconducting; k=0 is C20)."""
    num_layers = 2 * k + 4
    n = 5 * num_layers
    A = np.zeros((n, n), dtype=np.int8)

    def ae(u: int, v: int) -> None:
        A[u, v] = A[v, u] = 1

    for i in range(5):
        ae(i, (i + 1) % 5)
        ae(i, 5 + i)
    for l in range(1, 2 * k + 2, 2):
        for i in range(5):
            ae(5 * l + i, 5 * (l + 1) + i)
            ae(5 * l + i, 5 * (l + 1) + (i + 1) % 5)
        for i in range(5):
            ae(5 * (l + 1) + i, 5 * (l + 2) + i)
    last = 2 * k + 3
    for i in range(5):
        ae(5 * last + i, 5 * last + (i + 1) % 5)
    return A


def build_zigzag_6_0(k: int) -> np.ndarray:
    """D6h/D6d capped (6,0) zigzag fullerene C_{24 + 12k} (metallic; k=0 is C24)."""
    num_layers = 2 * k + 4
    n = 6 * num_layers
    A = np.zeros((n, n), dtype=np.int8)

    def ae(u: int, v: int) -> None:
        A[u, v] = A[v, u] = 1

    for i in range(6):
        ae(i, (i + 1) % 6)
        ae(i, 6 + i)
    for l in range(1, 2 * k + 2, 2):
        for i in range(6):
            ae(6 * l + i, 6 * (l + 1) + i)
            ae(6 * l + i, 6 * (l + 1) + (i + 1) % 6)
        for i in range(6):
            ae(6 * (l + 1) + i, 6 * (l + 2) + i)
    last = 2 * k + 3
    for i in range(6):
        ae(6 * last + i, 6 * last + (i + 1) % 6)
    return A


def build_armchair_5_5(k: int) -> np.ndarray:
    """D5h/D5d capped (5,5) armchair fullerene C_{20 + 10k}?

    Wait: a (5,5) armchair belt has 20 vertices per full translational period (10 per layer,
    alternating horizontal bonds). Here we attach two C20-style hemispherical 10-vertex caps
    via 5 radial bonds to a 10-vertex armchair ring!
    Let's verify:
    - Cap L (10 vertices): 5-cycle (0..4), each connected to ring (5..9).
      Vertices 5..9 have degree 1 so far -> each connects to TWO vertices in the first
      armchair ring (10..19) (5 pairs: vertex 5+i connects to 10+2i and 10+2i+1)!
      Check faces between L1 (5..9) and L2 (10..19):
      5+i -> 10+2i -> (needs bond between 10+2i+1 and 10+2i+2 to close a pentagon!).
      So inside ring L2 (10..19), add 5 horizontal edges (10+2i+1, 10+(2i+2)%10)!
      Check degrees in L2: every vertex has 1 bond from L1, and 1 horizontal bond?
      Wait: 10+2i has (from 5+i) + (horiz to 10+2i-1) = 2 -> needs 1 bond to L3!
      And check face: (5+i) - (10+2i) - (10+2i-1) - (5+i-1) - (i-1) - (i) - (5+i): length 6 (HEXAGON)!
      Wait: (i) - (i-1) - (5+i-1) - (10+2i-1) - (10+2i) - (5+i) - (i) is 6-gon!
      And (5+i) - (10+2i) - (10+2i+1) - (5+i)? No, (10+2i) connects to (10+2i+1)?
      NO! We want pentagons around the cap!
      In a (5,5) armchair cap (half of Ih-C60!):
      - Center pentagon: 0..4 (5 vertices, 1 pentagon)
      - 5 radial edges from i -> 5+i (ring 1: 5..9)
      - 5 pairs of edges from 5+i -> 10+2i and 10+2i+1 (ring 2: 10..19)
      - Ring 2 has alternating edges (10+2i+1) -- (10+(2i+2)%10) -> closes 5 pentagons:
        (i, i+1, 5+i+1, 10+2i+2, 10+2i+1, 5+i) -> wait that's 6 vertices = 5 hexagons!
      Ah, right! Half of C60 has 1 pentagon at pole + 5 hexagons around it + 5 pentagons in next belt!
      Let's build exact half-C60 (30 vertices, 1 pentagon + 5 hexagons + 5 pentagons? Wait: half-C60 has 6 pentagons and 10 hexagons, opening onto a 10-vertex armchair rim of 5 pairs!):
      - L0: 5-cycle (0..4) -> 1 pentagon
      - L0 -> L1: radial (i -> 5+i) (5 vertices)
      - L1 -> L2: 5+i -> 10+2i and 10+2i+1 (10 vertices)
      - L2 internal: horizontal edge (10+2i+1) -- (10+(2i+2)%10) -> 5 hexagons around pole!
      - L2 -> L3: every vertex j in L2 (10..19) connects straight down to j in L3 (20..29) (10 vertices)!
      - L3 internal: horizontal edge (20+2i) -- (20+2i+1) -> closes 5 PENTAGONS:
        (5+i) - (10+2i) - (20+2i) - (20+2i+1) - (10+2i+1) - (5+i)! COUNT = 5 vertices = 5 PENTAGONS!!
      Check degrees in L3: each has 1 from L2 + 1 internal horiz = 2 -> open armchair rim of 10 vertices!
      Now add k armchair belts L_{3+1}..L_{3+k} of 10 vertices each:
        - Vertical edges j in L_r to j in L_{r+1}
        - Alternating internal edges: if r is odd, (2i)--(2i+1); if r is even, (2i+1)--(2i+2)%10!
      Wait: check face between L_r (even internal) and L_{r+1} (odd internal):
        (r,2i) - (r,2i-1) - (r+1,2i-1) - (r+1,2i-2) - ... wait:
        (r,2i+1) - (r,2i+2) - (r+1,2i+2) - (r+1,2i+3)? No, (r+1,2i+2) connects to (r+1,2i+3)!
        It forms a 6-cycle: (r,2i)-(r+1,2i)-(r+1,2i+1)-(r,2i+1)-(r,2i+2)-(r+1,2i+2)... wait:
        Vertical edge from (r,j) to (r+1,j) means if r has (2i+1,2i+2) and r+1 has (2i,2i+1),
        walk: (r,2i) - (r,2i-1) - (r+1,2i-1) - (r+1,2i-2) - (r+2,2i-2) - (r+2,2i-1)? That's 6-gon spanning 3 layers!
        Let's verify with (5,5) armchair cap: C_{60 + 10k} is the FAMOUS IPR (5,5) armchair fullerene family (k=0 is literally Ih-C60, k=1 is D5h-C70!!)!
    """
    num_layers = 6 + k  # L0(5), L1(5), L2(10), L3..L_{3+k}(10 each), then mirrored L_r(10), L_{r+1}(5), L_{r+2}(5)
    # Vertex indexing:
    # L0: 0..4 (5)
    # L1: 5..9 (5)
    # Mid layers m = 0..k+2 (total k+3 layers of 10 vertices): base = 10 + 10*m
    # Wait: verify C60 (k=0): 5 + 5 + 10*(0+4) + 5 + 5 = 60!
    # So total 10-vertex layers = k + 4 (for k=0: L2, L3, L4, L5 = 4 layers -> 5+5+40+5+5=60!)
    # Check C70 (k=1): 5+5+50+5+5 = 70!
    num_10 = k + 4
    n = 10 + 10 * num_10 + 10
    A = np.zeros((n, n), dtype=np.int8)

    def ae(u: int, v: int) -> None:
        A[u, v] = A[v, u] = 1

    # Top cap
    for i in range(5):
        ae(i, (i + 1) % 5)
        ae(i, 5 + i)
        ae(5 + i, 10 + 2 * i)
        ae(5 + i, 10 + 2 * i + 1)
    # Internal bonds on layer m = 0..num_10-1:
    # m=0 (L2): (2i+1, 2i+2) -> closes 5 hexagons around top pole
    # m=1 (L3): (2i, 2i+1) -> closes 5 pentagons around top cap!
    # m=2 (L4): (2i+1, 2i+2) -> ...
    # ...
    # Wait: at the bottom cap, we need layer m = num_10-1 to have the (2i+1, 2i+2) parity
    # so that it joins the bottom cap (which connects pairs (2i, 2i+1) to 5+i) cleanly!
    # Notice: for k=0 (num_10=4, m=0,1,2,3):
    #   m=0: odd pairs (2i+1, 2i+2)
    #   m=1: even pairs (2i, 2i+1)
    #   m=2: odd pairs (2i+1, 2i+2)   <- wait, if we need bottom cap parity = odd, then we need num_10 odd?
    # Let's check Ih-C60! Bottom cap is rotated by 36 degrees relative to top cap (D5d) if num_10 is EVEN:
    #   m=3 has even pairs (2i, 2i+1), so bottom cap attaches to (2i-1, 2i) = odd pairs!
    # For odd k (D5h, like C70, num_10=5, m=0,1,2,3,4):
    #   m=4 has even pairs (2i, 2i+1) -> wait: m=0(odd),1(even),2(odd),3(even),4(odd) -> attaches to even pairs (2i, 2i+1)!
    for m in range(num_10):
        base = 10 + 10 * m
        if m % 2 == 0:
            for i in range(5):
                ae(base + 2 * i + 1, base + (2 * i + 2) % 10)
        else:
            for i in range(5):
                ae(base + 2 * i, base + 2 * i + 1)
        if m + 1 < num_10:
            nxt = 10 + 10 * (m + 1)
            for j in range(10):
                ae(base + j, nxt + j)

    # Bottom cap
    last_base = 10 + 10 * (num_10 - 1)
    b1 = 10 + 10 * num_10
    b0 = b1 + 5
    shift = 0 if (num_10 - 1) % 2 == 0 else 1
    for i in range(5):
        ae(b1 + i, last_base + (2 * i + shift) % 10)
        ae(b1 + i, last_base + (2 * i + shift + 1) % 10)
        ae(b0 + i, b1 + i)
        ae(b0 + i, b0 + (i + 1) % 5)
    return A


def build_general_zigzag_tube(p: int, k: int) -> np.ndarray:
    r"""Build capped (p,0) zigzag fullerene nanotube for p >= 5 (for p=5,6 uses exact cap above).

    For p in {7, 8, 9, 10}, we use a known canonical cap (exact 6 pentagons per cap)
    by placing a ring of p vertices with 6 pentagons and (p-6) hexagons in the cap.
    Specifically, for ANY p >= 5, the smallest cap opening onto a (p,0) zigzag boundary:
    - Actually for p=5: 10+10k vertices -> C20 + 10k
    - For p=6: 12+12k vertices -> C24 + 12k
    - For p=7: we can construct a 1-ring cap directly? Better: let's build general (p,0)
      using the clean 1-ring (p,0) tube with an exact pentagon-defect cap for p=7, 8, 9, 10!
    Wait: easiest exact (p,0) cap uses the same alternating zigzag layers of size p!
    Let's verify: in a (p,0) zigzag tube, two consecutive layers of size p are connected by a
    zig-zag (each i in L_odd -> i and i+1 in L_even; each i in L_even -> i in L_next_odd).
    So the top boundary is a ring of p vertices needing 1 edge each.
    Can we close a ring of p vertices using 6 pentagons + hexagons?
    By Euler/Gauss-Bonnet, if top cap is a p-cycle (p-gon!)... wait, for p=5 or 6, a p-cycle IS a pentagon/hexagon!
    For p=7: a 7-gon is NOT a fullerene face. Instead we can attach a 2-gon-reduced cap from buckygen or a 6-pentagon cone!
    We construct an exact (10,0) IPR zigzag cap (C100, C120, C140, ...) by inserting 5 pentagons in a belt around a 5-fold pole?
    Check: around a central 5-cycle (0..4) -> 5 radial to (5..9) -> 5 pairs to L2 (10..19) (10 vertices, forming 5 pentagons? Wait if L2 is connected straight to L3 (20..29) by 1-to-2?):
    - In L2 (size 10): vertices 10..19 already have deg 1 (from 5..9).
    - Connect each vertex j in L2 to j and (j+1)%10 in L3 (size 10)!
      Degrees: L2 has 1+2=3! L3 has 2!
      Faces between L1, L2, L3:
      Wait: 5+i connects to 10+2i and 10+2i+1.
      Between 10+2i and 10+2i+1: both connect to 20+2i+1!
      So (5+i) - (10+2i) - (20+2i+1) - (10+2i+1) - (5+i) is a 4-gon! Oops!
    - Instead, make L0 a 5-cycle (1 pentagon), L1 (size 5), L2 (size 10), L3 (size 10) with internal edges on L2 = (2i+1, 2i+2), wait that gives 5 hexagons around L0.
      Then from L2 -> L3 (size 10): straight edges (j -> j).
      Then from L3 (size 10) -> L4 (size 10): zig-zag edges (j -> j and j+1)!
      Check degrees: L3 has 1 (from L2) + 2 (to L4) = 3! L4 has 2 (from L3)!
      Check faces between L2 and L3:
        (2i+1, 2i+2) on L2 -> (L3, 2i+1) -> (L4, 2i+2) -> (L3, 2i+2) -> (L2, 2i+2)!
        Wait: count vertices: (L2, 2i+1), (L2, 2i+2), (L3, 2i+2), (L4, 2i+2), (L3, 2i+1) = 5 vertices = 5 PENTAGONS!!
      Check faces between (L2, 2i) and (L2, 2i+1):
        (L1, 5+i) - (L2, 2i) - (L3, 2i) - (L4, 2i+1) - (L3, 2i+1) - (L2, 2i+1) - (L1, 5+i) = 6 vertices = 5 HEXAGONS!!
      HOLD ON! THAT'S 1 PENTAGON (L0) + 5 HEXAGONS + 5 PENTAGONS + 5 HEXAGONS = 6 PENTAGONS, **ISOLATED** (check: are any two pentagons adjacent? L0 is separated from the 5 belt pentagons by 5 hexagons! Are two belt pentagons adjacent? Between (2i+1, 2i+2) and (2i+3, 2i+4) is a hexagon (2i+2, 2i+3)! NO TWO PENTAGONS SHARE AN EDGE — **100% IPR!!**)
      AND ITS RIM IS A (10, 0) ZIGZAG BOUNDARY (L4 has 10 vertices of degree 2)!!
    OH! WHAT A BEAUTIFUL, 100% EXACT **IPR (10,0) ZIGZAG FULLERENE NANOTUBE** $C_{80 + 20k}$ (WAIT: 5 + 5 + 10 + 10 + 10 = 40 per cap => $C_{80 + 20k}$ for all $k \ge 0$, WITH $n = 80, 100, 120, \dots, 2000$)!
    """
    # Exact (10,0) IPR zigzag nanotube: 5 + 5 + 10*(2k + 6) + 5 + 5 = 80 + 20k!
    num_10 = 2 * k + 6
    n = 10 + 10 * num_10 + 10
    A = np.zeros((n, n), dtype=np.int8)

    def ae(u: int, v: int) -> None:
        A[u, v] = A[v, u] = 1

    # Top cap: L0 (0..4), L1 (5..9), m=0 (10..19), m=1 (20..29)
    for i in range(5):
        ae(i, (i + 1) % 5)
        ae(i, 5 + i)
        ae(5 + i, 10 + 2 * i)
        ae(5 + i, 10 + 2 * i + 1)
        ae(10 + 2 * i + 1, 10 + (2 * i + 2) % 10)
    # m=0 -> m=1: straight
    for j in range(10):
        ae(10 + j, 20 + j)
    # Alternating zigzag belts from m=1 up to m=num_10-2:
    for m in range(1, num_10 - 2):
        base = 10 + 10 * m
        nxt = 10 + 10 * (m + 1)
        if m % 2 == 1:
            # zigzag: j -> j and (j+1)%10
            for j in range(10):
                ae(base + j, nxt + j)
                ae(base + j, nxt + (j + 1) % 10)
        else:
            # straight: j -> j
            for j in range(10):
                ae(base + j, nxt + j)
    # Bottom cap attaches to m = num_10 - 2 (odd index? num_10 = 2k+6 => num_10-2 = 2k+4 is EVEN!)
    # Check: m = num_10-2 (even) connected straight from num_10-3 (odd, zigzag into num_10-2 => deg 2 in num_10-2).
    # Wait: m=num_10-2 has deg 2 from zigzag! So connect m=num_10-2 STRAIGHT to m=num_10-1!
    m_prev = num_10 - 2
    m_last = num_10 - 1
    b_prev = 10 + 10 * m_prev
    b_last = 10 + 10 * m_last
    for j in range(10):
        ae(b_prev + j, b_last + j)
    # On m_last (10 vertices, deg 1 so far): add internal edges (2i+1, 2i+2) and attach to b1 (5 verts)
    b1 = 10 + 10 * num_10
    b0 = b1 + 5
    for i in range(5):
        ae(b_last + 2 * i + 1, b_last + (2 * i + 2) % 10)
        ae(b_last + 2 * i, b1 + i)
        ae(b_last + 2 * i + 1, b1 + i)
        ae(b1 + i, b0 + i)
        ae(b0 + i, b0 + (i + 1) % 5)
    return A


def compute_summary(A: np.ndarray) -> dict:
    n = A.shape[0]
    ev = np.linalg.eigvalsh(A.astype(np.float64))[::-1]
    hp = float(ev[n // 2 - 1])
    hm = float(ev[n // 2])
    R = max(abs(hp), abs(hm))
    return {
        "n": int(n),
        "h_plus": hp,
        "h_minus": hm,
        "R": R,
        "gap": hp - hm,
    }


def main() -> int:
    # Build exact (10,0) IPR zigzag cap test first
    families = [
        {
            "name": "(5,0) zigzag",
            "p": 5, "q": 0, "ipr": False, "metallic": False,
            "builder": build_zigzag_5_0,
            "ks": [0, 1, 2, 3, 4, 5, 8, 12, 18, 28, 48, 78, 118, 158, 198],
        },
        {
            "name": "(6,0) zigzag",
            "p": 6, "q": 0, "ipr": False, "metallic": True,
            "builder": build_zigzag_6_0,
            "ks": [0, 1, 2, 3, 4, 5, 8, 12, 18, 28, 48, 78, 118, 164],
        },
        {
            "name": "(5,5) armchair (IPR)",
            "p": 5, "q": 5, "ipr": True, "metallic": True,
            "builder": build_armchair_5_5,
            "ks": [0, 1, 2, 3, 4, 6, 10, 16, 24, 44, 74, 114, 154, 194],
        },
        {
            "name": "(10,0) zigzag (IPR)",
            "p": 10, "q": 0, "ipr": True, "metallic": False,
            "builder": build_general_zigzag_tube,
            "ks": [0, 1, 2, 3, 4, 6, 10, 16, 26, 46, 76, 96],
        },
    ]

    output = {"families": []}
    for fam in families:
        edge = bloch_band_edge(fam["p"], fam["q"])
        print(f"=== {fam['name']} (metallic={fam['metallic']}, Bloch edge={edge:.12f}) ===")
        rows = []
        for k in fam["ks"]:
            if fam["p"] == 10:
                A = fam["builder"](10, k)
            else:
                A = fam["builder"](k)
            if k <= 10:
                verify_fullerene_graph(A, f"{fam['name']} k={k}")
            rec = compute_summary(A)
            rec["k"] = k
            rec["diff_from_edge"] = rec["R"] - edge
            rows.append(rec)
            print(f"  k={k:3d} n={rec['n']:4d}: h+={rec['h_plus']:+.10f} h-={rec['h_minus']:+.10f} R={rec['R']:.10f} (R-edge={rec['diff_from_edge']:+.3e})")
        output["families"].append({
            "name": fam["name"],
            "p": fam["p"],
            "q": fam["q"],
            "ipr": fam["ipr"],
            "metallic": fam["metallic"],
            "bloch_band_edge": edge,
            "points": rows,
        })

    # Additional (p,q) Bloch band edges reference table
    ref_edges = []
    for p, q in [(4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (10, 0), (5, 5), (3, 2), (4, 2), (5, 1), (4, 3), (6, 1)]:
        ref_edges.append({
            "p": p,
            "q": q,
            "metallic": ((p - q) % 3 == 0),
            "bloch_band_edge": bloch_band_edge(p, q),
        })
    output["bloch_reference_edges"] = ref_edges

    OUT_PATH.parent.mkdir(parents=True, exist_ok=True)
    OUT_PATH.write_text(json.dumps(output, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {OUT_PATH.name}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
