# Open-Status & Literature Red-List Audit — Track 7 (`track7_hl_index`)

> **Date:** 2026-12-26  
> **Original Target (Handoff):** Mohar's Planar Subcubic HOMO–LUMO Index Conjecture ($`R(G) \le 1`$)  
> **Decision Gate Outcome:** **TRIGGERED (Resolved in 2025–2026)** $`\longrightarrow`$ **Pivoted to Fullerene & Girth-5 Planar Cubic HL-Index Analysis**

---

## 1. Phase 0 Decision Gate Finding: Mohar's Planar Subcubic Conjecture Is Resolved

For a finite simple graph $`G`$ of order $`n`$ with adjacency eigenvalues $`\lambda_1(G) \ge \lambda_2(G) \ge \dots \ge \lambda_n(G)`$, define

$$
h_+(G) = \lambda_{\lfloor (n+1)/2 \rfloor}(G), \qquad h_-(G) = \lambda_{\lceil (n+1)/2 \rceil}(G), \qquad R(G) = \max\{|h_+(G)|,\, |h_-(G)|\}.
$$

Our exhaustive audit of primary literature through December 2026 (verified directly against arXiv source files, Crossref, and published PDFs) establishes the following timeline:

| Year | Authors | Reference / Status | Exact Theorem Scope |
| :--- | :--- | :--- | :--- |
| 2010 | Patrick W. Fowler & Tomaž Pisanski | *MATCH Commun. Math. Comput. Chem.* 64(2), 373–390 | Introduced HOMO–LUMO maps and the *chemical triangle*; proved $`R(G) \le 1`$ for chemical trees and $`n \le 12`$; conjectured finitely many exceptions among connected subcubic graphs (Heawood graph at $`(\sqrt{2}, -\sqrt{2})`$). |
| 2010 | Patrick W. Fowler & Tomaž Pisanski | *Acta Chim. Slov.* 57(3), 513–517 | Introduced HOMO–LUMO maps for fullerenes; computational observations on pseudo-closed vs. properly closed fullerene shells. |
| 2012 | Gašper Jaklič, Patrick W. Fowler & Tomaž Pisanski | *Ars Math. Contemp.* 5(1), 99–105 | Formalized the HL-index $`R(G)`$. |
| 2013 | Xueliang Li, Yiyang Li, Yongtang Shi & Ivan Gutman | *MATCH Commun. Math. Comput. Chem.* 70(1), 85–96 | Proved $`R(G) \le \mathcal{E}(G)/n`$ (average energy bound). |
| 2013 | Bojan Mohar | *MATCH Commun. Math. Comput. Chem.* 70(1), 79–84 | Proved $`R(G) \le 1`$ for all **bipartite planar** subcubic graphs. |
| 2014 | Krystal Guo & Bojan Mohar | *Linear Algebra Appl.* 449, 68–75 (`10.1016/j.laa.2014.02.016`) | Infinite family of connected bipartite cubic graphs with $`h_+ = 1, h_- = -1`$. |
| 2014 | V. I. Benediktovich | *Dokl. Nats. Akad. Nauk Belarusi* 58(4), 23–30 | Proved $`R(G) \le 1`$ for subcubic **outerplanar** graphs. |
| 2015 | Bojan Mohar | *J. Combin. Theory Ser. B* 112, 78–92 (`10.1016/j.jctb.2014.12.001`, `arXiv:1401.1865`) | Proved $`R(G) \le \sqrt{2}`$ for all subcubic graphs and $`R(G) \le \sqrt{d}`$ for $`\Delta(G) \le d`$; posed **Conjecture: $`R(G) \le 1`$ for every planar subcubic graph**. |
| 2015 | Bojan Mohar & Behruz Tayfeh-Rezaie | *J. Algebraic Combin.* 41(3), 899–909 (`10.1007/s10801-014-0558-x`) | Proved $`R(G) \le \sqrt{d-2}`$ for bipartite $`\Delta \le d`$ ($`d \ge 3`$) except incidence graphs of projective planes of order $`d-1`$. |
| 2016 | Bojan Mohar | *Combin. Probab. Comput.* 25(5), 768–790 (`10.1017/s0963548316000201`, `arXiv:1309.7395`) | Proved $`R(G) \le 1`$ for **all bipartite subcubic graphs** except the Heawood graph. |
| 2016 | Gian Paolo Clemente & Alessandra Cornaro | *J. Inequal. Appl.* 2016:285 (`10.1186/s13660-016-1234-6`) | Majorization bounds on the HL-index. |
| 2021 | Alicia J. Kollár & Peter Sarnak | *Commun. Am. Math. Soc.* 1(1), 1–38 (`10.1090/cams/3`) | Spectral gap set $`(-1, 1)`$ for cubic graphs; infinite Kollár–Sarnak family with no eigenvalues in $`(-1,1)`$ ($`h_+ = h_- = -1`$). |
| 2024 | Yuzhenni Wang & Xiao-Dong Zhang | *Discrete Appl. Math.* 342, 138–141 (`10.1016/j.dam.2023.09.015`, `arXiv:2311.01884`) | Proved $`R(G) \le 1`$ for **$`K_4`$-minor-free** subcubic graphs and subcubic graphs containing $`K_{2,3}`$. |
| 2025 | Zhengbo Chen, Zhouningxin Wang & Xiao-Dong Zhang | *Discrete Math.* 348(12), 114611 (`10.1016/j.disc.2025.114611`) | Proved $`R(G) \le 1`$ for subcubic graphs with $`\mathrm{mad}(G) < 44/17`$ and planar subcubic graphs of girth $`\ge 8`$. |
| **2025/2026** | **Hricha Acharya, Benjamin Jeter & Zilin Jiang** | **`arXiv:2502.13139v3`** (submitted 2025-02-18; rev. 2026-08-16; 59 pp., 167 diagrams + ancillary Lean) | **Theorem 1.1: Every connected subcubic graph except the Heawood graph satisfies $`h_+(G), h_-(G) \in [-1, 1]`$.** **SETTLES** both Fowler–Pisanski (2010) and Mohar's planar subcubic conjecture (2015)! |
| 2026 | Krystal Guo & Gordon F. Royle | *J. Combin. Theory Ser. B* 176, 561–583 (`10.1016/j.jctb.2025.10.008`, `arXiv:2409.02678`) | Complete classification of connected cubic graphs with no eigenvalues in $`(-1,1)`$ (2 infinite families + 14 sporadic, noting Heawood and $`K_4`$). |
| 2026 | Shenwei Huang & Zilin Jiang | `arXiv:2601.01482v3` (2026-01-04; rev. 2026-08-28; 34 pp. + Lean) | Complete classification of non-cubic connected subcubic graphs without eigenvalues in $`(-1,1)`$ (2 infinite families + 7 sporadic). |
| 2026 | Hricha Acharya, Zilin Jiang & Shengtong Zhang | `arXiv:2603.27434v1` (2026-03-28; 16 pp.) | Proved $`h_+(G) \le \sqrt{d-1}`$ for all $`\Delta \le d`$ ($`d \ge 3`$); $`h_-(G) \ge -\sqrt{d-1}`$ for triangle-free graphs, when $`d-1`$ is a square, or $`d \ge 75`$; $`R(G) \le \sqrt{\overline{d}(G)}`$. Left $`d=4`$ lower bound $`-\sqrt{3}`$ and non-projective-plane $`d=4`$ bound $`\sqrt{2}`$ open. |
| 2026 | Zhengbo Chen, Yuzhenni Wang & Xiao-Dong Zhang | `arXiv:2608.09353v1` (2026-08-10; 15 pp.) | Proved $`R(G) \le \sqrt{5}-1`$ for all $`K_4`$-minor-free and $`K_{2,3}`$-minor-free graphs (sharp on outerplanar); $`R(G) \le \sqrt{2}`$ for $`\Delta \le 4, \mathrm{mad}(G) \le 8/3`$; average-degree threshold $`\tau_d`$. Explicitly confirms `arXiv:2502.13139` resolved Mohar's planar subcubic conjecture. |

**Conclusion of Red-List Check:**
Attempting to prove or refute $`R(G) \le 1`$ for planar subcubic graphs would duplicate an already-settled theorem (`arXiv:2502.13139v3`, independently cited as resolved in `arXiv:2603.27434v1`, `arXiv:2601.01482v3`, and `arXiv:2608.09353v1`). Note that the Heawood graph ($`14`$ vertices, bipartite, non-planar) is the sole connected exception.

---

## 2. Verified Open Pivot: Fullerene & Girth-5 Planar Cubic HL-Index

Following Section 3 (Phase 0.2) of `docs/HANDOFF_TRACK7_PLANAR_SUBCUBIC_HL_INDEX.md`, we pivot to **verified open questions** on the HL-index of **fullerene graphs** $`C_n`$ (3-connected planar cubic graphs with 12 pentagonal and $`n/2 - 10`$ hexagonal faces) and **girth-5 planar cubic graphs**:

1. **Exact Sub-Unit Extremal Behavior of Fullerenes & IPR Fullerenes**:
   - While Acharya–Jeter–Jiang implies $`R(C_n) \le 1`$, **no sub-unit universal upper bound $`R(C_n) \le c < 1`$** is proved for fullerenes or IPR fullerenes, nor has an exhaustive high-precision certified census of extremal $`R(C_n)`$, $`h_+(C_n)`$, $`h_-(C_n)`$, and $`\Delta_{\mathrm{HL}}(C_n)`$ been compiled across all isomers through $`C_{100}`$ (general) and $`C_{140}`$ (IPR).
   - Moreover, **girth-5 planar cubic graphs** (allowing heptagonal and larger faces alongside pentagons and hexagons) provide a sharp structural control separating fullerene constraints ($`f_k = 0`$ for $`k \ge 7`$, $`\sum (6-k)f_k = 12`$) from general girth-5 planarity.
2. **Asymptotic Non-Vanishing & Metallic/Semiconducting Dichotomy as $`n \to \infty`$**:
   - Every fullerene has only $`12`$ pentagonal defects embedded in $`n/2 - 10 \to \infty`$ hexagons. Naive expectation suggests $`R(C_n) \to 0`$ as $`n \to \infty`$ (since the hexagonal lattice has zero band gap at the Dirac cones).
   - In fact, $`R(C_n)`$ exhibits a **sharp metallic/semiconducting dichotomy**: capped metallic $`(p,q)`$ nanotubes ($`p-q \equiv 0 \pmod 3`$) satisfy $`R(C_n) = O(1/n) \to 0`$, whereas capped semiconducting tubes ($`p-q \not\equiv 0 \pmod 3`$) stay bounded strictly away from $`0`$, governed either by the exact bipartite Bloch band-gap edge $`\gamma_{p,q}`$ (e.g., IPR $`(10,0) \to \gamma_{10,0} \approx 0.1755705046`$) or by cap-localized Tamm boundary states inside $`(-\gamma_{p,q}, +\gamma_{p,q})`$ (e.g., $`(5,0) \to 0.2884561185 < \gamma_{5,0} = \phi^{-2} \approx 0.3819660113`$).
3. **Self-Contained, Elementary Analytical Bounds & Lean 4.36.0 Formalization**:
   - Disjoint-union stability (`R(G_1 ⊔ G_2) ≤ max(R(G_1), R(G_2))`), completing the connected-to-disconnected bridge for `arXiv:2502.13139v3`.
   - A **15-line elementary algebraic proof** using the exact fullerene closed-walk traces ($`\mathrm{tr}(A^k)`$ for $`k=0,\dots,6`$) yielding an unconditional sub-$`\sqrt{2}`$ upper bound $`R(C_n) < 13/10 = 1.3 < \sqrt{2}`$ for all fullerenes $`C_n`$ ($`n \ge 20`$), completely independent of the 167-diagram case analysis of `arXiv:2502.13139v3`.
   - Cauchy-interlacing **odd-cycle-transversal (bipartization defect)** bound linking $`R(G)`$ to the bipartite core $`G - S`$.
   - Exact **Lean 4.36.0 kernel-verified certificates** (zero `sorry`, zero `native_decide`, standard axioms only) for $`C_{20}`$, $`I_h\text{-}C_{60}`$, the Petersen graph ($`R = 1`$, proving why the girth-5 moment profile alone cannot drop below $`1`$ without planarity/fullerene constraints), and the global extremal fullerene isomers discovered in Phase 1.

---

## 3. Secondary Open Problems Noted for Future Work
- **Acharya–Jiang–Zhang (2026) Conjecture for $`d=4`$**: Every graph with $`\Delta(G) \le 4`$ has $`h_-(G) \ge -\sqrt{3}`$, and every graph with $`\Delta(G) \le 4`$ except disjoint unions of $`\mathrm{PG}(2,3)`$ incidence graphs satisfies $`R(G) \le \sqrt{2}`$.
- **Exact Supremum of Fullerenes**: Determining whether $`R(C_n) \le \phi^{-1} = \frac{\sqrt{5}-1}{2}`$ holds for all fullerenes (attained by exactly five isomers through $`C_{100}`$: one $`C_{32}`$, one $`C_{44}`$, two $`C_{50}`$ isomers, and $`I_h\text{-}C_{60}`$), and whether $`I_h\text{-}C_{60}`$ is the unique global maximizer among all IPR fullerenes.
