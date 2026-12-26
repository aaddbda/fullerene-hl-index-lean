# Extremal HOMO–LUMO Indices, Elementary Trace-Moment Bounds, and Nanotube Asymptotics for Fullerenes

Companion repository (data, OpenMP scanner, 100-digit / exact rational $LDL^\top$ certification, Lean 4.36.0 formalization, and manuscript source) for:

> Wangchaohong Ke, *"Extremal HOMO–LUMO Indices, Elementary Trace-Moment Bounds, and Nanotube Asymptotics for Fullerenes"* (2026).

## Key Results

| Component | Scope | Verified Result |
| :--- | :--- | :--- |
| **Elementary SOS moment bound** | Matrix-level Theorem 2.4 (`TraceMomentBound.lean`) + fullerene closed-walk derivation (Section 2.3) | $R(C_n) < 13/10 < \sqrt{2}$ for every fullerene $C_n$ ($n \ge 20$), without invoking `arXiv:2502.13139v3` |
| **Component stability & bipartization defect** | General graphs (`ComponentReduction.lean`, `InterlacingAndDefect.lean`) | $R(G_1 \sqcup G_2) \le \max\{R(G_1), R(G_2)\}$ and $R(G) \le \lambda_{\lfloor(n+1)/2\rfloor - s}(G_{\mathrm{bip}})$ |
| **Exhaustive spectral censuses** | `buckygen` + `plantri` + OpenMP (`src/hl_scanner.cpp`) | `1,456,598` general fullerenes ($20 \le n \le 100$): $\max R = \phi^{-1}$ attained by exactly 5 isomers ($C_{32}, C_{44}, C_{50}\times 2, I_h\text{-}C_{60}$); `578,806` IPR fullerenes ($60 \le n \le 140$): $I_h\text{-}C_{60}$ uniquely maximizes both $R$ and $\Delta_{\mathrm{HL}}$ |
| **Capped nanotube asymptotics** | Parametric $(p,q)$ tubes up to $n = 2000$ (`src/nanotube_families.py`) | Metallic $(6,0)$, $(5,5)$: $O(n^{-1}) \to 0$; semiconducting IPR $(10,0) \to \gamma_{10,0} \approx 0.17557$; non-IPR $(5,0) \to$ cap-localized Tamm state $0.288456 < \phi^{-2}$ |
| **Lean 4.36.0 pure-kernel certificates** | `lean/Track7HLIndex/` (`AxiomAudit.lean`) | 37 audited declarations strictly within `[propext, Classical.choice, Quot.sound]`, including `c32_has_phiInv_eigenvalue` and `c60_has_phiInv_eigenvalue` ($\phi^{-1} = (\sqrt{5}-1)/2$) |

## Reproducibility

```bash
# Full verification (path hygiene, Lean hygiene, 100-digit mpmath + exact LDL^T, Lean build & axioms, PDF, SHA-256)
bash verify.sh --check

# Build Lean 4 library and audit axioms directly
cd lean && lake build Track7HLIndex && lake env lean Track7HLIndex/AxiomAudit.lean
```

## License

Apache License 2.0 (see [LICENSE](LICENSE)).
