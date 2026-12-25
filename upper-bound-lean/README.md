# Planar Euclidean Minimum Spanning Tree Constant Upper Bound (`C_109a <= 683 / 1000`)

For `n` independent uniform points in `[0, 1]^2`, `expectedMSTLength n` denotes the expected Euclidean minimum spanning tree length. This package proves:

```lean
theorem Emst109.c109a_emst_upper_bound :
    limsup (fun n : ℕ => expectedMSTLength n / Real.sqrt (n : ℝ)) atTop ≤ (683 : ℝ) / 1000
```

This improves on Gilbert's 1965 unstarred upper bound `1 / √2 ≈ 0.7071` (`doi:10.1137/0113021`), though it remains weaker than the three 2026 computer-assisted starred upper bounds in `teorth/optimizationproblems` (snapshot 2026-12-25): `[Eri2026-109a]` (`0.66387*`, L. Eriksson, `https://airr.science/papers/ARR-2026-136SKJ4K1M8V7AMG/`), `[Gup2026-109a]` (`0.6595027*`, M. Gupta), and `[Gup2026-109a-upper2]` (`0.6573556*`, M. Gupta). While `[Eri2026-109a]` includes a Lean 4 `Bounds.lean` checking arithmetic steps given searched values, this package independently formalizes both the probability argument (Kruskal and one-move leftmost-vertex exclusion limit) and the finite grid certificate in Lean 4.36.0. `Solution.lean` and its dependencies contain zero `sorry` and zero `native_decide`; `Challenge.lean` retains a placeholder `sorry` for Comparator.

## Proof Overview

1. **Kruskal integral bound (`Emst109.Kruskal`)**: Expresses the MST length as the integral of the number of connected components of the threshold graph `threshGraph X r` minus 1, bounded above by the count of leftmost vertices at distance threshold `r`.
2. **Finite-`n` probabilistic exclusion (`Emst109.ProbBound`)**: Bounds the interior leftmost probability by the exact two-sided one-move exclusion functional over the 180 certified disjoint cells, controls boundary and large-`r` regimes explicitly for `n >= 256`, and applies dominated convergence to pass to the Gaussian limit `∫_0^4 exp(-π r^2 / 2) W_1(r^2)^2 dr + ∫_4^∞ exp(-π r^2 / 2) dr`.
3. **Exact integer certificate (`Emst109.CertCheck`, `CertData`, `ExpSound`, `CertSound`, `AnalyticSound`)**: Checks validity, disjointness, and sorting of 180 grid cells (`D = 4096`, `Ku = 32`, `S = 10^12`) with vertical probe strips inside the Lean 4.36.0 kernel via `decide +kernel`, certifies 160 midpoint/trapezoid slices on `[0, 4]` summing to `682441738098 / 10^12 <= 6829 / 10000`, and bounds the Gaussian tail on `(4, ∞)` by `10^-9`, yielding `683 / 1000`.

## Module Overview

- `Challenge.lean`, `Solution.lean`, `AxiomAudit.lean`, `comparator.json` — Standalone problem statement, assembly proof, axiom audit, and Comparator configuration.
- `Emst109/Defs.lean` — Core definitions matching `Challenge.lean`.
- `Emst109/CertCheck.lean`, `Emst109/CertData.lean` — Zero-Mathlib integer certificate checker and 180-cell / 160-slice data.
- `Emst109/ExpSound.lean`, `Emst109/CertSound.lean`, `Emst109/AnalyticSound.lean` — Soundness of fixed-point exponentials, polar-strip probe volumes, summation-by-parts `W_1` bounds, quadrature slices, and Gaussian tail.
- `Emst109/Kruskal.lean` — Measurability and Kruskal threshold-graph upper bound on `mstLength`.
- `Emst109/ProbBound.lean` — Finite-`n` one-move exclusion bound, boundary/tail estimates, and dominated convergence limit.
- `Emst109/Main.lean` — Combines `ProbBound.limsup_expectedMSTLength_div_sqrt_le` and `AnalyticSound.certified_split_le`.

## Building

```bash
lake exe cache get
lake build
```

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du. Licensed under the [MIT License](../LICENSE).
