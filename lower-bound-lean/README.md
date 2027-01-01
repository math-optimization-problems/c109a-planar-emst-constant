# Planar Euclidean Minimum Spanning Tree Constant ($C_{109a}$): Lower Bound in Lean 4

Lean 4.36.0 formalization certifying the rational lower bound
$$C_{109a} \ge \frac{6293}{10000} = 0.6293$$
on the planar Euclidean minimum spanning tree constant $C_{109a}$, defined directly from finite i.i.d. uniform point sets $X_1, \dots, X_n \in [0, 1]^2$:
$$C_{109a}^{\mathrm{LB}} = \liminf_{n \to \infty} \frac{\mathbb{E}[L_{\mathrm{MST}}(X_1, \dots, X_n)]}{\sqrt{n}}.$$

This improves on the unstarred lower bounds $0.6008$ (`[AB1992]`, `doi:10.1214/aoap/1177005773`, threshold-component series expansion) and $0.6289$ (`[DERS2025]`, `arXiv:2510.23373`, chromatic persistent homology) via a direct empty-lens / relative-neighborhood-graph integral bound (`[Tou1980]`, `doi:10.1016/0031-3203(80)90066-7`) with $R_0 = 111/100$ and a 9th-order alternating Taylor estimate. Tighter unrefereed computer-assisted lower bounds (`0.64205*` and higher) are recorded in the problem catalog.

## Mathematical Overview

1. **Empty-lens MST cycle property (`EMST2DLB/LensBase.lean`)**: For every finite configuration $X : \mathrm{Fin}\, n \to [0, 1]^2$ ($n \ge 2$) and any minimum spanning tree $T$ of $X$, every edge $\{u, v\}$ of $T$ of length $s = \|X_u - X_v\|$ has an empty open lens $B(X_u, s) \cap B(X_v, s) \cap \{X_w : w \ne u, v\} = \emptyset$ (otherwise replacing $\{u, v\}$ by $\{u, w\}$ or $\{v, w\}$ yields a strictly shorter spanning tree). Consequently, for every $r \in [0, \sqrt{2}]$,
   $$\#\{e \in E(T) : |e| > r\} \ge (n - 1) - \#\{\text{empty-lens pairs of length } \le r\}.$$
2. **2D lens area lower bound and polar integral (`EMST2DLB/LensArea.lean`)**: Translation and rotation invariance of 2D Lebesgue measure yields $|B(p, s) \cap B(q, s)| \ge (\frac{2\pi}{3} - \frac{\sqrt{3}}{2}) s^2 = |L| s^2$ for $\|p - q\| = s$. For interior points $p \in [2r, 1-2r]^2$ and $r \le R_0 / \sqrt{n}$ ($R_0 = 111/100$), integrating over $q \in B(p, r)$ in polar coordinates gives
   $$\mathbb{E}[\#\{\text{interior empty-lens pairs } \le r\}] \le \frac{\pi n (n - 1)}{2 (n - 2) |L|} \left(1 - e^{-(n-2)|L| r^2}\right),$$
   while boundary pairs contribute $O(n^{-1/2}) \to 0$.
3. **Elementary alternating Taylor bound (`Solution.lean`)**: Integrating $r \in [0, R_0 / \sqrt{n}]$ and applying the 9th-order alternating Taylor lower bound on $e^{-L_0 t^2}$ ($L_0 = 1228369 / 1000000 \le |L|$) yields
   $$C_{109a}^{\mathrm{LB}} \ge R_0 - \frac{\pi}{2 L_0} \int_0^{R_0} \left(1 - e^{-L_0 t^2}\right) dt \ge \frac{6293}{10000}.$$

## Repository Layout

- `Challenge.lean`: Problem statement defining `EMST2DLB.emstConst2DLB` and `EMST2DLB.c109a_ge_bound` (contains a single placeholder `sorry` for Comparator matching).
- `Solution.lean`: Zero-`sorry` proof of `EMST2DLB.c109a_ge_bound`.
- `EMST2DLB/LensBase.lean`: Continuity/integrability of `mstLength`, existence of an attaining MST, empty-lens MST edge exclusion, and finite-$n$ threshold integral lower bound.
- `EMST2DLB/LensArea.lean`: 2D lens area lower bound $(\frac{2\pi}{3} - \frac{\sqrt{3}}{2}) s^2$, polar integration of $(1 - |L| s^2)^{n-2}$, boundary strip bound, and asymptotic `liminf` bound.

## Build Instructions

```bash
lake exe cache get
lake build
```

## References

- G. T. Toussaint, *The relative neighbourhood graph of a finite planar set*, Pattern Recognition **12**(4) (1980), 261–268, `doi:10.1016/0031-3203(80)90066-7`.
- J. M. Steele, *Growth rates of Euclidean minimal spanning trees with power weighted edges*, Ann. Probab. **16** (1988), 1767–1787, `doi:10.1214/aop/1176991596`.
- F. Avram and D. Bertsimas, *The minimum spanning tree constant in geometrical probability and under the independent model: a unified approach*, Ann. Appl. Probab. **2** (1992), 113–130, `doi:10.1214/aoap/1177005773`.
- O. Draganov, H. Edelsbrunner, S. Rosenmeier, and M. Saghafian, *Expected length of the Euclidean minimum spanning tree and 1-norms of chromatic persistence diagrams in the plane*, `arXiv:2510.23373` (2025).
- Problem catalog: `teorth/optimizationproblems` (`constants/109a.md`), maintained by Damek Davis, Paata Ivanisvili, and Terence Tao.

## AI Assistance

Prepared with AI assistance.

## License

Copyright (c) 2026 G. Du. Licensed under the Apache License, Version 2.0 (`Apache-2.0`); see `../LICENSE`.
