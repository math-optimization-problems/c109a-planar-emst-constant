# Upper Bound for the Planar Euclidean Minimum Spanning Tree Constant (`C_109a`)

Lean 4.36.0 (`Mathlib v4.36.0`) formalization of an upper bound for [`teorth/optimizationproblems` constant `109a`](https://teorth.github.io/optimizationproblems/constants/109a.html):

$$C_{109a} \le \frac{683}{1000} = 0.683.$$

## Package

- [`upper-bound-lean/`](upper-bound-lean/) — Proves `Emst109.c109a_emst_upper_bound` (`C_109a ≤ 683/1000`, improving on Gilbert's 1965 unstarred `1/√2 ≈ 0.7071`; leading starred entries in `teorth/optimizationproblems` are `[Eri2026-109a]` `0.66387*`, `[Gup2026-109a]` `0.6595027*`, and `[Gup2026-109a-upper2]` `0.6573556*`) via Kruskal's edge-length integral representation, a one-move local exclusion bound over leftmost vertices using 180 disjoint axis-aligned cells on a `4096 x 4096` grid, and certified 160-slice quadrature plus Gaussian tail bounds.

## Building

```bash
cd upper-bound-lean
lake exe cache get
lake build
```

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du. Licensed under the [MIT License](LICENSE).
