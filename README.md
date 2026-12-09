# The Boyle–Handelman (1991) Spectral Conjecture Is True, and Its Trace Scaling Exponent Equals 1

**Author:** Dave Goel  
**Version:** 2.00 (First version: December 7, 2026; This version: December 9, 2026; 22 pages)  
**Hexagon Math:** https://hexagonmath.org/2612.00795  
**Preprint (Zenodo, all versions):** https://doi.org/10.5281/zenodo.24970196  
**Version 2.00 record:** https://doi.org/10.5281/zenodo.25012679

## Abstract

We prove the Boyle–Handelman (1991) spectral conjecture. Over every dense unital subring of the real numbers, a finite tuple of nonzero complex numbers is the nonzero spectrum of a primitive nonnegative matrix if and only if it satisfies the Perron, coefficients, and trace conditions; together with the Kim–Ormes–Roush theorem for the integers, this completes the conjecture for all unital subrings of the real numbers. Our proof is short, elementary, and division-free, yielding a direct new proof of Boyle and Handelman's real theorem alongside complete characterizations for irreducible periodic, nonnegative, and all-dimension realizations. Upgrading the construction gives an explicit polynomial dimension bound across all dense unital subrings and vanishing-trace patterns, exponentially improving Laffey's bound and matching the Johnson–Loewy–London lower bound to pin the universal trace scaling exponent to 1. These results are verified in Lean.

## Companion Paper

- *The Boyle–Handelman (1993) generalized spectral conjecture holds over subfields for repeated non-real and negative-real Jordan blocks* — Hexagon: https://hexagonmath.org/2612.00797 | Zenodo: https://doi.org/10.5281/zenodo.24970312 | GitHub: https://github.com/david44hello/paper_boyle-handelman-1993-generalized-spectral-conjecture

## Lean 4 Formalization and Palomar Registry

- **Palomar entry:** [`PALOMAR-2026-12-09-000011` (version 1)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-09-000011&version=1) — registered on commit `b09ae38c` (tag `v2.01`, `high` trust / Mathlib-only challenge, automated review: `NO PROBLEMS IDENTIFIED`), comparing seven 100%-unconditional flagship theorems (`theorem_1_boyle_handelman`, `theorem_2_explicit_dimension_bound`, `theorem_2_general_alpha_bound`, `theorem_2_trace_scaling_exponent_eq_one`, `theorem_3_irreducible_periodic`, `corollary_3_1_nonneg`, and `corollary_3_2_all_dimensions` over every dense unital subring $R \neq \mathbb{Z}$; combining with the published Kim–Ormes–Roush 2000 theorem for $R = \mathbb{Z}$ is the paper's external-result synthesis) directly in `lean/RegistryChallenge.lean` vs. `lean/RegistrySolution.lean` via `lake comparator` using `nanoda 0.4.32` (and `con-ron`). The `lean/` and `comparator/` trees on `main` (tag `v2.00`) are byte-identical to registered tag `v2.01`.
- **[lean/](lean/)** — Lean 4.35.0 formalization (library `BoyleHandelman`, Mathlib `v4.35.0`): unconditionally proves all 29 mapped claims of the paper in `BoyleHandelman.Paper.Statements` from Lean's three standard kernel axioms alone (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero `native_decide`, zero `maxHeartbeats` overrides, and zero `sorry` in `lean/BoyleHandelman/` and `lean/RegistrySolution.lean` (open Conjecture 6.1 is not formalized). Start with [lean/README.md](lean/README.md) and [lean/WHAT_TO_READ.md](lean/WHAT_TO_READ.md).
- **[comparator/](comparator/)** — Full 29-target `lake comparator` challenge and configuration for `BoyleHandelman.Paper.Statements`. See [comparator/README.md](comparator/README.md).

## Contents

- `Goel_boyle_handelman_spectral_conjecture.pdf` — standalone paper, version 2.00 (22 pages).
- `boyle_handelman_spectral_conjecture.tex` — self-contained LaTeX source (all five TikZ/pgfplots figures inlined).
- `lean/` — Lean 4 formalization, Palomar registry challenge/solution pair (`RegistryChallenge.lean`, `RegistrySolution.lean`, `formalization.yaml`), and verification scripts.
- `comparator/` — Full 29-target `lake comparator` challenge and configuration.
- `LICENSE` and `NOTICE` — Apache License 2.0 (applies to repository code, Lean 4 formalization, and comparator infrastructure).

## Rights

- **Paper PDF and LaTeX source (`Goel_boyle_handelman_spectral_conjecture.pdf`, `boyle_handelman_spectral_conjecture.tex`):** Copyright (C) Dave Goel. All rights reserved.
- **Lean 4 formalization, comparator, and repository code (`lean/`, `comparator/`):** Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE).
