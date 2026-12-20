# The Boyle–Handelman (1991) Spectral Conjecture Is True, and Its Trace Scaling Exponent Equals 1

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v3 (First version: December 7, 2026; This version: December 20, 2026; 23 pages; front-page Lean verification wording and chronology standardized, mathematics and Lean 4 formalization unchanged)  
**Hexagon Math:** https://hexagonmath.org/2612.00795  
**Preprint (Zenodo, all versions):** https://doi.org/10.5281/zenodo.24970196  
**Version v3 record:** https://doi.org/10.5281/zenodo.25457787  
**Cryptographic timestamp proofs:** [timestamps](https://github.com/david44hello/paper_boyle-handelman-spectral-conjecture/tree/main/timestamps)

## Abstract

We prove the Boyle–Handelman (1991) spectral conjecture. Over every dense unital subring of the real numbers, a finite tuple of nonzero complex numbers is the nonzero spectrum of a primitive nonnegative matrix if and only if it satisfies the Perron, coefficients, and trace conditions; together with the Kim–Ormes–Roush theorem for the integers, this completes the conjecture for all unital subrings of the real numbers. Our proof is short, elementary, and division-free, yielding a direct new proof of Boyle and Handelman's real theorem alongside complete characterizations for irreducible periodic, nonnegative, and all-dimension realizations. Upgrading the construction gives an explicit polynomial dimension bound across all dense unital subrings and vanishing-trace patterns, exponentially improving Laffey's bound and matching the Johnson–Loewy–London lower bound to pin the universal trace scaling exponent to 1. These results are verified in Lean.

## Companion Paper

- *The Boyle–Handelman (1993) generalized spectral conjecture holds over subfields for repeated non-real and negative-real Jordan blocks* — Hexagon: https://hexagonmath.org/2612.00797 | Zenodo: https://doi.org/10.5281/zenodo.24970312 | GitHub: https://github.com/david44hello/paper_boyle-handelman-1993-generalized-spectral-conjecture

## Lean 4 Formalization and Palomar Registry

- **Palomar entry:** [`PALOMAR-2026-12-09-000011` (version 1)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-09-000011&version=1) — registered on commit `b09ae38c` (tag [`v2.01`](https://github.com/david44hello/paper_boyle-handelman-spectral-conjecture/tree/v2.01/lean)), comparing seven unconditional main theorems (`theorem_1_boyle_handelman`, `theorem_2_explicit_dimension_bound`, `theorem_2_general_alpha_bound`, `theorem_2_trace_scaling_exponent_eq_one`, `theorem_3_irreducible_periodic`, `corollary_3_1_nonneg`, and `corollary_3_2_all_dimensions` over every dense unital subring R ≠ Z; combining with the published Kim–Ormes–Roush 2000 theorem for R = Z is the paper's external-result synthesis) directly in `lean/RegistryChallenge.lean` vs. `lean/RegistrySolution.lean` via `lake comparator` using `nanoda 0.4.32` (and `con-ron`). The `lean/` and `comparator/` trees on `main` (tag [`v2.00`](https://github.com/david44hello/paper_boyle-handelman-spectral-conjecture/tree/v2.00/lean)) are byte-identical to registered tag `v2.01`.
- **[lean/](lean/)** — Lean 4.35.0 formalization (library `BoyleHandelman`, Mathlib `v4.35.0`): unconditionally proves all 29 formalized results of the paper in `BoyleHandelman.Paper.Statements` from Lean's three standard kernel axioms alone (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero `native_decide`, zero `maxHeartbeats` overrides, and zero `sorry` in `lean/BoyleHandelman/` and `lean/RegistrySolution.lean` (open Conjecture 6.1 is not formalized). Start with [lean/README.md](lean/README.md).
- **[comparator/](comparator/)** — Full 29-target `lake comparator` challenge and configuration for `BoyleHandelman.Paper.Statements`. See [comparator/README.md](comparator/README.md).

## Contents

- `Goel_boyle_handelman_spectral_conjecture_v3.pdf` — paper, version v3 (23 pages).
- `Goel_boyle_handelman_spectral_conjecture_v3.tex` — self-contained LaTeX source (all five TikZ/pgfplots figures inlined).
- `lean/` — Lean 4 formalization, Palomar registry challenge/solution pair (`RegistryChallenge.lean`, `RegistrySolution.lean`, `formalization.yaml`), and verification scripts.
- `comparator/` — Full 29-target `lake comparator` challenge and configuration.
- `SHA256SUMS` — SHA-256 checksums for the tracked repository files.
- `LICENSE` and `NOTICE` — Apache License 2.0 (applies to repository code, Lean 4 formalization, and comparator infrastructure).

## Rights

- **Paper PDF and LaTeX source (`Goel_boyle_handelman_spectral_conjecture_v3.pdf`, `Goel_boyle_handelman_spectral_conjecture_v3.tex`):** Copyright (C) Dave Goel 2026–present. All rights reserved.
- **Lean 4 formalization, comparator, and repository code (`lean/`, `comparator/`):** Copyright (C) Dave Goel 2026–present. Licensed under the Apache License 2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (50 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 17:38:34 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980959** (`2026-12-20 17:44:32 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
