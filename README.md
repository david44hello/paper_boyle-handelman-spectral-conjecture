# The Boyle–Handelman (1991) Spectral Conjecture Is True, and Its Trace Scaling Exponent Equals 1

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v5` (2026-12-30)  
**Permanent record:** https://mathpreprints.org/BNENZ.SPMQX  
**Preprint (Zenodo, v5):** https://doi.org/10.5281/zenodo.25791044  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.24970196  
**Hexagon Math:** https://hexagonmath.org/2612.00795

## Abstract

We prove the Boyle–Handelman (1991) spectral conjecture. Over every dense unital subring of the real numbers, a nonempty finite tuple of k nonzero complex numbers is the nonzero spectrum of a primitive nonnegative matrix if and only if it satisfies the Perron, coefficients, and trace conditions; together with the Kim–Ormes–Roush theorem for the integers, this completes the conjecture for all unital subrings of the real numbers. Our proof is short, elementary, and division-free, yielding a direct new proof of Boyle and Handelman's real theorem alongside complete characterizations for irreducible periodic and nonnegative realizations, and realization in every dimension above any realizing dimension. For k ≥ 2, upgrading the construction gives an explicit polynomial dimension bound across all dense unital subrings and admissible vanishing-trace patterns, exponentially improving Laffey's bound and matching the Johnson–Loewy–London lower bound to pin the universal trace scaling exponent to 1 (for k ≥ 3).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_boyle-handelman-spectral-conjecture/tree/main/lean (checked with lake comparator using nanoda 0.4.32). All 29 checked statements (Theorems 1–3, Corollaries 3.1–3.2, Lemmas 2.1–2.3, 2.5, 4.1, and A.1–A.3, Propositions 2.4 and 2.6, the exact arithmetic examples of Section 5, and the Section 6 results on non-unital subrings and the submatrix determinant identity) are proved unconditionally using only Lean's three standard axioms. The Palomar entry registers 7 selected statements, which cover Theorems 1–3 and Corollaries 3.1–3.2 over dense unital subrings. Not formalized: the case of the integers, which is cited from Kim, Ormes, and Roush, and the results of Eriksson that Section 6 cites. Conjecture 6.1 of versions 1 to 4 was refuted by Eriksson (2026). It was never one of the checked statements, and Open Question 6.1 stands in its place in version 5. The notes in lean/ were written for an earlier version and still list it as an open conjecture. Theorem numbers as in version 5 of the paper; those of version 4 are the same.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-09-000011&version=1

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_boyle-handelman-spectral-conjecture/

## Contents

- `paper/Goel_boyle_handelman_spectral_conjecture_v5.pdf`: the paper (v5, 23 pages).
- `paper/Goel_boyle_handelman_spectral_conjecture_v5.tex`: its LaTeX source.
- `lean/` and `comparator/`: the Lean 4 formalization.
- To check the Lean files: install Lean with [`elan`](https://github.com/leanprover/elan), then `cd lean && bash scripts/check.sh`.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_boyle-handelman-spectral-conjecture/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_boyle-handelman-spectral-conjecture/blob/main/timestamps/v3/SHA256SUMS.txt) (50 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 17:38:34 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980959** (`2026-12-20 17:44:32 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_boyle-handelman-spectral-conjecture/blob/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_boyle-handelman-spectral-conjecture/blob/main/timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 14:38:04 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981319** (`2026-12-23 15:19:56 UTC`)
- **`v5`** — [`timestamps/v5/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_boyle-handelman-spectral-conjecture/blob/main/timestamps/v5/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v5/SHA256SUMS.txt`](https://github.com/david44hello/paper_boyle-handelman-spectral-conjecture/blob/main/timestamps/v5/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 12:45:08 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982309** (`2026-12-30 12:54:54 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
