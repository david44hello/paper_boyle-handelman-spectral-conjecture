<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-09-000011](https://palomar-registry.org/entry?id=PALOMAR-2026-12-09-000011&version=1).**

All main theorems of the paper are proved using only Lean's three standard axioms, with no external results assumed.

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again for the theorems in its entry | registered December 9, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_boyle-handelman-spectral-conjecture/
<!-- LIVE-LINKS-END -->

# The Boyle–Handelman (1991) Spectral Conjecture Is True, and Its Trace Scaling Exponent Equals 1

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_boyle-handelman-spectral-conjecture).

This directory provides a Lean 4 (`v4.35.0`) formalization of all 29 mapped claims of the paper (`29` distinct declarations in `BoyleHandelman.Paper.Statements`), with zero custom Lean axioms, zero external mathematical hypotheses, zero `native_decide`, zero `maxHeartbeats` overrides, and zero `sorry` placeholders anywhere in `BoyleHandelman/` or `RegistrySolution.lean`. Every mapped declaration depends solely on Lean's three standard kernel axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **All 29 of 29 mapped declarations** are proved unconditionally — covering Theorem 1 (complete iff resolution of the Boyle–Handelman 1991 Spectral Conjecture for every dense unital subring $R \subset \mathbb{R}$, $R \ne \mathbb{Z}$; combining this with Kim–Ormes–Roush (2000) for $R = \mathbb{Z}$ is the paper's external-result synthesis, not duplicated in Lean), Lemmas 2.1–2.3, Proposition 2.4, Lemma 2.5, Proposition 2.6, Theorem 3 (irreducible periodic-$p$), Corollary 3.1 (arbitrary nonnegative matrices), Corollary 3.2 (all-dimension $R_+$-state-splitting and $\mathbb{Z}$ Perron-root-$1$ rigidity), Lemma 4.1, Theorem 2 (explicit eq. (1.1) bound with constants $22$ and $4.2 \times 10^8$, general-$\alpha$ bound for $\alpha \in (0, 1)$, JLL inequality and witness family, and exact universal trace scaling exponent $\nu_*(k) = 1$ for $k \ge 3$), Appendix A renewal contraction Lemmas A.1–A.3, all four Section 5 exact matrix certificates ($D \in \{109, 135, 201, 130\}$ plus $\mathbb{Z}$-impossibility via pure kernel arithmetic), and Section 6 non-unital graded necessity, $2\mathbb{Z}[\sqrt{2}]$ counterexample, and cyclic cokernel submatrix determinant.
- `RegistryChallenge.lean` is statement-side Comparator scaffolding (self-contained Mathlib-only, `233` lines, `module` mode, pure term-mode definitions, zero tactic proof blocks, `7` deliberate `sorry` placeholders) comparing 7 flagship 100%-unconditional main theorems (`theorem_1_boyle_handelman`, `theorem_2_explicit_dimension_bound`, `theorem_2_general_alpha_bound`, `theorem_2_trace_scaling_exponent_eq_one`, `theorem_3_irreducible_periodic`, `corollary_3_1_nonneg`, `corollary_3_2_all_dimensions`) against `RegistrySolution.lean`.

The [guide](WHAT_TO_READ.md) documents every proved result, proof architecture, and how the release was checked.

## How to verify

Install elan, Git, Bash and Python 3 (a full single-threaded `-j1` cold build peaks at ~10 GB RAM and takes ~18 minutes on x86_64 Linux). From this directory run

```sh
bash scripts/check.sh
```

On success the last line reads

```text
PASS Build, source scan and mapped declaration audit.
```

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
