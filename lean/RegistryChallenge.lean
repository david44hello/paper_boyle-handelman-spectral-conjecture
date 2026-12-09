/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

@[expose] public section

namespace BoyleHandelman

/-- A real number belongs to `R_{\ge 0} = R \cap [0, \infty)`. -/
def RNonneg (R : Subring ℝ) (x : ℝ) : Prop :=
  x ∈ R ∧ 0 ≤ x

/-- A real number belongs to `R_+ = R \cap (0, \infty)`. -/
def RPos (R : Subring ℝ) (x : ℝ) : Prop :=
  x ∈ R ∧ 0 < x

/-- A real matrix has all entries in `R_{\ge 0}`. -/
def MatrixOverRNonneg (R : Subring ℝ) {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) : Prop :=
  ∀ i j : Fin D, RNonneg R (A i j)

/-- Characteristic-factor polynomial `p_\Lambda(t) = \prod_{j=1}^k (t - \lambda_j)`. -/
noncomputable def pPoly {k : ℕ} (Λ : Fin k → ℂ) : Polynomial ℂ :=
  ∏ j : Fin k, (Polynomial.X - Polynomial.C (Λ j))

/-- Reciprocal polynomial `q_\Lambda(t) = \prod_{j=1}^k (1 - \lambda_j t)`. -/
noncomputable def qPoly {k : ℕ} (Λ : Fin k → ℂ) : Polynomial ℂ :=
  ∏ j : Fin k, (1 - Polynomial.C (Λ j) * Polynomial.X)

/-- Power sum trace `s_n(\Lambda) = \sum_{j=1}^k \lambda_j^n`. -/
def powerTrace {k : ℕ} (Λ : Fin k → ℂ) (n : ℕ) : ℂ :=
  ∑ j : Fin k, (Λ j) ^ n

/-- `\Lambda` is the nonzero spectrum (counted with algebraic multiplicity) of a real matrix `A`:
all entries of `\Lambda` are nonzero, `k \le D`, and `\det(tI - A) = t^{D - k} p_\Lambda(t)`. -/
def HasNonzeroSpectrum {D k : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) (Λ : Fin k → ℂ) : Prop :=
  (∀ j : Fin k, Λ j ≠ 0) ∧
  k ≤ D ∧
  Matrix.charpoly (A.map Complex.ofReal) = Polynomial.X ^ (D - k) * pPoly Λ

/-- A real matrix `A` is primitive: `D > 0`, `A \ge 0` entrywise, and `A^m > 0` entrywise
for some `m \ge 1`. -/
def IsPrimitive {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) : Prop :=
  0 < D ∧ (∀ i j : Fin D, 0 ≤ A i j) ∧ ∃ m : ℕ, 1 ≤ m ∧ ∀ i j : Fin D, 0 < (A ^ m) i j

/-- A real matrix `A` is irreducible: `D > 0`, `A \ge 0` entrywise, and every ordered pair `(i, j)`
is connected by a positive-weight walk of length `m \ge 1`. -/
def IsIrreducible {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) : Prop :=
  0 < D ∧ (∀ i j : Fin D, 0 ≤ A i j) ∧ ∀ i j : Fin D, ∃ m : ℕ, 1 ≤ m ∧ 0 < (A ^ m) i j

/-- A real matrix `A` is irreducible of period `p \ge 1`: `A` is irreducible and the greatest
common divisor of positive return lengths `{m \ge 1 : (A^m)_{ii} > 0}` equals `p` at every
vertex `i`. -/
def IsIrreducibleOfPeriod {D : ℕ} (p : ℕ) (A : Matrix (Fin D) (Fin D) ℝ) : Prop :=
  1 ≤ p ∧ IsIrreducible A ∧
  ∀ i : Fin D,
    (∀ m : ℕ, 1 ≤ m → 0 < (A ^ m) i i → p ∣ m) ∧
    (∀ d : ℕ, (∀ m : ℕ, 1 ≤ m → 0 < (A ^ m) i i → d ∣ m) → d ∣ p)

/-- Condition (1) (Perron Condition): `\Lambda` contains a unique element of strictly maximal
modulus, which is a positive real number. -/
def SatisfiesPerron {k : ℕ} (Λ : Fin k → ℂ) : Prop :=
  ∃ i₀ : Fin k, ∃ r : ℝ, 0 < r ∧ Λ i₀ = (r : ℂ) ∧ ∀ j : Fin k, j ≠ i₀ → ‖Λ j‖ < r

/-- Condition (2) (Coefficients Condition): `p_\Lambda(t) \in R[t]`. -/
def SatisfiesCoeffs (R : Subring ℝ) {k : ℕ} (Λ : Fin k → ℂ) : Prop :=
  ∀ n : ℕ, ∃ c : ℝ, c ∈ R ∧ (pPoly Λ).coeff n = (c : ℂ)

/-- Condition (3) (Trace Condition for `R \ne \mathbb{Z}`): for all `n, m \ge 1`,
`s_n(\Lambda) \ge 0` (real nonnegative) and `s_n(\Lambda) > 0 \implies s_{nm}(\Lambda) > 0`. -/
def SatisfiesTrace {k : ℕ} (Λ : Fin k → ℂ) : Prop :=
  (∀ n : ℕ, 1 ≤ n → ∃ s : ℝ, 0 ≤ s ∧ powerTrace Λ n = (s : ℂ)) ∧
  (∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
    (∃ s : ℝ, 0 < s ∧ powerTrace Λ n = (s : ℂ)) →
    (∃ s' : ℝ, 0 < s' ∧ powerTrace Λ (n * m) = (s' : ℂ)))

/-- Combined Boyle--Handelman Conditions (1)--(3) for a tuple of nonzero complex numbers. -/
def SatisfiesBH (R : Subring ℝ) {k : ℕ} (Λ : Fin k → ℂ) : Prop :=
  (∀ j : Fin k, Λ j ≠ 0) ∧ SatisfiesPerron Λ ∧ SatisfiesCoeffs R Λ ∧ SatisfiesTrace Λ

/-- Dominant modulus `\lambda_1 = \max_j |\lambda_j|` of `\Lambda`. -/
noncomputable def perronRoot {k : ℕ} (Λ : Fin k → ℂ) : ℝ :=
  sSup (Set.range (fun j : Fin k => ‖Λ j‖))

/-- Secondary spectral radius `\rho = \max_{|\lambda_j| < \lambda_1} |\lambda_j|`. -/
noncomputable def secondaryRadius {k : ℕ} (Λ : Fin k → ℂ) : ℝ :=
  sSup { x : ℝ | ∃ j : Fin k, ‖Λ j‖ < perronRoot Λ ∧ x = ‖Λ j‖ }

/-- Scale-invariant spectral gap `G = 1 - \rho / \lambda_1`. -/
noncomputable def spectralGap {k : ℕ} (Λ : Fin k → ℂ) : ℝ :=
  1 - secondaryRadius Λ / perronRoot Λ

/-- Scale-invariant nonzero-trace floor `M_+(\Lambda) = \inf_{n \ge 2, s_n(\Lambda) > 0} s_n(\Lambda)/\lambda_1^n`. -/
noncomputable def traceFloor {k : ℕ} (Λ : Fin k → ℂ) : ℝ :=
  sInf { x : ℝ | ∃ n : ℕ, 2 ≤ n ∧ 0 < (powerTrace Λ n).re ∧
    x = (powerTrace Λ n).re / (perronRoot Λ) ^ n }

/-- An exponent `\nu \in \mathbb{R}` is a valid universal trace-floor dimension exponent at
tuple size `k` over `R` if for every spectral-gap lower bound `G_0 \in (0, 1)`, there is
`C > 0` such that every valid `k`-tuple `\Lambda` with `G(\Lambda) \ge G_0` admits a primitive
realization over `R_{\ge 0}` of dimension at most `C \cdot M_+(\Lambda)^{-\nu}`. -/
def ValidTraceExponent (R : Subring ℝ) (k : ℕ) (ν : ℝ) : Prop :=
  ∀ G₀ : ℝ, 0 < G₀ → G₀ < 1 →
    ∃ C : ℝ, 0 < C ∧
      ∀ (Λ : Fin k → ℂ),
        SatisfiesBH R Λ → G₀ ≤ spectralGap Λ →
        ∃ D : ℕ, ∃ A : Matrix (Fin D) (Fin D) ℝ,
          MatrixOverRNonneg R A ∧ IsPrimitive A ∧ HasNonzeroSpectrum A Λ ∧
          (D : ℝ) ≤ C * (traceFloor Λ) ^ (-ν)

/-- Conditions (1)--(4) of Theorem 3 for an irreducible period-`p` nonzero spectrum `\Gamma`. -/
def SatisfiesPeriodicBH (R : Subring ℝ) (p : ℕ) {m : ℕ} (Γ : Fin m → ℂ) : Prop :=
  1 ≤ p ∧ 1 ≤ m ∧ (∀ j : Fin m, Γ j ≠ 0) ∧
  ∃ (k : ℕ) (Λ : Fin k → ℂ),
    1 ≤ k ∧ (∀ j : Fin k, Λ j ≠ 0) ∧
    qPoly Γ = (qPoly Λ).comp (Polynomial.X ^ p) ∧
    SatisfiesPerron Λ ∧
    (∀ n : ℕ, ∃ c : ℝ, c ∈ R ∧ (qPoly Λ).coeff n = (c : ℂ)) ∧
    SatisfiesTrace Λ

/-- Partition condition of Corollary 3.1: `\Gamma` partitions as a finite disjoint union
`\Gamma = \bigsqcup_{s=1}^r \Gamma_s` (`r \ge 0`) where each `\Gamma_s` satisfies Conditions
(1)--(4) of Theorem 3 for some period `p_s \ge 1`. -/
def SatisfiesNonnegPartition (R : Subring ℝ) {k : ℕ} (Γ : Fin k → ℂ) : Prop :=
  ∃ (r : ℕ) (m : Fin r → ℕ) (p : Fin r → ℕ) (Γs : (s : Fin r) → Fin (m s) → ℂ)
    (e : (Σ s : Fin r, Fin (m s)) ≃ Fin k),
    (∀ x : Σ s : Fin r, Fin (m s), Γ (e x) = Γs x.1 x.2) ∧
    (∀ s : Fin r, SatisfiesPeriodicBH R (p s) (Γs s))

namespace Registry

/-- Theorem 1 (Boyle--Handelman Spectral Conjecture for all unital subrings `R \ne \mathbb{Z}`):
for any unital subring `R \subset \mathbb{R}` with `R \ne \mathbb{Z}` and any nonempty tuple
`\Lambda = (\lambda_1, \dots, \lambda_k)` (`k \ge 1`) of nonzero complex numbers, `\Lambda` is
the nonzero spectrum (counted with algebraic multiplicity) of a primitive matrix `A` over
`R_{\ge 0}` if and only if `\Lambda` satisfies the Perron, Coefficients, and Trace conditions. -/
theorem theorem_1_boyle_handelman (R : Subring ℝ) (hR : R ≠ ⊥)
    {k : ℕ} (Λ : Fin k → ℂ) (hk : 1 ≤ k) (h_nz : ∀ j : Fin k, Λ j ≠ 0) :
    (∃ (D : ℕ) (A : Matrix (Fin D) (Fin D) ℝ),
      MatrixOverRNonneg R A ∧ IsPrimitive A ∧ HasNonzeroSpectrum A Λ) ↔
    (SatisfiesPerron Λ ∧ SatisfiesCoeffs R Λ ∧ SatisfiesTrace Λ) :=
  sorry

/-- Theorem 2, explicit bound (eq. (1.1)): for any unital subring `R \ne \mathbb{Z}` and any
`k`-tuple `\Lambda` (`k \ge 2`) satisfying Conditions (1)--(3), `\Lambda` is realized by a
primitive matrix `A` over `R_{\ge 0}` of dimension `D \times D` satisfying
`D \le (22 k^2 / (M_+(\Lambda) G^2)) \ln^2(21000 k / G) + 4.2 \times 10^8 (k/G)^{2.56} \ln^2(21000 k / G)`. -/
theorem theorem_2_explicit_dimension_bound (R : Subring ℝ) (hR : R ≠ ⊥)
    {k : ℕ} (Λ : Fin k → ℂ) (hk : 2 ≤ k) (hBH : SatisfiesBH R Λ) :
    ∃ (D : ℕ) (A : Matrix (Fin D) (Fin D) ℝ),
      MatrixOverRNonneg R A ∧ IsPrimitive A ∧ HasNonzeroSpectrum A Λ ∧
      (D : ℝ) ≤
        (22 * (k : ℝ) ^ 2 / (traceFloor Λ * (spectralGap Λ) ^ 2)) *
          (Real.log (21000 * (k : ℝ) / spectralGap Λ)) ^ 2 +
        (4.2e8 : ℝ) * ((k : ℝ) / spectralGap Λ) ^ (2.56 : ℝ) *
          (Real.log (21000 * (k : ℝ) / spectralGap Λ)) ^ 2 :=
  sorry

/-- Theorem 2, general-`\alpha` bound: for every `\alpha \in (0, 1)`, there is a constant
`C_\alpha > 0` (independent of `R`, `k`, and `\Lambda`) such that every valid `k`-tuple `\Lambda`
(`k \ge 2`) over any dense unital subring `R \ne \mathbb{Z}` admits a primitive realization over
`R_{\ge 0}` of dimension at most
`C_\alpha \bigl((k^2 / (M_+(\Lambda) G^2)) \ln^2(k/G) + (k/G)^{2 + 2\alpha/(1-\alpha)} \ln^2(k/G)\bigr)`. -/
theorem theorem_2_general_alpha_bound (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (R : Subring ℝ), R ≠ ⊥ →
      ∀ {k : ℕ} (Λ : Fin k → ℂ), 2 ≤ k → SatisfiesBH R Λ →
        ∃ (D : ℕ) (A : Matrix (Fin D) (Fin D) ℝ),
          MatrixOverRNonneg R A ∧ IsPrimitive A ∧ HasNonzeroSpectrum A Λ ∧
          (D : ℝ) ≤
            C * (((k : ℝ) ^ 2 / (traceFloor Λ * (spectralGap Λ) ^ 2)) *
                (Real.log ((k : ℝ) / spectralGap Λ)) ^ 2 +
              ((k : ℝ) / spectralGap Λ) ^ (2 + 2 * α / (1 - α)) *
                (Real.log ((k : ℝ) / spectralGap Λ)) ^ 2) :=
  sorry

/-- Universal trace scaling exponent `\nu_*(k) = 1`: for every unital subring `R \ne \mathbb{Z}`
and every `k \ge 3`, the infimum of all valid universal trace-floor dimension exponents equals `1`. -/
theorem theorem_2_trace_scaling_exponent_eq_one (R : Subring ℝ) (hR : R ≠ ⊥)
    (k : ℕ) (hk : 3 ≤ k) :
    sInf { ν : ℝ | ValidTraceExponent R k ν } = 1 :=
  sorry

/-- Theorem 3 (Irreducible periodic-`p` nonzero spectra over all unital `R \ne \mathbb{Z}`):
for any unital subring `R \subset \mathbb{R}` with `R \ne \mathbb{Z}`, any integer `p \ge 1`,
and any nonempty tuple `\Gamma` of nonzero complex numbers, `\Gamma` is the nonzero spectrum
of an irreducible matrix `A` of period `p` over `R_{\ge 0}` if and only if `\Gamma` satisfies
Conditions (1)--(4) of Theorem 3. -/
theorem theorem_3_irreducible_periodic (R : Subring ℝ) (hR : R ≠ ⊥)
    (p : ℕ) (hp : 1 ≤ p) {m : ℕ} (Γ : Fin m → ℂ) (hm : 1 ≤ m) (h_nz : ∀ j : Fin m, Γ j ≠ 0) :
    (∃ (D : ℕ) (A : Matrix (Fin D) (Fin D) ℝ),
      MatrixOverRNonneg R A ∧ IsIrreducibleOfPeriod p A ∧ HasNonzeroSpectrum A Γ) ↔
    SatisfiesPeriodicBH R p Γ :=
  sorry

/-- Corollary 3.1 (Arbitrary nonnegative matrices over `R \ne \mathbb{Z}`):
a finite (possibly empty) tuple `\Gamma` of nonzero complex numbers is the nonzero spectrum
of a nonnegative matrix over `R_{\ge 0}` if and only if `\Gamma` partitions as a finite
disjoint union `\Gamma = \bigsqcup_{s=1}^r \Gamma_s` (`r \ge 0`) where each `\Gamma_s`
satisfies Conditions (1)--(4) of Theorem 3 for some period `p_s \ge 1`. -/
theorem corollary_3_1_nonneg (R : Subring ℝ) (hR : R ≠ ⊥)
    {k : ℕ} (Γ : Fin k → ℂ) (h_nz : ∀ j : Fin k, Γ j ≠ 0) :
    (∃ (D : ℕ) (A : Matrix (Fin D) (Fin D) ℝ),
      0 < D ∧ MatrixOverRNonneg R A ∧ HasNonzeroSpectrum A Γ) ↔
    SatisfiesNonnegPartition R Γ :=
  sorry

/-- Corollary 3.2 (All-dimension realization via `R_+`-state-splitting):
over any unital subring `R \ne \mathbb{Z}`, if `\Gamma` is realized by a `d \times d`
primitive (resp. irreducible period-`p`) matrix over `R_{\ge 0}`, then for every `N \ge d`,
`\Gamma` is realized by an `N \times N` primitive (resp. irreducible period-`p`) matrix over
`R_{\ge 0}`. -/
theorem corollary_3_2_all_dimensions (R : Subring ℝ) (hR : R ≠ ⊥)
    {k d : ℕ} (Γ : Fin k → ℂ) (A : Matrix (Fin d) (Fin d) ℝ)
    (hA_R : MatrixOverRNonneg R A) (hA_spec : HasNonzeroSpectrum A Γ) :
    (IsPrimitive A → ∀ N : ℕ, d ≤ N →
      ∃ B : Matrix (Fin N) (Fin N) ℝ,
        MatrixOverRNonneg R B ∧ IsPrimitive B ∧ HasNonzeroSpectrum B Γ) ∧
    (∀ p : ℕ, IsIrreducibleOfPeriod p A → ∀ N : ℕ, d ≤ N →
      ∃ B : Matrix (Fin N) (Fin N) ℝ,
        MatrixOverRNonneg R B ∧ IsIrreducibleOfPeriod p B ∧ HasNonzeroSpectrum B Γ) :=
  sorry

end Registry

end BoyleHandelman
