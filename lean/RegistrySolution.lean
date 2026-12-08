/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import BoyleHandelman.Paper.Statements

public section

namespace BoyleHandelman.Registry

open BoyleHandelman

/-- Theorem 1 (Boyle--Handelman Spectral Conjecture for all unital subrings `R \ne \mathbb{Z}`). -/
theorem theorem_1_boyle_handelman (R : Subring ℝ) (hR : R ≠ ⊥)
    {k : ℕ} (Λ : Fin k → ℂ) (hk : 1 ≤ k) (h_nz : ∀ j : Fin k, Λ j ≠ 0) :
    (∃ (D : ℕ) (A : Matrix (Fin D) (Fin D) ℝ),
      MatrixOverRNonneg R A ∧ IsPrimitive A ∧ HasNonzeroSpectrum A Λ) ↔
    (SatisfiesPerron Λ ∧ SatisfiesCoeffs R Λ ∧ SatisfiesTrace Λ) :=
  BoyleHandelman.Paper.theorem_1_boyle_handelman R hR Λ hk h_nz

/-- Theorem 2, explicit bound (eq. (1.1)). -/
theorem theorem_2_explicit_dimension_bound (R : Subring ℝ) (hR : R ≠ ⊥)
    {k : ℕ} (Λ : Fin k → ℂ) (hk : 2 ≤ k) (hBH : SatisfiesBH R Λ) :
    ∃ (D : ℕ) (A : Matrix (Fin D) (Fin D) ℝ),
      MatrixOverRNonneg R A ∧ IsPrimitive A ∧ HasNonzeroSpectrum A Λ ∧
      (D : ℝ) ≤
        (22 * (k : ℝ) ^ 2 / (traceFloor Λ * (spectralGap Λ) ^ 2)) *
          (Real.log (21000 * (k : ℝ) / spectralGap Λ)) ^ 2 +
        (4.2e8 : ℝ) * ((k : ℝ) / spectralGap Λ) ^ (2.56 : ℝ) *
          (Real.log (21000 * (k : ℝ) / spectralGap Λ)) ^ 2 :=
  BoyleHandelman.Paper.theorem_2_explicit_dimension_bound R hR Λ hk hBH

/-- Theorem 2, general-`\alpha` bound. -/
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
  BoyleHandelman.Paper.theorem_2_general_alpha_bound α hα0 hα1

/-- Universal trace scaling exponent `\nu_*(k) = 1`. -/
theorem theorem_2_trace_scaling_exponent_eq_one (R : Subring ℝ) (hR : R ≠ ⊥)
    (k : ℕ) (hk : 3 ≤ k) :
    sInf { ν : ℝ | ValidTraceExponent R k ν } = 1 :=
  BoyleHandelman.Paper.theorem_2_trace_scaling_exponent_eq_one R hR k hk

/-- Theorem 3 (Irreducible periodic-`p` nonzero spectra over all unital `R \ne \mathbb{Z}`). -/
theorem theorem_3_irreducible_periodic (R : Subring ℝ) (hR : R ≠ ⊥)
    (p : ℕ) (hp : 1 ≤ p) {m : ℕ} (Γ : Fin m → ℂ) (hm : 1 ≤ m) (h_nz : ∀ j : Fin m, Γ j ≠ 0) :
    (∃ (D : ℕ) (A : Matrix (Fin D) (Fin D) ℝ),
      MatrixOverRNonneg R A ∧ IsIrreducibleOfPeriod p A ∧ HasNonzeroSpectrum A Γ) ↔
    SatisfiesPeriodicBH R p Γ :=
  BoyleHandelman.Paper.theorem_3_irreducible_periodic R hR p hp Γ hm h_nz

/-- Corollary 3.1 (Arbitrary nonnegative matrices over `R \ne \mathbb{Z}`). -/
theorem corollary_3_1_nonneg (R : Subring ℝ) (hR : R ≠ ⊥)
    {k : ℕ} (Γ : Fin k → ℂ) (h_nz : ∀ j : Fin k, Γ j ≠ 0) :
    (∃ (D : ℕ) (A : Matrix (Fin D) (Fin D) ℝ),
      0 < D ∧ MatrixOverRNonneg R A ∧ HasNonzeroSpectrum A Γ) ↔
    SatisfiesNonnegPartition R Γ :=
  BoyleHandelman.Paper.corollary_3_1_nonneg R hR Γ h_nz

/-- Corollary 3.2 (All-dimension realization via `R_+`-state-splitting). -/
theorem corollary_3_2_all_dimensions (R : Subring ℝ) (hR : R ≠ ⊥)
    {k d : ℕ} (Γ : Fin k → ℂ) (A : Matrix (Fin d) (Fin d) ℝ)
    (hA_R : MatrixOverRNonneg R A) (hA_spec : HasNonzeroSpectrum A Γ) :
    (IsPrimitive A → ∀ N : ℕ, d ≤ N →
      ∃ B : Matrix (Fin N) (Fin N) ℝ,
        MatrixOverRNonneg R B ∧ IsPrimitive B ∧ HasNonzeroSpectrum B Γ) ∧
    (∀ p : ℕ, IsIrreducibleOfPeriod p A → ∀ N : ℕ, d ≤ N →
      ∃ B : Matrix (Fin N) (Fin N) ℝ,
        MatrixOverRNonneg R B ∧ IsIrreducibleOfPeriod p B ∧ HasNonzeroSpectrum B Γ) :=
  BoyleHandelman.Paper.corollary_3_2_all_dimensions R hR Γ A hA_R hA_spec

end BoyleHandelman.Registry
