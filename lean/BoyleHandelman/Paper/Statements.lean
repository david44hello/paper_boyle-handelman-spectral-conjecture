/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import BoyleHandelman.Defs.Basic
public import BoyleHandelman.Defs.Construction
import BoyleHandelman.Proofs.DenseRing
import BoyleHandelman.Proofs.CyclePeeling
import BoyleHandelman.Proofs.Bidiag
import BoyleHandelman.Proofs.Subdivision
import BoyleHandelman.Proofs.PerronFrobenius
import BoyleHandelman.Proofs.PeriodicAndNonneg
import BoyleHandelman.Proofs.DickmanPositivity
import BoyleHandelman.Proofs.ZeroSub
import BoyleHandelman.Proofs.RenewalContraction
import BoyleHandelman.Proofs.RenewalRate
import BoyleHandelman.Proofs.JLL
import BoyleHandelman.Proofs.Examples
import BoyleHandelman.Proofs.SizeBound

public section

namespace BoyleHandelman.Paper

open BoyleHandelman

/-- Section 1 equivalence: for a tuple `\Lambda` of complex numbers and a unital subring
`R \subset \mathbb{R}`, `p_\Lambda(t) \in R[t]` holds if and only if
`q_\Lambda(t) \in 1 + t R[t]`. -/
theorem section_1_coeffs_equiv_qPoly (R : Subring ℝ) {k : ℕ} (Λ : Fin k → ℂ) :
    SatisfiesCoeffs R Λ ↔
      ((qPoly Λ).coeff 0 = 1 ∧ ∀ n : ℕ, ∃ c : ℝ, c ∈ R ∧ (qPoly Λ).coeff n = (c : ℂ)) :=
  BoyleHandelman.Proofs.section_1_coeffs_equiv_qPoly_proved R Λ

/-- Section 1 & Fig. 1(b) small-tuple realization (`k \in \{1, 2\}`):
over any unital subring `R \ne \mathbb{Z}`, every valid `1`-tuple admits a `1 \times 1`
primitive realization over `R_{\ge 0}`, and every valid `2`-tuple satisfies
`G(\Lambda) < M_+(\Lambda)` and admits a `2 \times 2` primitive realization over `R_{\ge 0}`. -/
theorem section_1_small_k_realization (R : Subring ℝ) (hR : R ≠ ⊥) :
    (∀ (Λ : Fin 1 → ℂ), SatisfiesBH R Λ →
      ∃ A : Matrix (Fin 1) (Fin 1) ℝ,
        MatrixOverRNonneg R A ∧ IsPrimitive A ∧ HasNonzeroSpectrum A Λ) ∧
    (∀ (Λ : Fin 2 → ℂ), SatisfiesBH R Λ →
      spectralGap Λ < traceFloor Λ ∧
      ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
        MatrixOverRNonneg R A ∧ IsPrimitive A ∧ HasNonzeroSpectrum A Λ) :=
  BoyleHandelman.Proofs.section_1_small_k_realization_proved R hR

/-- Section 1 positivity of spectral gap and trace floor: for `k \ge 2` and `\Lambda`
satisfying Conditions (1)--(3), we have `0 < G(\Lambda) < 1` and `0 < M_+(\Lambda)`. -/
theorem section_1_trace_floor_pos (R : Subring ℝ) {k : ℕ} (Λ : Fin k → ℂ)
    (hk : 2 ≤ k) (hBH : SatisfiesBH R Λ) :
    0 < spectralGap Λ ∧ spectralGap Λ < 1 ∧ 0 < traceFloor Λ :=
  BoyleHandelman.Proofs.section_1_trace_floor_pos_proved R Λ hk hBH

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
  ⟨fun ⟨_, A, hAR, hAprim, hAspec⟩ =>
      BoyleHandelman.Proofs.theorem_1_necessity R A Λ hAR hAprim hAspec,
   fun ⟨hP, hC, hT⟩ =>
      BoyleHandelman.Proofs.theorem_1_sufficiency_of_prop24
        (fun R' _ Λ' hk' hBH' qR' hq' N' hN' hc1' hc2' hc3' r' ks' ws' F₀' hks' hws' hmul' h0' hvan' hR' htr' =>
          BoyleHandelman.Proofs.proposition_2_4_positivity_proved R' Λ' hk' hBH' qR' hq' N' hN'
            hc1' hc2' hc3' r' ks' ws' F₀' hks' hws' hmul' h0' hvan' hR' htr')
        R hR Λ hk h_nz hP hC hT⟩

/-- Lemma 2.1 (Density of `R_+`): for every unital subring `R \subset \mathbb{R}` with
`R \ne \mathbb{Z}`, `R_+ = R \cap (0, \infty)` is dense in `(0, \infty)`. -/
theorem lemma_2_1_dense (R : Subring ℝ) (hR : R ≠ ⊥) :
    ∀ a b : ℝ, 0 < a → a < b → ∃ x : ℝ, RPos R x ∧ a < x ∧ x < b :=
  BoyleHandelman.Proofs.lemma_2_1_dense_proved R hR

/-- Lemma 2.2 (Exact division-free `R_+`-cycle peeling with exponential tail control):
given `R \ne \mathbb{Z}`, `k \ge 2`, `\Lambda` satisfying Conditions (1)--(3), and `N \ge 1`,
there exists a finite product `P(t) = \prod_{j=1}^r (1 - w_j t^{k_j})` with
`k_j \in S \cap \{1, \dots, N\}` and `w_j \in R_+ \cap (0, (\rho/2)^{k_j}]` such that
(1) `F_0(t) = q_\Lambda(t) / P(t) \in 1 + t^{N+1} R[[t]]` and
(2) `0 \le \operatorname{tr}_m(P) \le \rho^m / 4` for all `m \ge N + 1`. -/
theorem lemma_2_2_cycle_peeling (R : Subring ℝ) (hR : R ≠ ⊥)
    {k : ℕ} (Λ : Fin k → ℂ) (hk : 2 ≤ k) (hBH : SatisfiesBH R Λ)
    (qR : Polynomial ℝ) (hq : qR.map Complex.ofRealHom = qPoly Λ)
    (N : ℕ) (hN : 1 ≤ N) :
    ∃ (r : ℕ) (ks : Fin r → ℕ) (ws : Fin r → ℝ) (F₀ : PowerSeries ℝ),
      (∀ j : Fin r, 1 ≤ ks j ∧ ks j ≤ N ∧ 0 < (powerTrace Λ (ks j)).re) ∧
      (∀ j : Fin r, RPos R (ws j) ∧ ws j ≤ (secondaryRadius Λ / 2) ^ (ks j)) ∧
      F₀ * (cyclePoly ks ws : PowerSeries ℝ) = (qR : PowerSeries ℝ) ∧
      PowerSeries.coeff 0 F₀ = 1 ∧
      (∀ n : ℕ, 1 ≤ n → n ≤ N → PowerSeries.coeff n F₀ = 0) ∧
      (∀ n : ℕ, PowerSeries.coeff n F₀ ∈ R) ∧
      (∀ m : ℕ, N + 1 ≤ m →
        0 ≤ cyclePowerTrace ks ws m ∧
        cyclePowerTrace ks ws m ≤ (secondaryRadius Λ) ^ m / 4) :=
  BoyleHandelman.Proofs.lemma_2_2_cycle_peeling_proved R hR Λ hk hBH qR hq N hN

/-- Lemma 2.3 (Dickman--de Bruijn positivity, error factorization, and `O(1)` MVT bound):
(1) `\Phi_N(u) = (1 - u) e^{H_N(u)} = 1 - \sum_{m \ge N+1} \tilde{b}_m u^m` has
`\gamma_0 = \dots = \gamma_N = 1`, `\gamma_m` strictly decreasing for `m \ge N`,
`\tilde{b}_m = \gamma_{m-1-N}/m > 0` for `m \ge N+1`, `\tilde{b}_m = 1/m` for
`N+1 \le m \le 2N+1`, and `\gamma_{2N-1} > 1 - \ln 2 > 0.3068`;
(2) for any peeling output `(P, F_0)` from Lemma 2.2, `F_0(u/\lambda_1) = \Phi_N(u)(1 + H(u))`
with `H(u) = O(u^{N+1})` and `\|H\|_\sigma \le 2\delta_N` whenever `\delta_N \le \ln 2`;
(3) for every `\omega \in (1, e^{2/N})`, `1 + \sum_{m \ge N+1} \tilde{b}_m \omega^m =
2 + (\omega - 1) e^{H_N(\omega)} \le C_1`. -/
theorem lemma_2_3_dickman (N : ℕ) (hN : 1 ≤ N) :
    ((∀ m : ℕ, m ≤ N → dickmanGamma N m = 1) ∧
     (∀ m : ℕ, N ≤ m → dickmanGamma N (m + 1) < dickmanGamma N m) ∧
     PowerSeries.coeff 0 (dickmanPhi N) = 1 ∧
     (∀ m : ℕ, 1 ≤ m → m ≤ N → PowerSeries.coeff m (dickmanPhi N) = 0) ∧
     (∀ m : ℕ, N + 1 ≤ m →
       dickmanB N m = dickmanGamma N (m - 1 - N) / (m : ℝ) ∧ 0 < dickmanB N m) ∧
     (∀ m : ℕ, N + 1 ≤ m → m ≤ 2 * N + 1 → dickmanB N m = 1 / (m : ℝ)) ∧
     1 - Real.log 2 < dickmanGamma N (2 * N - 1) ∧
     (0.3068 : ℝ) < 1 - Real.log 2) ∧
    (∀ (R : Subring ℝ) {k : ℕ} (Λ : Fin k → ℂ),
      2 ≤ k → SatisfiesBH R Λ →
      ∀ (qR : Polynomial ℝ), qR.map Complex.ofRealHom = qPoly Λ →
      ∀ (r : ℕ) (ks : Fin r → ℕ) (ws : Fin r → ℝ) (F₀ : PowerSeries ℝ),
      (∀ j : Fin r, 1 ≤ ks j ∧ ks j ≤ N ∧ 0 < (powerTrace Λ (ks j)).re) →
      (∀ j : Fin r, RPos R (ws j) ∧ ws j ≤ (secondaryRadius Λ / 2) ^ (ks j)) →
      F₀ * (cyclePoly ks ws : PowerSeries ℝ) = (qR : PowerSeries ℝ) →
      PowerSeries.coeff 0 F₀ = 1 →
      (∀ n : ℕ, 1 ≤ n → n ≤ N → PowerSeries.coeff n F₀ = 0) →
      (∀ m : ℕ, N + 1 ≤ m →
        0 ≤ cyclePowerTrace ks ws m ∧
        cyclePowerTrace ks ws m ≤ (secondaryRadius Λ) ^ m / 4) →
      let lam₁ := perronRoot Λ
      let σ := Real.sqrt (secondaryRadius Λ / lam₁)
      let δN := (k : ℝ) * σ ^ (N + 1) / (((N + 1 : ℕ) : ℝ) * (1 - σ))
      ∃ H : PowerSeries ℝ,
        (∀ s : ℕ, s ≤ N → PowerSeries.coeff s H = 0) ∧
        scaleSeries lam₁⁻¹ F₀ = dickmanPhi N * (1 + H) ∧
        (δN ≤ Real.log 2 →
          Summable (fun s : ℕ => |PowerSeries.coeff s H| * σ⁻¹ ^ s) ∧
          weightedL1Norm H σ ≤ 2 * δN)) ∧
    (∀ ω : ℝ, 1 < ω → ω < Real.exp (2 / (N : ℝ)) →
      Summable (fun m : ℕ => dickmanB N m * ω ^ m) ∧
      1 + ∑' m : ℕ, dickmanB N m * ω ^ m =
        2 + (ω - 1) * Real.exp ((harmonicPoly N).eval ω) ∧
      2 + (ω - 1) * Real.exp ((harmonicPoly N).eval ω) ≤ dickmanC1) :=
  BoyleHandelman.Proofs.lemma_2_3_dickman_proved N hN

/-- Proposition 2.4 (Convex-combination `\ell^1(\mu^{-n})` positivity):
for `N \ge 10` satisfying the three threshold conditions (i)--(iii) and `(P, F_0)` from Lemma 2.2,
we have `b_m \in R_+` for all `m \in [N+1, 2N]`; and for any `d_0(t) = \sum_{m=N+1}^{2N} d_{0,m} t^m`
with `d_{0,m} \in R_+ \cap (\frac{2}{5} b_m, \frac{1}{2} b_m)`:
(1) `\gcd(N+1, N+2) = 1` and `1 - d_0(t) = 0` has a unique minimum-modulus root `t_0 = 1/\mu`
(simple, positive real) with `\rho < \sigma\lambda_1 < e^{-2/N}\lambda_1 < \mu < \lambda_1`,
`q(1/\mu) < 0`, and `w_j < \mu^{k_j}`;
(2) `q(t) / (P(t)(1 - d_0(t))) = 1 - \sum_{n=1}^\infty \alpha_n t^n` has
`\alpha_1 = \dots = \alpha_N = 0` and `\alpha_n \in R_+` for every `n \ge N + 1`. -/
theorem proposition_2_4_positivity (R : Subring ℝ)
    {k : ℕ} (Λ : Fin k → ℂ) (hk : 2 ≤ k) (hBH : SatisfiesBH R Λ)
    (qR : Polynomial ℝ) (hq : qR.map Complex.ofRealHom = qPoly Λ)
    (N : ℕ) (hN : 10 ≤ N)
    (h_cond1 : Real.sqrt (secondaryRadius Λ / perronRoot Λ) < Real.exp (-(2 : ℝ) / (N : ℝ)))
    (h_cond2 : (k : ℝ) * (Real.sqrt (secondaryRadius Λ / perronRoot Λ)) ^ (N + 1) /
        (((N + 1 : ℕ) : ℝ) * (1 - Real.sqrt (secondaryRadius Λ / perronRoot Λ))) ≤
        min (Real.log 2) (1 / (400 * (N : ℝ))))
    (h_cond3 : 2 * dickmanC1 *
        ((k : ℝ) * (Real.sqrt (secondaryRadius Λ / perronRoot Λ)) ^ (N + 1) /
          (((N + 1 : ℕ) : ℝ) * (1 - Real.sqrt (secondaryRadius Λ / perronRoot Λ)))) <
        1 / (24 * (N : ℝ)))
    (r : ℕ) (ks : Fin r → ℕ) (ws : Fin r → ℝ) (F₀ : PowerSeries ℝ)
    (hks : ∀ j : Fin r, 1 ≤ ks j ∧ ks j ≤ N ∧ 0 < (powerTrace Λ (ks j)).re)
    (hws : ∀ j : Fin r, RPos R (ws j) ∧ ws j ≤ (secondaryRadius Λ / 2) ^ (ks j))
    (hF₀_mul : F₀ * (cyclePoly ks ws : PowerSeries ℝ) = (qR : PowerSeries ℝ))
    (hF₀_0 : PowerSeries.coeff 0 F₀ = 1)
    (hF₀_van : ∀ n : ℕ, 1 ≤ n → n ≤ N → PowerSeries.coeff n F₀ = 0)
    (hF₀_R : ∀ n : ℕ, PowerSeries.coeff n F₀ ∈ R)
    (h_tr : ∀ m : ℕ, N + 1 ≤ m →
      0 ≤ cyclePowerTrace ks ws m ∧
      cyclePowerTrace ks ws m ≤ (secondaryRadius Λ) ^ m / 4) :
    (∀ m : ℕ, N + 1 ≤ m → m ≤ 2 * N → RPos R (-PowerSeries.coeff m F₀)) ∧
    (∀ d0c : ℕ → ℝ,
      (∀ m : ℕ, m < N + 1 ∨ 2 * N < m → d0c m = 0) →
      (∀ m : ℕ, N + 1 ≤ m → m ≤ 2 * N →
        RPos R (d0c m) ∧
        (2 / 5 : ℝ) * (-PowerSeries.coeff m F₀) < d0c m ∧
        d0c m < (1 / 2 : ℝ) * (-PowerSeries.coeff m F₀)) →
      let d0 : Polynomial ℝ := ∑ m ∈ Finset.Icc (N + 1) (2 * N),
        Polynomial.C (d0c m) * Polynomial.X ^ m
      Nat.gcd (N + 1) (N + 2) = 1 ∧
      (∃ μ : ℝ,
        secondaryRadius Λ < Real.sqrt (secondaryRadius Λ / perronRoot Λ) * perronRoot Λ ∧
        Real.sqrt (secondaryRadius Λ / perronRoot Λ) * perronRoot Λ <
          Real.exp (-(2 : ℝ) / (N : ℝ)) * perronRoot Λ ∧
        Real.exp (-(2 : ℝ) / (N : ℝ)) * perronRoot Λ < μ ∧
        μ < perronRoot Λ ∧
        d0.eval μ⁻¹ = 1 ∧
        (Polynomial.derivative d0).eval μ⁻¹ ≠ 0 ∧
        (∀ z : ℂ, (1 - d0.map Complex.ofRealHom).eval z = 0 → z ≠ (μ⁻¹ : ℂ) → μ⁻¹ < ‖z‖) ∧
        qR.eval μ⁻¹ < 0 ∧
        (∀ j : Fin r, ws j < μ ^ (ks j))) ∧
      (∃ Gser : PowerSeries ℝ,
        Gser * (cyclePoly ks ws : PowerSeries ℝ) * ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ) =
          (qR : PowerSeries ℝ) ∧
        PowerSeries.coeff 0 Gser = 1 ∧
        (∀ n : ℕ, 1 ≤ n → n ≤ N → PowerSeries.coeff n Gser = 0) ∧
        (∀ n : ℕ, N + 1 ≤ n → RPos R (-PowerSeries.coeff n Gser)))) :=
  BoyleHandelman.Proofs.proposition_2_4_positivity_proved R Λ hk hBH qR hq N hN h_cond1 h_cond2
    h_cond3 r ks ws F₀ hks hws hF₀_mul hF₀_0 hF₀_van hF₀_R h_tr

/-- Lemma 2.5 (Explicit `(R + 2) \times (R + 2)` upper-bidiagonal realization matrix):
under the hypotheses of Lemma 2.5, for all sufficiently large `L \ge \max(2, \deg q + 1)`,
there exist polynomials `a(t)`, `v_j(t)` (exact degree `k_j - 1`, all coefficients in `R_+`),
and `v_0(t)` (exact degree `d_* - 1`, all coefficients in `R_+`) such that the explicit
`(R + 2) \times (R + 2)` matrix `I - B(t)` satisfies `B(t) \in t M_{R+2}(R_{\ge 0}[t])`
and `\det(I - B(t)) = q(t)` identically. -/
theorem lemma_2_5_bidiag (R : Subring ℝ)
    (q : Polynomial ℝ) (hq0 : q.coeff 0 = 1) (hqR : ∀ n : ℕ, q.coeff n ∈ R)
    (r : ℕ) (ks : Fin r → ℕ) (ws : Fin r → ℝ)
    (hks : ∀ j : Fin r, 1 ≤ ks j) (hws : ∀ j : Fin r, RPos R (ws j))
    (dStar : ℕ) (hdStar : 2 ≤ dStar) (d0 : Polynomial ℝ)
    (hd0_0 : d0.coeff 0 = 0) (hd0_deg : d0.natDegree = dStar)
    (hd0_R : ∀ m : ℕ, RNonneg R (d0.coeff m))
    (hd0_top : 0 < d0.coeff dStar)
    (μ : ℝ) (hμ_pos : 0 < μ) (hd0_root : d0.eval μ⁻¹ = 1)
    (hd0_simple : (Polynomial.derivative d0).eval μ⁻¹ ≠ 0)
    (hd0_uniq : ∀ z : ℂ, (1 - d0.map Complex.ofRealHom).eval z = 0 → z ≠ (μ⁻¹ : ℂ) → μ⁻¹ < ‖z‖)
    (hq_neg : q.eval μ⁻¹ < 0)
    (hws_lt : ∀ j : Fin r, ws j < μ ^ (ks j))
    (F : PowerSeries ℝ)
    (hF_mul : F * (cyclePoly ks ws : PowerSeries ℝ) * ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ) =
      (q : PowerSeries ℝ))
    (hF_0 : PowerSeries.coeff 0 F = 1)
    (hF_nonneg : ∀ n : ℕ, 1 ≤ n → RNonneg R (-PowerSeries.coeff n F)) :
    ∃ L₀ : ℕ, max 2 (q.natDegree + 1) ≤ L₀ ∧
      ∀ L : ℕ, L₀ ≤ L →
        let a : Polynomial ℝ :=
          ∑ n ∈ Finset.Icc 1 (L - 1), Polynomial.C (-PowerSeries.coeff n F) * Polynomial.X ^ n
        ∃ (vs : Fin r → Polynomial ℝ) (v0 : Polynomial ℝ),
          0 < -PowerSeries.coeff (L - 1) F ∧
          (∀ j : Fin r, (vs j).natDegree = ks j - 1 ∧
            (∀ m : ℕ, m < ks j → RPos R ((vs j).coeff m)) ∧
            (∀ m : ℕ, ks j ≤ m → (vs j).coeff m = 0)) ∧
          v0.natDegree = dStar - 1 ∧
          (∀ m : ℕ, m < dStar → RPos R (v0.coeff m)) ∧
          (∀ m : ℕ, dStar ≤ m → v0.coeff m = 0) ∧
          (∀ i j : Fin (r + 2),
            (bidiagB L ks ws a vs v0 d0 i j).coeff 0 = 0 ∧
            ∀ m : ℕ, RNonneg R ((bidiagB L ks ws a vs v0 d0 i j).coeff m)) ∧
          (bidiagIB L ks ws a vs v0 d0).det = q :=
  BoyleHandelman.Proofs.lemma_2_5_bidiag_proved R q hq0 hqR r ks ws hks hws dStar hdStar d0
    hd0_0 hd0_deg hd0_R hd0_top μ hμ_pos hd0_root hd0_simple hd0_uniq hq_neg hws_lt F
    hF_mul hF_0 hF_nonneg

/-- Proposition 2.6 (Linear-size shared companion-chain subdivision):
any upper-bidiagonal polynomial matrix `I - B(t)` of the form in Lemma 2.5 with `k_j \le d_*`,
`d_{0, d_*} > 0`, `\gcd\{d : d_{0, d} > 0\} = 1`, `v_{0, 0} > 0`, and maximal column-0 edge
positive subdivides into a primitive matrix `A` over `R_{\ge 0}` of exact dimension
`D = S_R + L + M_0 + d_* - 2` satisfying:
(i) `\det(I - tA) = \det(I - B(t)) = q(t)`;
(ii) `I - tA` is `GL(R[t])`-equivalent to `(I - B(t)) \oplus I_{D - R - 2}`;
(iii) every length-1 self-loop `w_j t` (`k_j = 1`) remains an untouched diagonal entry `A_{j+1, j+1} = w_j`. -/
theorem proposition_2_6_subdiv (R : Subring ℝ)
    (q : Polynomial ℝ) (r : ℕ) (L : ℕ) (hL : max 2 (q.natDegree + 1) ≤ L)
    (ks : Fin r → ℕ) (ws : Fin r → ℝ) (dStar : ℕ) (hdStar : 2 ≤ dStar)
    (hks_pos : ∀ j : Fin r, 1 ≤ ks j) (hks_le : ∀ j : Fin r, ks j ≤ dStar)
    (hws : ∀ j : Fin r, RPos R (ws j))
    (a : Polynomial ℝ) (vs : Fin r → Polynomial ℝ) (v0 d0 : Polynomial ℝ)
    (ha_0 : a.coeff 0 = 0) (ha_deg : ∀ m : ℕ, L ≤ m → a.coeff m = 0)
    (ha_R : ∀ m : ℕ, RNonneg R (a.coeff m))
    (hvs_deg : ∀ j : Fin r, ∀ m : ℕ, ks j ≤ m → (vs j).coeff m = 0)
    (hvs_R : ∀ j : Fin r, ∀ m : ℕ, RNonneg R ((vs j).coeff m))
    (hv0_deg : ∀ m : ℕ, dStar ≤ m → v0.coeff m = 0)
    (hv0_R : ∀ m : ℕ, RNonneg R (v0.coeff m))
    (hv0_0 : 0 < v0.coeff 0)
    (hd0_0 : d0.coeff 0 = 0) (hd0_deg : ∀ m : ℕ, dStar < m → d0.coeff m = 0)
    (hd0_R : ∀ m : ℕ, RNonneg R (d0.coeff m))
    (hd0_top : 0 < d0.coeff dStar)
    (hd0_prim : ∀ g : ℕ, (∀ d : ℕ, 0 < d0.coeff d → g ∣ d) → g ∣ 1)
    (h_max_edge : (max (L - 1) dStar = L - 1 ∧ 0 < a.coeff (L - 1)) ∨
                  (max (L - 1) dStar = dStar ∧ 0 < v0.coeff (dStar - 1)))
    (hdet : (bidiagIB L ks ws a vs v0 d0).det = q) :
    let SR : ℕ := ∑ j : Fin r, ks j
    let M0 : ℕ := max (L - 1) dStar
    let D : ℕ := SR + L + M0 + dStar - 2
    ∃ A : Matrix (Fin D) (Fin D) ℝ,
      MatrixOverRNonneg R A ∧
      IsPrimitive A ∧
      (charMatRecip A).det = q ∧
      (∃ (A_R : Matrix (Fin D) (Fin D) (Polynomial R))
         (IB_R : Matrix (Fin (r + 2)) (Fin (r + 2)) (Polynomial R))
         (hD : (r + 2) + (D - (r + 2)) = D),
        (∀ i j, (A_R i j).map R.subtype = charMatRecip A i j) ∧
        (∀ i j, (IB_R i j).map R.subtype = bidiagIB L ks ws a vs v0 d0 i j) ∧
        IsGLEquiv R
          (A_R.reindex (finCongr hD.symm) (finCongr hD.symm))
          (padWithId (D - (r + 2)) IB_R)) ∧
      (∀ j : Fin r, ks j = 1 →
        ∀ hidx : j.val + 1 < D, A ⟨j.val + 1, hidx⟩ ⟨j.val + 1, hidx⟩ = ws j) :=
  BoyleHandelman.Proofs.proposition_2_6_subdiv_proved R q r L hL ks ws dStar hdStar
    hks_pos hks_le hws a vs v0 d0 ha_0 ha_deg ha_R hvs_deg hvs_R hv0_deg hv0_R hv0_0
    hd0_0 hd0_deg hd0_R hd0_top hd0_prim h_max_edge hdet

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
  BoyleHandelman.Proofs.theorem_3_irreducible_periodic_proved R hR p hp Γ hm h_nz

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
  BoyleHandelman.Proofs.corollary_3_1_nonneg_proved R hR Γ h_nz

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
  BoyleHandelman.Proofs.corollary_3_2_all_dimensions_proved R hR Γ A hA_R hA_spec

/-- Corollary 3.2 parenthetical rigidity over `\mathbb{Z}`: for an integer nonnegative matrix `A`
with Perron root `1`, primitivity forces `d = 1` and irreducibility of period `p` forces `d = p`. -/
theorem corollary_3_2_int_perron_one_rigidity {d k : ℕ} (Γ : Fin k → ℂ)
    (A : Matrix (Fin d) (Fin d) ℝ)
    (hA_Z : MatrixOverRNonneg (⊥ : Subring ℝ) A)
    (hA_spec : HasNonzeroSpectrum A Γ)
    (h_perron_one : perronRoot Γ = 1) :
    (IsPrimitive A → d = 1) ∧
    (∀ p : ℕ, IsIrreducibleOfPeriod p A → d = p) :=
  BoyleHandelman.Proofs.corollary_3_2_int_perron_one_rigidity_proved Γ A hA_Z hA_spec h_perron_one

/-- Lemma 4.1 (Zero-subtraction coefficient identities for Lemma 2.5):
for the peeling remainders `R_r(t)`, polynomials `v_r(t)`, and `v_0(t) = (1 - d_0(t)) R_R(t)`
of Lemma 2.5 with `\deg d_0 \le 2N` supported on `[N+1, 2N]`:
(1) `[t^m] R_r(t) = [t^{L + S_r + m}](P_r(t) A(t))` for every `0 \le r \le R`, `m \ge 0`;
(2) whenever `L > \max(2N, \deg q - S_R)`, `[t^m] v_0(t) = 0` for `m \ge 2N` and
`[t^m] v_0(t) = \sum_{j = \max(m+1, N+1)}^{2N} d_{0, j} [t^{L + S_R + m - j}](P(t) A(t))`
for `0 \le m \le 2N - 1`. -/
theorem lemma_4_1_zerosub
    (q : Polynomial ℝ) (N R L : ℕ) (hN : 1 ≤ N)
    (ks : Fin R → ℕ) (ws : Fin R → ℝ)
    (d0 : Polynomial ℝ)
    (hd0_supp : ∀ j : ℕ, j < N + 1 ∨ 2 * N < j → d0.coeff j = 0)
    (Aser : PowerSeries ℝ)
    (hAser_0 : PowerSeries.coeff 0 Aser = 0)
    (hAser_eq : (1 - Aser) * (cyclePoly ks ws : PowerSeries ℝ) *
        ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ) = (q : PowerSeries ℝ)) :
    let prefS : (r : ℕ) → ℕ := fun r =>
      ∑ j : Fin R, if j.val < r then ks j else 0
    let Rser : ℕ → PowerSeries ℝ := fun r =>
      PowerSeries.mk fun m =>
        PowerSeries.coeff (L + prefS r + m)
          ((∏ j : Fin R, if j.val < r then
              (1 - Polynomial.C (ws j) * Polynomial.X ^ (ks j)) else 1 : Polynomial ℝ) * Aser)
    (∀ (j : Fin R),
      let v_j : Polynomial ℝ :=
        ∑ m ∈ Finset.range (ks j), Polynomial.C (PowerSeries.coeff m (Rser j.val)) * Polynomial.X ^ m
      ((1 - Polynomial.C (ws j) * Polynomial.X ^ (ks j) : Polynomial ℝ) : PowerSeries ℝ) *
        Rser j.val = (v_j : PowerSeries ℝ) + PowerSeries.X ^ (ks j) * Rser (j.val + 1)) ∧
    (∀ m : ℕ, PowerSeries.coeff m (Rser 0) = PowerSeries.coeff (L + m) Aser) ∧
    (max (2 * N) (q.natDegree - prefS R) < L →
      let v0ser : PowerSeries ℝ := ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ) * Rser R
      (∀ m : ℕ, 2 * N ≤ m → PowerSeries.coeff m v0ser = 0) ∧
      (∀ m : ℕ, m < 2 * N →
        PowerSeries.coeff m v0ser =
          ∑ j ∈ Finset.Icc (max (m + 1) (N + 1)) (2 * N),
            d0.coeff j * PowerSeries.coeff (L + prefS R + m - j)
              ((cyclePoly ks ws : PowerSeries ℝ) * Aser))) :=
  BoyleHandelman.Proofs.lemma_4_1_zerosub_proved q N R L hN ks ws d0 hd0_supp Aser hAser_0
    hAser_eq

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
  BoyleHandelman.Proofs.theorem_2_explicit_dimension_bound_of
    BoyleHandelman.Proofs.proposition_2_6_subdiv_proved R hR Λ hk hBH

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
  BoyleHandelman.Proofs.theorem_2_general_alpha_bound_of
    BoyleHandelman.Proofs.proposition_2_6_subdiv_proved α hα0 hα1

/-- Section 1 JLL inequality and witness family:
(1) for every nonnegative `D \times D` real matrix `A`, `(\operatorname{tr} A)^2 \le D \operatorname{tr}(A^2)`;
(2) for every unital subring `R \ne \mathbb{Z}`, every `k \ge 3`, and every `\varepsilon \in (0, 1/4)`,
there exists a valid `k`-tuple `\Lambda` over `R` with spectral gap `G(\Lambda) \ge 1/4`,
trace floor `0 < M_+(\Lambda) \le 2\varepsilon`, and every nonnegative real realization of `\Lambda`
has dimension `D \ge M_+(\Lambda)^{-1}`. -/
theorem jll_inequality_and_witness :
    (∀ {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ),
      (∀ i j, 0 ≤ A i j) → (Matrix.trace A) ^ 2 ≤ (D : ℝ) * Matrix.trace (A ^ 2)) ∧
    (∀ (R : Subring ℝ), R ≠ ⊥ → ∀ k : ℕ, 3 ≤ k → ∀ ε : ℝ, 0 < ε → ε < 1 / 4 →
      ∃ Λ : Fin k → ℂ,
        SatisfiesBH R Λ ∧
        (1 / 4 : ℝ) ≤ spectralGap Λ ∧
        0 < traceFloor Λ ∧ traceFloor Λ ≤ 2 * ε ∧
        ∀ (D : ℕ) (A : Matrix (Fin D) (Fin D) ℝ),
          (∀ i j, 0 ≤ A i j) → HasNonzeroSpectrum A Λ →
          (traceFloor Λ)⁻¹ ≤ (D : ℝ)) :=
  BoyleHandelman.Proofs.jll_inequality_and_witness_proved

/-- Universal trace scaling exponent `\nu_*(k) = 1`: for every unital subring `R \ne \mathbb{Z}`
and every `k \ge 3`, the infimum of all valid universal trace-floor dimension exponents equals `1`. -/
theorem theorem_2_trace_scaling_exponent_eq_one (R : Subring ℝ) (hR : R ≠ ⊥)
    (k : ℕ) (hk : 3 ≤ k) :
    sInf { ν : ℝ | ValidTraceExponent R k ν } = 1 :=
  BoyleHandelman.Proofs.theorem_2_trace_scaling_exponent_eq_one_wired
    BoyleHandelman.Proofs.proposition_2_6_subdiv_proved R hR k hk

/-- Lemma A.1 (Renewal lower bound): for `N \ge 14` and probability weights `p_j` supported on
`[N+1, 2N]` satisfying `\frac{1}{6N} \le p_j \le \frac{4}{N}` and `\sum_{j=N+1}^{2N} p_j = 1`,
the renewal sequence satisfies `u_s \ge \frac{1}{62208 N}` for every `s \ge 3N + 2`. -/
theorem lemma_A_1_renewal_lower (N : ℕ) (hN : 14 ≤ N) (p : ℕ → ℝ)
    (hp_lo : ∀ j : ℕ, N + 1 ≤ j → j ≤ 2 * N → (1 : ℝ) / (6 * (N : ℝ)) ≤ p j)
    (hp_hi : ∀ j : ℕ, N + 1 ≤ j → j ≤ 2 * N → p j ≤ 4 / (N : ℝ))
    (hp_sum : ∑ j ∈ Finset.Icc (N + 1) (2 * N), p j = 1) :
    ∀ s : ℕ, 3 * N + 2 ≤ s →
      (1 : ℝ) / (62208 * (N : ℝ)) ≤ renewalSeq N p s :=
  BoyleHandelman.Proofs.lemma_A_1_renewal_lower_proved N hN p hp_lo hp_hi hp_sum

/-- Lemma A.2 (Elementary Dobrushin renewal contraction): under the hypotheses of Lemma A.1,
with `\mathbb{E}[X] = \sum_{j=N+1}^{2N} j p_j` and `\eta_0 = 1/373248`, for every `s \ge 1`,
`|u_s - 1/\mathbb{E}[X]| \le \frac{4}{N} (1 - \eta_0)^{\lfloor (s - 1)/(7N + 1) \rfloor}`. -/
theorem lemma_A_2_dobrushin_contraction (N : ℕ) (hN : 14 ≤ N) (p : ℕ → ℝ)
    (hp_lo : ∀ j : ℕ, N + 1 ≤ j → j ≤ 2 * N → (1 : ℝ) / (6 * (N : ℝ)) ≤ p j)
    (hp_hi : ∀ j : ℕ, N + 1 ≤ j → j ≤ 2 * N → p j ≤ 4 / (N : ℝ))
    (hp_sum : ∑ j ∈ Finset.Icc (N + 1) (2 * N), p j = 1) :
    let EX : ℝ := ∑ j ∈ Finset.Icc (N + 1) (2 * N), (j : ℝ) * p j
    let η0 : ℝ := 1 / 373248
    ∀ s : ℕ, 1 ≤ s →
      |renewalSeq N p s - EX⁻¹| ≤ (4 / (N : ℝ)) * (1 - η0) ^ ((s - 1) / (7 * N + 1)) :=
  BoyleHandelman.Proofs.lemma_A_2_dobrushin_contraction_proved N hN p hp_lo hp_hi hp_sum

/-- Lemma A.3 (Explicit convergence rate for `y_m`): under the Section 4 / Appendix A setup,
for all `N \ge 14` and every `m \ge 32 N`,
`|y_m - C_{\mathrm{main}}| \le 35000 \exp(-\eta_0 m / (30 N))`. -/
theorem lemma_A_3_ym_rate (N : ℕ) (hN : 14 ≤ N)
    (r₀ ω : ℝ) (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < 1)
    (hω_lo : Real.exp (1 / (2 * (N : ℝ))) < ω)
    (hω_hi : ω < Real.exp (1 / (N : ℝ)))
    (hr₀_br : Real.exp (1.5 / (N : ℝ)) < r₀⁻¹)
    (dTilde : ℕ → ℝ)
    (hd_supp : ∀ j : ℕ, j < N + 1 ∨ 2 * N < j → dTilde j = 0)
    (hd_lo : ∀ j : ℕ, N + 1 ≤ j → j ≤ 2 * N → (0.396 : ℝ) / (j : ℝ) < dTilde j)
    (hd_hi : ∀ j : ℕ, N + 1 ≤ j → j ≤ 2 * N → dTilde j < (0.505 : ℝ) / (j : ℝ))
    (hd_one : ∑ j ∈ Finset.Icc (N + 1) (2 * N), dTilde j * ω ^ j = 1)
    (H : PowerSeries ℝ)
    (hH_van : ∀ s : ℕ, s ≤ N → PowerSeries.coeff s H = 0)
    (hH_summ : Summable (fun s : ℕ => |PowerSeries.coeff s H| * r₀⁻¹ ^ s))
    (hH_norm : weightedL1Norm H r₀ ≤ 1 / (24 * (2 + Real.exp (2 + Real.exp 1)) * (N : ℝ)))
    (y : ℕ → ℝ)
    (hy_def : ∀ m : ℕ,
      let bFull : ℕ → ℝ := fun j =>
        -PowerSeries.coeff j (dickmanPhi N * (1 + H))
      let p : ℕ → ℝ := fun j => dTilde j * ω ^ j
      y m = ∑ j ∈ Finset.Icc (N + 1) m, (bFull j - dTilde j) * ω ^ j * renewalSeq N p (m - j)) :
    let bFull : ℕ → ℝ := fun j => -PowerSeries.coeff j (dickmanPhi N * (1 + H))
    let p : ℕ → ℝ := fun j => dTilde j * ω ^ j
    let EX : ℝ := ∑ j ∈ Finset.Icc (N + 1) (2 * N), (j : ℝ) * p j
    let Cmain : ℝ := EX⁻¹ * ∑' j : ℕ, if N + 1 ≤ j then (bFull j - dTilde j) * ω ^ j else 0
    let η0 : ℝ := 1 / 373248
    ∀ m : ℕ, 32 * N ≤ m →
      |y m - Cmain| ≤ 35000 * Real.exp (-(η0 * (m : ℝ)) / (30 * (N : ℝ))) :=
  BoyleHandelman.Proofs.lemma_A_3_ym_rate_proved N hN r₀ ω hr₀_pos hr₀_lt hω_lo hω_hi hr₀_br
    dTilde hd_supp hd_lo hd_hi hd_one H hH_van hH_summ hH_norm y hy_def

/-- Section 5, Example 1 (`\mathbb{Z}[1/2]`, `D = 109`, `nnz = 211`, `k_0 = 103`):
explicit primitive matrix over `\mathbb{Z}[1/2]_{\ge 0}` realizing `\Lambda = (1, -1/2, -1/2)`. -/
theorem section_5_example_1_z_half :
    let Λ : Fin 3 → ℂ := ![1, -((1 / 2 : ℝ) : ℂ), -((1 / 2 : ℝ) : ℂ)]
    ∃ A : Matrix (Fin 109) (Fin 109) ℝ,
      MatrixOverRNonneg zHalf A ∧
      IsPrimitive A ∧
      HasNonzeroSpectrum A Λ ∧
      matrixNnz A = 211 ∧
      HasExactPrimitivityExp A 103 :=
  BoyleHandelman.Proofs.section_5_example_1_z_half_proved

/-- Section 5, Example 2 (`\mathbb{Z}[\sqrt{2}]`, `D = 135`, `nnz = 268`, `k_0 = 129`):
explicit primitive matrix over `\mathbb{Z}[\sqrt{2}]_{\ge 0}` realizing
`\Lambda = (4 + \sqrt{2}, 1, -2 - \sqrt{2}, -3)`. -/
theorem section_5_example_2_z_sqrt2 :
    let s2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
    let Λ : Fin 4 → ℂ := ![4 + s2, 1, -(2 + s2), -3]
    ∃ A : Matrix (Fin 135) (Fin 135) ℝ,
      MatrixOverRNonneg zSqrt2 A ∧
      IsPrimitive A ∧
      HasNonzeroSpectrum A Λ ∧
      matrixNnz A = 268 ∧
      HasExactPrimitivityExp A 129 :=
  BoyleHandelman.Proofs.section_5_example_2_z_sqrt2_proved

/-- Section 5, Example 3 (`\mathbb{Z}[2\sqrt{10}]`, `D = 201`, `nnz = 395`, `k_0 = 193`):
explicit primitive matrix over `\mathbb{Z}[2\sqrt{10}]_{\ge 0}` realizing
`q(t) = 1 - (2 + 2\sqrt{10}) t^3 - t^4 + 2 t^6`. -/
theorem section_5_example_3_z_2sqrt10 :
    let q : Polynomial ℝ :=
      1 - Polynomial.C (2 + 2 * Real.sqrt 10) * Polynomial.X ^ 3 -
        Polynomial.X ^ 4 + Polynomial.C 2 * Polynomial.X ^ 6
    ∃ A : Matrix (Fin 201) (Fin 201) ℝ,
      MatrixOverRNonneg zTwoSqrt10 A ∧
      IsPrimitive A ∧
      (charMatRecip A).det = q ∧
      Matrix.trace A = 0 ∧
      Matrix.trace (A ^ 2) = 0 ∧
      Matrix.trace (A ^ 5) = 0 ∧
      matrixNnz A = 395 ∧
      HasExactPrimitivityExp A 193 :=
  BoyleHandelman.Proofs.section_5_example_3_z_2sqrt10_proved

/-- Section 5, Example 4 (`\mathbb{Z}[\sqrt{2}]`, `D = 130`, `nnz = 264`, `k_0 = 124`,
and `\mathbb{Z}`-impossibility):
`\Lambda = (2, 1, 1, -1 + i, -1 - i, -1 + i, -1 - i)` has `s_4 - s_2 = -4 < 0` and cannot be
realized by any nonnegative integer matrix, yet is realized by a `130 \times 130` primitive
matrix over `\mathbb{Z}[\sqrt{2}]_{\ge 0}` with `nnz = 264` and exact primitivity exponent `124`. -/
theorem section_5_example_4_z_sqrt2_and_z_impossibility :
    let Λ : Fin 7 → ℂ :=
      ![2, 1, 1, -1 + Complex.I, -1 - Complex.I, -1 + Complex.I, -1 - Complex.I]
    powerTrace Λ 1 = 0 ∧
    powerTrace Λ 2 = 6 ∧
    powerTrace Λ 4 = 2 ∧
    (∀ (D : ℕ) (B : Matrix (Fin D) (Fin D) ℝ),
      MatrixOverRNonneg (⊥ : Subring ℝ) B → ¬ HasNonzeroSpectrum B Λ) ∧
    (∃ A : Matrix (Fin 130) (Fin 130) ℝ,
      MatrixOverRNonneg zSqrt2 A ∧
      IsPrimitive A ∧
      HasNonzeroSpectrum A Λ ∧
      matrixNnz A = 264 ∧
      HasExactPrimitivityExp A 124) :=
  BoyleHandelman.Proofs.section_5_example_4_z_sqrt2_and_z_impossibility_proved

/-- Section 6 graded necessity for non-unital subrings: for any subset `S \subseteq \mathbb{R}`
closed under `0`, `+`, `-`, and `*`, and any `D \times D` matrix `A` with entries in `S`,
every degree-`(D - m)` coefficient of `\operatorname{charpoly}(A)` (`1 \le m \le D`) lies in
`S^m := \operatorname{span}_{\mathbb{Z}}\{r_1 \cdots r_m : r_i \in S\}`. -/
theorem section_6_nonunital_graded_necessity (S : Set ℝ)
    (h0 : (0 : ℝ) ∈ S)
    (hadd : ∀ x y : ℝ, x ∈ S → y ∈ S → x + y ∈ S)
    (hneg : ∀ x : ℝ, x ∈ S → -x ∈ S)
    (hmul : ∀ x y : ℝ, x ∈ S → y ∈ S → x * y ∈ S)
    {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) (hA : ∀ i j : Fin D, A i j ∈ S)
    (m : ℕ) (hm1 : 1 ≤ m) (hmD : m ≤ D) :
    (Matrix.charpoly A).coeff (D - m) ∈
      AddSubgroup.closure { x : ℝ | ∃ f : Fin m → ℝ, (∀ i : Fin m, f i ∈ S) ∧ x = ∏ i : Fin m, f i } :=
  BoyleHandelman.Proofs.section_6_nonunital_graded_necessity_proved S h0 hadd hneg hmul A hA m hm1 hmD

/-- Section 6 non-unital counterexample: over the dense non-unital subring `2\mathbb{Z}[\sqrt{2}]`,
`\Lambda = (1 + \sqrt{3}, 1 - \sqrt{3})` satisfies Perron (1), has `p_\Lambda(t) = t^2 - 2t - 2`
with lower coefficients in `2\mathbb{Z}[\sqrt{2}]`, and satisfies `s_n(\Lambda) > 0` for all
`n \ge 1`, yet no square matrix with entries in `2\mathbb{Z}[\sqrt{2}]` has nonzero spectrum
`\Lambda`. -/
theorem section_6_nonunital_counterexample :
    let s3 : ℂ := ((Real.sqrt 3 : ℝ) : ℂ)
    let Λ : Fin 2 → ℂ := ![1 + s3, 1 - s3]
    SatisfiesPerron Λ ∧
    pPoly Λ = Polynomial.X ^ 2 - Polynomial.C 2 * Polynomial.X - Polynomial.C 2 ∧
    ((-2 : ℝ) ∈ twoZSqrt2Set) ∧
    (∀ n : ℕ, 1 ≤ n → ∃ s : ℝ, 0 < s ∧ powerTrace Λ n = (s : ℂ)) ∧
    (∀ (D : ℕ) (A : Matrix (Fin D) (Fin D) ℝ),
      (∀ i j : Fin D, A i j ∈ twoZSqrt2Set) → ¬ HasNonzeroSpectrum A Λ) :=
  BoyleHandelman.Proofs.section_6_nonunital_counterexample_proved

/-- Section 6 cyclic Laurent cokernel submatrix determinant: deleting the bottom row and first
column of `I - B(t)` from Lemma 2.5 leaves an `(R + 1) \times (R + 1)` matrix with determinant
`(-1)^{R + 1} t^{L - 1 + S_R}`. -/
theorem section_6_cyclic_cokernel_submatrix_det
    {r : ℕ} (L : ℕ) (ks : Fin r → ℕ) (ws : Fin r → ℝ)
    (a : Polynomial ℝ) (vs : Fin r → Polynomial ℝ) (v0 d0 : Polynomial ℝ) :
    (deleteLastRowFirstCol (bidiagIB L ks ws a vs v0 d0)).det =
      (-1 : Polynomial ℝ) ^ (r + 1) * Polynomial.X ^ (L - 1 + ∑ j : Fin r, ks j) :=
  BoyleHandelman.Proofs.section_6_cyclic_cokernel_submatrix_det_proved L ks ws a vs v0 d0

end BoyleHandelman.Paper
