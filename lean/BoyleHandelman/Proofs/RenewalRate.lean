/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import BoyleHandelman.Proofs.Dickman
public import BoyleHandelman.Proofs.RenewalContraction
import all BoyleHandelman.Defs.Construction
public import Mathlib.Analysis.Complex.Exponential

public section

namespace BoyleHandelman.Proofs

open BoyleHandelman

/-! ### Explicit numerical exponential bounds for Section 4 & Appendix A -/

lemma exp_072_lt : Real.exp (0.72 : ℝ) < 2.056 := by
  have h := Real.exp_bound' (x := (0.72 : ℝ)) (by norm_num) (by norm_num) (n := 6) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

lemma exp_05_lt : Real.exp (0.5 : ℝ) < 1.649 := by
  have h := Real.exp_bound' (x := (0.5 : ℝ)) (by norm_num) (by norm_num) (n := 5) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

lemma exp_0225_lt : Real.exp (0.225 : ℝ) < 1.253 := by
  have h := Real.exp_bound' (x := (0.225 : ℝ)) (by norm_num) (by norm_num) (n := 4) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

/-- `C₁' = 2 + e^{2 + e} < 115` (and `> 110`). -/
lemma C1prime_lt_115 : 2 + Real.exp (2 + Real.exp 1) < 115 := by
  have he1 : Real.exp 1 < 2.7183 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hle : Real.exp (2 + Real.exp 1) ≤ Real.exp (4 + 0.72) :=
    Real.exp_le_exp.mpr (by linarith)
  have hsplit : Real.exp ((4 : ℝ) + 0.72) = (Real.exp 1) ^ 4 * Real.exp 0.72 := by
    rw [Real.exp_add, ← Real.exp_nat_mul]; norm_num
  have hpow : (Real.exp 1) ^ 4 < (2.7183 : ℝ) ^ 4 :=
    pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
  have hprod : (Real.exp 1) ^ 4 * Real.exp 0.72 < (2.7183 : ℝ) ^ 4 * 2.056 :=
    mul_lt_mul'' hpow exp_072_lt (by positivity) (Real.exp_pos _).le
  linarith [show (2.7183 : ℝ) ^ 4 * 2.056 < 113 by norm_num]

/-- `C₁' = 2 + e^{2 + e} > 100`. -/
lemma C1prime_gt_100 : (100 : ℝ) < 2 + Real.exp (2 + Real.exp 1) := by
  have he1 : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h4 : Real.exp 4 < Real.exp (2 + Real.exp 1) := Real.exp_lt_exp.mpr (by linarith)
  have he4 : (2.718 : ℝ) ^ 4 < (Real.exp 1) ^ 4 :=
    pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
  have hsq : (Real.exp 1) ^ 4 = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
  have h07 : Real.exp (0.7 : ℝ) > 2.0 := by
    have h1 := Real.sum_le_exp_of_nonneg (x := (0.7 : ℝ)) (by norm_num) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at h1
    linarith
  have hge : Real.exp (4 + 0.7) ≤ Real.exp (2 + Real.exp 1) :=
    Real.exp_le_exp.mpr (by linarith)
  have hsplit : Real.exp ((4 : ℝ) + 0.7) = (Real.exp 1) ^ 4 * Real.exp 0.7 := by
    rw [Real.exp_add, ← Real.exp_nat_mul]; norm_num
  have hprod : (2.718 : ℝ) ^ 4 * 2.0 < (Real.exp 1) ^ 4 * Real.exp 0.7 :=
    mul_lt_mul'' he4 h07 (by norm_num) (by norm_num)
  linarith [show (98 : ℝ) < (2.718 : ℝ) ^ 4 * 2.0 by norm_num]

/-- Appendix A tail MVT constant: `2 + 1.5 e^{2.5 + 1.5 e^{1.5}} < 16000`. -/
lemma tail_mvt_const_lt_16000 :
    2 + (1.5 : ℝ) * Real.exp (2.5 + 1.5 * Real.exp 1.5) < 16000 := by
  have he1 : Real.exp 1 < 2.7183 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he15 : Real.exp (1.5 : ℝ) < 4.483 := by
    have hsplit : Real.exp (1.5 : ℝ) = Real.exp 1 * Real.exp 0.5 := by
      rw [← Real.exp_add]; norm_num
    rw [hsplit]
    have hmul := mul_lt_mul'' he1 exp_05_lt (Real.exp_pos _).le (Real.exp_pos _).le
    linarith [show (2.7183 : ℝ) * 1.649 < 4.483 by norm_num]
  have hle : Real.exp (2.5 + 1.5 * Real.exp 1.5) ≤ Real.exp ((9 : ℝ) + 0.225) :=
    Real.exp_le_exp.mpr (by linarith)
  have hsplit9 : Real.exp ((9 : ℝ) + 0.225) = (Real.exp 1) ^ 9 * Real.exp 0.225 := by
    rw [Real.exp_add, ← Real.exp_nat_mul]; norm_num
  have hpow9 : (Real.exp 1) ^ 9 < (2.7183 : ℝ) ^ 9 :=
    pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
  have hprod : (Real.exp 1) ^ 9 * Real.exp 0.225 < (2.7183 : ℝ) ^ 9 * 1.253 :=
    mul_lt_mul'' hpow9 exp_0225_lt (by positivity) (Real.exp_pos _).le
  linarith [show (2.7183 : ℝ) ^ 9 * 1.253 < 10160 by norm_num]

/-! ### Helper bound for weighted `|bFull j - dTilde j|` series -/

private lemma weighted_bFull_sub_dTilde_bound (N : ℕ) (hN : 14 ≤ N)
    {r₀ v C_v : ℝ} (_hr₀_pos : 0 < r₀) (hv_pos : 0 < v) (hv_le : v ≤ r₀⁻¹) (hCv_pos : 0 < C_v)
    (hDick_sum : Summable (fun m : ℕ => dickmanB N m * v ^ m))
    (hDick_ub : 1 + ∑' m : ℕ, dickmanB N m * v ^ m ≤ C_v)
    (dTilde : ℕ → ℝ)
    (hd_supp : ∀ j : ℕ, j < N + 1 ∨ 2 * N < j → dTilde j = 0)
    (hd_pos : ∀ j : ℕ, N + 1 ≤ j → j ≤ 2 * N → 0 < dTilde j)
    (hd_lt_inv : ∀ j : ℕ, N + 1 ≤ j → j ≤ 2 * N → dTilde j ≤ 1 / (j : ℝ))
    (H : PowerSeries ℝ)
    (_hH_van : ∀ s : ℕ, s ≤ N → PowerSeries.coeff s H = 0)
    (hH_summ : Summable (fun s : ℕ => |PowerSeries.coeff s H| * r₀⁻¹ ^ s)) :
    let bFull : ℕ → ℝ := fun j => -PowerSeries.coeff j (dickmanPhi N * (1 + H))
    Summable (fun j : ℕ => if N + 1 ≤ j then |bFull j - dTilde j| * v ^ j else 0) ∧
    (∑' j : ℕ, if N + 1 ≤ j then |bFull j - dTilde j| * v ^ j else 0) ≤
      C_v * (1 + weightedL1Norm H r₀) := by
  dsimp only
  set bFull : ℕ → ℝ := fun j => -PowerSeries.coeff j (dickmanPhi N * (1 + H))
  have hPhi_c0 : PowerSeries.coeff 0 (dickmanPhi N) = 1 := dickmanPhi_coeff_zero N
  have hPhi_van : ∀ m : ℕ, 1 ≤ m → m ≤ N → PowerSeries.coeff m (dickmanPhi N) = 0 := by
    intro m hm1 hmN
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [dickmanPhi_coeff_succ, dickmanGamma_eq_one N (j + 1) hmN,
      dickmanGamma_eq_one N j (by omega), sub_self]
  have hPhi_ge : ∀ m : ℕ, N + 1 ≤ m → PowerSeries.coeff m (dickmanPhi N) = -dickmanB N m := by
    intro m hm; unfold dickmanB; simp [hm]
  have hDick_nn : ∀ r : ℕ, 0 ≤ dickmanB N r := by
    intro r
    by_cases hr : N + 1 ≤ r
    · have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
      rw [dickmanB_eq_gamma_div N (by omega) r hr]
      exact div_nonneg (dickmanGamma_pos N (by omega) _).le hrpos.le
    · unfold dickmanB; simp [hr]
  -- Pointwise bound on |bFull j - dTilde j| for j ≥ N + 1
  have hpt : ∀ j : ℕ, N + 1 ≤ j →
      |bFull j - dTilde j| ≤
        dickmanB N j + |PowerSeries.coeff j H| +
          ∑ q ∈ Finset.antidiagonal j, dickmanB N q.1 * |PowerSeries.coeff q.2 H| := by
    intro j hj
    have hb_eq : bFull j = dickmanB N j - PowerSeries.coeff j H +
        ∑ q ∈ Finset.antidiagonal j, dickmanB N q.1 * PowerSeries.coeff q.2 H := by
      dsimp only [bFull]
      rw [mul_add, mul_one, map_add, hPhi_ge j hj, PowerSeries.coeff_mul]
      have h0mem : (0, j) ∈ Finset.antidiagonal j := by simp
      have hsplit :
          ∑ q ∈ Finset.antidiagonal j, PowerSeries.coeff q.1 (dickmanPhi N) * PowerSeries.coeff q.2 H =
            PowerSeries.coeff j H -
              ∑ q ∈ Finset.antidiagonal j, dickmanB N q.1 * PowerSeries.coeff q.2 H := by
        rw [← Finset.add_sum_erase _ _ h0mem, hPhi_c0, one_mul]
        have hrest :
            ∑ q ∈ (Finset.antidiagonal j).erase (0, j),
                PowerSeries.coeff q.1 (dickmanPhi N) * PowerSeries.coeff q.2 H =
              -(∑ q ∈ Finset.antidiagonal j, dickmanB N q.1 * PowerSeries.coeff q.2 H) := by
          rw [← Finset.sum_neg_distrib]
          have hb0 : dickmanB N 0 = 0 := by unfold dickmanB; simp [show ¬ N + 1 ≤ 0 by omega]
          rw [← Finset.add_sum_erase _ _ h0mem, hb0, zero_mul, neg_zero, zero_add]
          refine Finset.sum_congr rfl fun q hq => ?_
          rw [Finset.mem_erase, Finset.mem_antidiagonal] at hq
          by_cases hq1 : N + 1 ≤ q.1
          · rw [hPhi_ge q.1 hq1]; ring
          · have hq1_pos : 1 ≤ q.1 := by by_contra hc; exact hq.1 (Prod.ext (by omega) (by omega))
            rw [hPhi_van q.1 hq1_pos (by omega)]
            have hb0' : dickmanB N q.1 = 0 := by unfold dickmanB; simp [hq1]
            rw [hb0']; ring
        rw [hrest]; ring
      rw [hsplit]; ring
    have hbd_le : |dickmanB N j - dTilde j| ≤ dickmanB N j := by
      by_cases h2N : j ≤ 2 * N
      · have hB1 : dickmanB N j = 1 / (j : ℝ) := by
          rw [dickmanB_eq_gamma_div N (by omega) j hj, dickmanGamma_eq_one N (j - 1 - N) (by omega)]
        rw [abs_of_nonneg (by linarith [hd_lt_inv j hj h2N])]
        linarith [hd_pos j hj h2N]
      · rw [hd_supp j (by omega), sub_zero, abs_of_nonneg (hDick_nn j)]
    have hconv_le : |∑ q ∈ Finset.antidiagonal j, dickmanB N q.1 * PowerSeries.coeff q.2 H| ≤
        ∑ q ∈ Finset.antidiagonal j, dickmanB N q.1 * |PowerSeries.coeff q.2 H| := by
      calc
        |∑ q ∈ Finset.antidiagonal j, dickmanB N q.1 * PowerSeries.coeff q.2 H|
            ≤ ∑ q ∈ Finset.antidiagonal j, |dickmanB N q.1 * PowerSeries.coeff q.2 H| :=
              Finset.abs_sum_le_sum_abs _ _
        _ = ∑ q ∈ Finset.antidiagonal j, dickmanB N q.1 * |PowerSeries.coeff q.2 H| := by
              refine Finset.sum_congr rfl fun q _ => by rw [abs_mul, abs_of_nonneg (hDick_nn q.1)]
    have htri : |bFull j - dTilde j| ≤
        |dickmanB N j - dTilde j| + |PowerSeries.coeff j H| +
          |∑ q ∈ Finset.antidiagonal j, dickmanB N q.1 * PowerSeries.coeff q.2 H| := by
      have hre : bFull j - dTilde j =
          ((dickmanB N j - dTilde j) + (-PowerSeries.coeff j H)) +
            ∑ q ∈ Finset.antidiagonal j, dickmanB N q.1 * PowerSeries.coeff q.2 H := by
        rw [hb_eq]; ring
      rw [hre]
      calc
        |((dickmanB N j - dTilde j) + -PowerSeries.coeff j H) +
            ∑ q ∈ Finset.antidiagonal j, dickmanB N q.1 * PowerSeries.coeff q.2 H|
            ≤ |(dickmanB N j - dTilde j) + -PowerSeries.coeff j H| +
              |∑ q ∈ Finset.antidiagonal j, dickmanB N q.1 * PowerSeries.coeff q.2 H| := abs_add_le _ _
        _ ≤ (|dickmanB N j - dTilde j| + |-PowerSeries.coeff j H|) +
              |∑ q ∈ Finset.antidiagonal j, dickmanB N q.1 * PowerSeries.coeff q.2 H| := by
              gcongr; exact abs_add_le _ _
        _ = |dickmanB N j - dTilde j| + |PowerSeries.coeff j H| +
              |∑ q ∈ Finset.antidiagonal j, dickmanB N q.1 * PowerSeries.coeff q.2 H| := by
              rw [abs_neg]
    linarith
  -- Dominating summable series
  have hH_v_sum : Summable (fun s : ℕ => |PowerSeries.coeff s H| * v ^ s) :=
    Summable.of_nonneg_of_le (fun s => mul_nonneg (abs_nonneg _) (by positivity))
      (fun s => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv_pos.le hv_le s) (abs_nonneg _)) hH_summ
  have hH_v_le : ∑' s : ℕ, |PowerSeries.coeff s H| * v ^ s ≤ weightedL1Norm H r₀ := by
    unfold weightedL1Norm
    exact hH_v_sum.tsum_le_tsum
      (fun s => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv_pos.le hv_le s) (abs_nonneg _)) hH_summ
  obtain ⟨hconv_sum, hconv_eq⟩ := summable_antidiagonal_of_nonneg
    (fun r => mul_nonneg (hDick_nn r) (by positivity))
    (fun s => mul_nonneg (abs_nonneg _) (by positivity)) hDick_sum hH_v_sum
  have hdom_sum : Summable (fun j : ℕ =>
      dickmanB N j * v ^ j + |PowerSeries.coeff j H| * v ^ j +
        ∑ q ∈ Finset.antidiagonal j, (dickmanB N q.1 * v ^ q.1) * (|PowerSeries.coeff q.2 H| * v ^ q.2)) :=
    (hDick_sum.add hH_v_sum).add hconv_sum
  have hterm_le : ∀ j : ℕ,
      (if N + 1 ≤ j then |bFull j - dTilde j| * v ^ j else 0) ≤
        dickmanB N j * v ^ j + |PowerSeries.coeff j H| * v ^ j +
          ∑ q ∈ Finset.antidiagonal j, (dickmanB N q.1 * v ^ q.1) * (|PowerSeries.coeff q.2 H| * v ^ q.2) := by
    intro j
    by_cases hj : N + 1 ≤ j
    · simp only [hj, ↓reduceIte]
      calc
        |bFull j - dTilde j| * v ^ j
            ≤ (dickmanB N j + |PowerSeries.coeff j H| +
                ∑ q ∈ Finset.antidiagonal j, dickmanB N q.1 * |PowerSeries.coeff q.2 H|) * v ^ j :=
              mul_le_mul_of_nonneg_right (hpt j hj) (by positivity)
        _ = dickmanB N j * v ^ j + |PowerSeries.coeff j H| * v ^ j +
              ∑ q ∈ Finset.antidiagonal j, (dickmanB N q.1 * v ^ q.1) * (|PowerSeries.coeff q.2 H| * v ^ q.2) := by
              rw [add_mul, add_mul, Finset.sum_mul]
              congr 1
              refine Finset.sum_congr rfl fun q hq => ?_
              rw [Finset.mem_antidiagonal] at hq
              rw [← hq, pow_add]; ring
    · simp only [hj, ↓reduceIte]
      exact add_nonneg (add_nonneg (mul_nonneg (hDick_nn j) (by positivity))
        (mul_nonneg (abs_nonneg _) (by positivity)))
        (Finset.sum_nonneg fun q _ => mul_nonneg (mul_nonneg (hDick_nn q.1) (by positivity))
          (mul_nonneg (abs_nonneg _) (by positivity)))
  have hs_res : Summable (fun j : ℕ => if N + 1 ≤ j then |bFull j - dTilde j| * v ^ j else 0) :=
    Summable.of_nonneg_of_le (fun j => by split_ifs <;> positivity) hterm_le hdom_sum
  refine ⟨hs_res, ?_⟩
  have htsum_le := hs_res.tsum_le_tsum hterm_le hdom_sum
  rw [(hDick_sum.add hH_v_sum).tsum_add hconv_sum, hDick_sum.tsum_add hH_v_sum, hconv_eq] at htsum_le
  have hDick_tsum_nn : 0 ≤ ∑' j : ℕ, dickmanB N j * v ^ j :=
    tsum_nonneg fun j => mul_nonneg (hDick_nn j) (by positivity)
  have hH_tsum_nn : 0 ≤ ∑' s : ℕ, |PowerSeries.coeff s H| * v ^ s :=
    tsum_nonneg fun s => mul_nonneg (abs_nonneg _) (by positivity)
  have h1 :
      (∑' j : ℕ, dickmanB N j * v ^ j) + (∑' s : ℕ, |PowerSeries.coeff s H| * v ^ s) +
        (∑' j : ℕ, dickmanB N j * v ^ j) * (∑' s : ℕ, |PowerSeries.coeff s H| * v ^ s) ≤
      (1 + ∑' j : ℕ, dickmanB N j * v ^ j) * (1 + ∑' s : ℕ, |PowerSeries.coeff s H| * v ^ s) := by
    nlinarith
  have h2 :
      (1 + ∑' j : ℕ, dickmanB N j * v ^ j) * (1 + ∑' s : ℕ, |PowerSeries.coeff s H| * v ^ s) ≤
        C_v * (1 + weightedL1Norm H r₀) :=
    mul_le_mul hDick_ub (by linarith) (by linarith) hCv_pos.le
  linarith

/-! ### Modular tail helper for Lemma A.3 (keeps kernel elaboration fast) -/

private lemma lemma_A_3_tail_bound (_N m M : ℕ) (hM : M = m / 2)
    (c c_v1 : ℕ → ℝ) (u : ℕ → ℝ) (EX_inv decay : ℝ)
    (hEX_pos : 0 < EX_inv) (hEX_le1 : EX_inv ≤ 1)
    (hdecay_pos : 0 < decay)
    (hu_nn : ∀ s : ℕ, 0 ≤ u s) (hu_le1 : ∀ s : ℕ, u s ≤ 1)
    (hc_v1_nn : ∀ j : ℕ, 0 ≤ c_v1 j)
    (_hc_signed : Summable c)
    (hc_abs_sum : Summable (fun j => |c j|))
    (hc_v1_sum : Summable c_v1)
    (hc_v1_bound : ∑' j : ℕ, c_v1 j ≤ 16000 * 1.01)
    (hc_le_v1 : ∀ j : ℕ, M + 1 ≤ j → |c j| ≤ decay * c_v1 j) :
    |(∑ j ∈ Finset.Icc (M + 1) m, c j * (u (m - j) - EX_inv)) -
      ∑' k : ℕ, c (k + (m + 1)) * EX_inv| ≤ 34000 * decay := by
  have hT1 : |∑ j ∈ Finset.Icc (M + 1) m, c j * (u (m - j) - EX_inv)| ≤
      2 * decay * ∑ j ∈ Finset.Icc (M + 1) m, c_v1 j := by
    calc
      |∑ j ∈ Finset.Icc (M + 1) m, c j * (u (m - j) - EX_inv)|
          ≤ ∑ j ∈ Finset.Icc (M + 1) m, |c j * (u (m - j) - EX_inv)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.Icc (M + 1) m, (decay * c_v1 j) * 2 := by
            refine Finset.sum_le_sum fun j hj => ?_
            rw [Finset.mem_Icc] at hj
            rw [abs_mul]
            have hdiff2 : |u (m - j) - EX_inv| ≤ 2 := by
              rw [abs_le]; constructor <;> linarith [hu_nn (m - j), hu_le1 (m - j)]
            exact mul_le_mul (hc_le_v1 j hj.1) hdiff2 (abs_nonneg _) (mul_nonneg hdecay_pos.le (hc_v1_nn j))
      _ = 2 * decay * ∑ j ∈ Finset.Icc (M + 1) m, c_v1 j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  have hT2 : |∑' k : ℕ, c (k + (m + 1)) * EX_inv| ≤
      2 * decay * ∑' k : ℕ, c_v1 (k + (m + 1)) := by
    have hs_tail_abs : Summable (fun k : ℕ => |c (k + (m + 1)) * EX_inv|) := by
      have h1 : (fun k : ℕ => |c (k + (m + 1)) * EX_inv|) = fun k => |c (k + (m + 1))| * EX_inv := by
        ext k; rw [abs_mul, abs_of_pos hEX_pos]
      rw [h1]
      exact ((summable_nat_add_iff (m + 1)).mpr hc_abs_sum).mul_right EX_inv
    have hs_tail_v1 : Summable (fun k : ℕ => c_v1 (k + (m + 1))) :=
      (summable_nat_add_iff (m + 1)).mpr hc_v1_sum
    have habs_tsum : |∑' k : ℕ, c (k + (m + 1)) * EX_inv| ≤ ∑' k : ℕ, |c (k + (m + 1)) * EX_inv| := by
      have hnorm : Summable (fun k : ℕ => ‖c (k + (m + 1)) * EX_inv‖) := by
        simpa only [Real.norm_eq_abs] using hs_tail_abs
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm
    calc
      |∑' k : ℕ, c (k + (m + 1)) * EX_inv|
          ≤ ∑' k : ℕ, |c (k + (m + 1)) * EX_inv| := habs_tsum
      _ ≤ ∑' k : ℕ, (2 * decay) * c_v1 (k + (m + 1)) := by
            refine hs_tail_abs.tsum_le_tsum (fun k => ?_) (hs_tail_v1.mul_left _)
            rw [abs_mul, abs_of_pos hEX_pos]
            have h1 := hc_le_v1 (k + (m + 1)) (by omega)
            have h2 : EX_inv ≤ 2 := by linarith
            calc
              |c (k + (m + 1))| * EX_inv ≤ (decay * c_v1 (k + (m + 1))) * 2 :=
                mul_le_mul h1 h2 hEX_pos.le (mul_nonneg hdecay_pos.le (hc_v1_nn _))
              _ = (2 * decay) * c_v1 (k + (m + 1)) := by ring
      _ = 2 * decay * ∑' k : ℕ, c_v1 (k + (m + 1)) := tsum_mul_left
  have hsum_comb :
      (∑ j ∈ Finset.Icc (M + 1) m, c_v1 j) + (∑' k : ℕ, c_v1 (k + (m + 1))) ≤ ∑' j : ℕ, c_v1 j := by
    rw [← hc_v1_sum.sum_add_tsum_nat_add (m + 1)]
    have hsub : ∑ j ∈ Finset.Icc (M + 1) m, c_v1 j ≤ ∑ j ∈ Finset.range (m + 1), c_v1 j := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => hc_v1_nn j)
      intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
    linarith
  have htri := abs_sub (∑ j ∈ Finset.Icc (M + 1) m, c j * (u (m - j) - EX_inv))
    (∑' k : ℕ, c (k + (m + 1)) * EX_inv)
  have hcomb2 : 2 * decay * ((∑ j ∈ Finset.Icc (M + 1) m, c_v1 j) + ∑' k : ℕ, c_v1 (k + (m + 1))) ≤
      2 * decay * (16000 * 1.01) :=
    mul_le_mul_of_nonneg_left (le_trans hsum_comb hc_v1_bound) (by positivity)
  have h34k : 2 * decay * (16000 * 1.01) ≤ 34000 * decay := by
    have : (2 : ℝ) * (16000 * 1.01) ≤ 34000 := by norm_num
    have := mul_le_mul_of_nonneg_right this hdecay_pos.le
    linarith
  linarith

/-! ### Proof of Lemma A.3 (`lemma_A_3_ym_rate_proved`) -/

theorem lemma_A_3_ym_rate_proved (N : ℕ) (hN : 14 ≤ N)
    (r₀ ω : ℝ) (hr₀_pos : 0 < r₀) (_hr₀_lt : r₀ < 1)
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
      |y m - Cmain| ≤ 35000 * Real.exp (-(η0 * (m : ℝ)) / (30 * (N : ℝ))) := by
  dsimp only
  set bFull : ℕ → ℝ := fun j => -PowerSeries.coeff j (dickmanPhi N * (1 + H))
  set p : ℕ → ℝ := fun j => dTilde j * ω ^ j
  set EX : ℝ := ∑ j ∈ Finset.Icc (N + 1) (2 * N), (j : ℝ) * p j
  set Cmain : ℝ := EX⁻¹ * ∑' j : ℕ, if N + 1 ≤ j then (bFull j - dTilde j) * ω ^ j else 0
  set η0 : ℝ := 1 / 373248
  set C1p : ℝ := 2 + Real.exp (2 + Real.exp 1)
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN14 : (14 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hω_gt1 : 1 < ω := lt_trans (Real.one_lt_exp_iff.mpr (by positivity)) hω_lo
  have hω_pos : 0 < ω := by linarith
  -- Verify Lemma A.2 hypotheses for p
  have hp_lo : ∀ j : ℕ, N + 1 ≤ j → j ≤ 2 * N → (1 : ℝ) / (6 * (N : ℝ)) ≤ p j := by
    intro j hj1 hj2
    have hj_le : (j : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hj2
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have hpow1 : 1 ≤ ω ^ j := one_le_pow₀ hω_gt1.le
    have hd := hd_lo j hj1 hj2
    calc
      (1 : ℝ) / (6 * (N : ℝ)) ≤ (0.396 : ℝ) / (2 * (N : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      _ ≤ (0.396 : ℝ) / (j : ℝ) := div_le_div_of_nonneg_left (by norm_num) hj_pos hj_le
      _ ≤ dTilde j := hd.le
      _ = dTilde j * 1 := (mul_one _).symm
      _ ≤ dTilde j * ω ^ j := mul_le_mul_of_nonneg_left hpow1 (le_trans (by positivity) hd.le)
  have hp_hi : ∀ j : ℕ, N + 1 ≤ j → j ≤ 2 * N → p j ≤ 4 / (N : ℝ) := by
    intro j hj1 hj2
    have hj_ge : (N : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : N ≤ j)
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have hpow_le : ω ^ j ≤ Real.exp 2 := by
      calc
        ω ^ j ≤ (Real.exp (1 / (N : ℝ))) ^ j := pow_le_pow_left₀ hω_pos.le hω_hi.le j
        _ = Real.exp ((j : ℝ) * (1 / (N : ℝ))) := (Real.exp_nat_mul _ j).symm
        _ ≤ Real.exp 2 := by
              refine Real.exp_le_exp.mpr ?_
              have hj2N : (j : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hj2
              rw [mul_one_div, div_le_iff₀ hNpos]; linarith
    have hexp2_lt : Real.exp 2 < 7.4 := by
      have he1 : Real.exp 1 < 2.7183 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hsq : (Real.exp 1) ^ 2 < (2.7183 : ℝ) ^ 2 := pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
      have he2 : (Real.exp 1) ^ 2 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
      linarith [show (2.7183 : ℝ) ^ 2 < 7.4 by norm_num]
    have hd := hd_hi j hj1 hj2
    have hd_pos : 0 < dTilde j := lt_trans (by positivity) (hd_lo j hj1 hj2)
    calc
      dTilde j * ω ^ j ≤ ((0.505 : ℝ) / (j : ℝ)) * Real.exp 2 :=
        mul_le_mul hd.le hpow_le (by positivity) (by positivity)
      _ ≤ ((0.505 : ℝ) / (N : ℝ)) * 7.4 :=
        mul_le_mul (div_le_div_of_nonneg_left (by norm_num) hNpos hj_ge) hexp2_lt.le
          (Real.exp_pos 2).le (by positivity)
      _ ≤ 4 / (N : ℝ) := by
        rw [mul_comm, ← mul_div_assoc]; exact div_le_div_of_nonneg_right (by norm_num) hNpos.le
  have hp_nn : ∀ j : ℕ, N + 1 ≤ j → j ≤ 2 * N → 0 ≤ p j := fun j h1 h2 =>
    le_trans (by positivity) (hp_lo j h1 h2)
  have hA2 := lemma_A_2_dobrushin_contraction_proved N hN p hp_lo hp_hi hd_one
  have hu_nn : ∀ s : ℕ, 0 ≤ renewalSeq N p s := renewalSeq_nonneg N p hp_nn
  have hu_le1 : ∀ s : ℕ, renewalSeq N p s ≤ 1 := by
    intro s
    rcases s with _ | s
    · rw [renewalSeq_zero]
    · have h4 := renewalSeq_le_four_div N (by omega) p hp_nn hp_hi hd_one (s + 1) (by omega)
      have hle : 4 / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr (by linarith)
      linarith
  have hEX_ge : ((N + 1 : ℕ) : ℝ) ≤ EX := by
    calc
      ((N + 1 : ℕ) : ℝ) = ((N + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.Icc (N + 1) (2 * N), p j := by
        rw [hd_one, mul_one]
      _ = ∑ j ∈ Finset.Icc (N + 1) (2 * N), ((N + 1 : ℕ) : ℝ) * p j := by rw [Finset.mul_sum]
      _ ≤ EX := Finset.sum_le_sum fun j hj => by
        rw [Finset.mem_Icc] at hj
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj.1) (hp_nn j hj.1 hj.2)
  have hEX_pos : 0 < EX := lt_of_lt_of_le (by positivity) hEX_ge
  have hEX_inv_le1 : EX⁻¹ ≤ 1 := (inv_le_one₀ hEX_pos).mpr (by push_cast at hEX_ge; linarith)
  -- Norm bound on H: weightedL1Norm H r₀ < 0.01
  have hH_lt_001 : weightedL1Norm H r₀ < 0.01 := by
    have hC1_gt := C1prime_gt_100
    have hdenom : (2400 : ℝ) * 14 < 24 * C1p * (N : ℝ) := by nlinarith
    calc
      weightedL1Norm H r₀ ≤ 1 / (24 * C1p * (N : ℝ)) := hH_norm
      _ < 1 / (2400 * 14) := one_div_lt_one_div_of_lt (by norm_num) hdenom
      _ < 0.01 := by norm_num
  -- Apply weighted_bFull_sub_dTilde_bound at v = ω (with C1p < 115) and at v = v₁ = exp(1.5/N) (with 16000)
  have hd_pos' : ∀ j : ℕ, N + 1 ≤ j → j ≤ 2 * N → 0 < dTilde j := fun j h1 h2 => by
    have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    exact lt_trans (div_pos (by norm_num) hjpos) (hd_lo j h1 h2)
  have hd_lt_inv : ∀ j : ℕ, N + 1 ≤ j → j ≤ 2 * N → dTilde j ≤ 1 / (j : ℝ) := fun j h1 h2 => by
    have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    exact le_trans (hd_hi j h1 h2).le (div_le_div_of_nonneg_right (by norm_num) hjpos.le)
  have hω_le_r0inv : ω ≤ r₀⁻¹ := by
    have h1 : Real.exp (1 / (N : ℝ)) ≤ Real.exp (1.5 / (N : ℝ)) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by norm_num) hNpos.le)
    linarith
  have hDick_ω := dickmanB_sum_eq_and_bound N (by omega) (c := 1) (by norm_num) hω_gt1 hω_hi
  have hDick_ω_ub : 1 + ∑' m : ℕ, dickmanB N m * ω ^ m ≤ C1p := by
    have h1 : 2 + (1 : ℝ) * Real.exp (1 + 1 + 1 * Real.exp 1) = C1p := by
      dsimp only [C1p]; ring_nf
    linarith [hDick_ω.2.1, hDick_ω.2.2]
  obtain ⟨hS_ω_abs, hS_ω_le⟩ := weighted_bFull_sub_dTilde_bound N hN hr₀_pos hω_pos hω_le_r0inv
    (by unfold C1p; positivity) hDick_ω.1 hDick_ω_ub dTilde hd_supp hd_pos' hd_lt_inv H hH_van hH_summ
  have hS_ω_116 : (∑' j : ℕ, if N + 1 ≤ j then |bFull j - dTilde j| * ω ^ j else 0) ≤ 116 := by
    have hC1_115 := C1prime_lt_115
    have hC1_pos : 0 < C1p := by dsimp only [C1p]; positivity
    have hmul : C1p * (1 + weightedL1Norm H r₀) ≤ 115 * (1 + 1 / (24 * 100 * 14)) := by
      have hH_le' : weightedL1Norm H r₀ ≤ 1 / (24 * 100 * 14) := by
        have h1 : (24 : ℝ) * 100 * 14 ≤ 24 * C1p * (N : ℝ) := by nlinarith [C1prime_gt_100]
        exact le_trans hH_norm (one_div_le_one_div_of_le (by norm_num) h1)
      exact mul_le_mul hC1_115.le (by linarith) (by linarith [weightedL1Norm_nonneg H hr₀_pos]) (by norm_num)
    linarith [show (115 : ℝ) * (1 + 1 / (24 * 100 * 14)) ≤ 116 by norm_num]
  -- At v₁ = exp(1.5 / N)
  set v₁ : ℝ := Real.exp (1.5 / (N : ℝ))
  have hv₁_gt1 : 1 < v₁ := Real.one_lt_exp_iff.mpr (by positivity)
  have hv₁_pos : 0 < v₁ := by linarith
  -- Use c = 1.5001? Wait: dickmanB_sum_eq_and_bound needs strict `< exp (c/N)`, so let's pick v₁ slightly below exp(1.5/N) or just check `c = 1.5`!
  -- Wait: for v₁ = exp(1.5/N), we can apply dickmanB_sum_eq_and_bound at c = 1.5001, OR use v₁ = exp(1.499 / N) < exp(1.5 / N)!!
  -- Even cleaner: pick v₁' = exp(1.49 / N) so v₁' < exp(1.5 / N) < r₀⁻¹ AND ω / v₁' < exp(-0.49 / N)!
  -- Check: 0.49 / 2 = 0.245 > η0 / 30 = 1 / 11197440! HUGE margin!
  set v₁' : ℝ := Real.exp (1.49 / (N : ℝ))
  have hv₁'_gt1 : 1 < v₁' := Real.one_lt_exp_iff.mpr (by positivity)
  have hv₁'_pos : 0 < v₁' := by linarith
  have hv₁'_lt : v₁' < Real.exp (1.5 / (N : ℝ)) :=
    Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (by norm_num) hNpos)
  have hv₁'_le_r0 : v₁' ≤ r₀⁻¹ := le_trans hv₁'_lt.le hr₀_br.le
  have hDick_v1 := dickmanB_sum_eq_and_bound N (by omega) (c := 1.5) (by norm_num) hv₁'_gt1 hv₁'_lt
  have hDick_v1_ub : 1 + ∑' m : ℕ, dickmanB N m * v₁' ^ m ≤ 16000 := by
    have h1 := tail_mvt_const_lt_16000
    have h2 : (1 : ℝ) + 1.5 + 1.5 * Real.exp 1.5 = 2.5 + 1.5 * Real.exp 1.5 := by ring
    rw [h2] at hDick_v1
    linarith [hDick_v1.2.1, hDick_v1.2.2]
  obtain ⟨hS_v1_abs, hS_v1_le⟩ := weighted_bFull_sub_dTilde_bound N hN hr₀_pos hv₁'_pos hv₁'_le_r0
    (by norm_num) hDick_v1.1 hDick_v1_ub dTilde hd_supp hd_pos' hd_lt_inv H hH_van hH_summ
  have hS_v1_bound : (∑' j : ℕ, if N + 1 ≤ j then |bFull j - dTilde j| * v₁' ^ j else 0) ≤ 16000 * 1.01 := by
    have hmul : (16000 : ℝ) * (1 + weightedL1Norm H r₀) ≤ 16000 * 1.01 := by linarith
    linarith
  -- Summability of signed series (bFull j - dTilde j) * ω^j
  have hS_ω_signed : Summable (fun j : ℕ => if N + 1 ≤ j then (bFull j - dTilde j) * ω ^ j else 0) := by
    refine Summable.of_norm ?_
    have hnorm : (fun j : ℕ => ‖if N + 1 ≤ j then (bFull j - dTilde j) * ω ^ j else 0‖) =
        fun j => if N + 1 ≤ j then |bFull j - dTilde j| * ω ^ j else 0 := by
      ext j; split_ifs
      · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hω_pos j)]
      · simp
    rwa [hnorm]
  -- Now fix m ≥ 32 * N and split at M = m / 2
  intro m hm
  set M : ℕ := m / 2
  have hM_ge : 16 * N ≤ M := by omega
  have hM_lt_m : M < m := by omega
  -- Rewrite Cmain = ∑_{j=N+1}^m c_j EX⁻¹ + ∑_{j > m} c_j EX⁻¹
  set c : ℕ → ℝ := fun j => if N + 1 ≤ j then (bFull j - dTilde j) * ω ^ j else 0
  have hCmain_split :
      Cmain = (∑ j ∈ Finset.Icc (N + 1) m, c j * EX⁻¹) +
        (∑' k : ℕ, c (k + (m + 1)) * EX⁻¹) := by
    dsimp only [Cmain]
    rw [← hS_ω_signed.sum_add_tsum_nat_add (m + 1), mul_add, Finset.mul_sum, ← tsum_mul_left]
    congr 1
    · rw [show ∑ j ∈ Finset.range (m + 1), EX⁻¹ * c j = ∑ j ∈ Finset.Icc (N + 1) m, c j * EX⁻¹ by
        symm
        calc
          ∑ j ∈ Finset.Icc (N + 1) m, c j * EX⁻¹
              = ∑ j ∈ Finset.Icc (N + 1) m, EX⁻¹ * c j := by refine Finset.sum_congr rfl fun j _ => by ring
          _ = ∑ j ∈ Finset.range (m + 1), EX⁻¹ * c j := by
                refine Finset.sum_subset ?_ ?_
                · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
                · intro j hj hnot
                  rw [Finset.mem_range] at hj; rw [Finset.mem_Icc] at hnot
                  have hlt : ¬ N + 1 ≤ j := by omega
                  simp only [c, hlt, ↓reduceIte, mul_zero]]
    · refine tsum_congr fun k => by ring
  have hym_eq : y m = ∑ j ∈ Finset.Icc (N + 1) m, c j * renewalSeq N p (m - j) := by
    rw [hy_def m]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    simp only [c, hj.1, ↓reduceIte]
  have hdiff_split :
      y m - Cmain =
        (∑ j ∈ Finset.Icc (N + 1) M, c j * (renewalSeq N p (m - j) - EX⁻¹)) +
        ((∑ j ∈ Finset.Icc (M + 1) m, c j * (renewalSeq N p (m - j) - EX⁻¹)) -
          ∑' k : ℕ, c (k + (m + 1)) * EX⁻¹) := by
    rw [hym_eq, hCmain_split]
    have hIcc_split : Finset.Icc (N + 1) m = Finset.Icc (N + 1) M ∪ Finset.Icc (M + 1) m := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc (N + 1) M) (Finset.Icc (M + 1) m) := by
      rw [Finset.disjoint_left]; intro j h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
    have hsub :
        (∑ j ∈ Finset.Icc (N + 1) m, c j * renewalSeq N p (m - j)) -
          ∑ j ∈ Finset.Icc (N + 1) m, c j * EX⁻¹ =
        ∑ j ∈ Finset.Icc (N + 1) m, c j * (renewalSeq N p (m - j) - EX⁻¹) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have h2 : ∑ j ∈ Finset.Icc (N + 1) m, c j * (renewalSeq N p (m - j) - EX⁻¹) =
        (∑ j ∈ Finset.Icc (N + 1) M, c j * (renewalSeq N p (m - j) - EX⁻¹)) +
        (∑ j ∈ Finset.Icc (M + 1) m, c j * (renewalSeq N p (m - j) - EX⁻¹)) := by
      rw [hIcc_split, Finset.sum_union hdisj]
    linarith
  set decay : ℝ := Real.exp (-(η0 * (m : ℝ)) / (30 * (N : ℝ)))
  -- Head bound: |∑_{j=N+1}^M c_j (u_{m-j} - EX⁻¹)| ≤ 34 * decay
  have hHead :
      |∑ j ∈ Finset.Icc (N + 1) M, c j * (renewalSeq N p (m - j) - EX⁻¹)| ≤ 34 * decay := by
    have hterm_head : ∀ j ∈ Finset.Icc (N + 1) M,
        |c j * (renewalSeq N p (m - j) - EX⁻¹)| ≤ |c j| * ((4 / (N : ℝ)) * decay) := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have h1 := hA2 (m - j) (by omega)
      have hpow_exp : (1 - η0) ^ ((m - j - 1) / (7 * N + 1)) ≤ decay := by
        set q : ℕ := (m - j - 1) / (7 * N + 1)
        have h1m : 1 - η0 ≤ Real.exp (-η0) := by
          have := Real.add_one_le_exp (-η0); linarith
        have h1m_nn : 0 ≤ 1 - η0 := by dsimp only [η0]; norm_num
        have hq_ge : (m : ℝ) / (30 * (N : ℝ)) ≤ (q : ℝ) := by
          -- Show m ≤ 30 * N * q in ℕ
          have hrem : m - j - 1 ≤ q * (7 * N + 1) + (7 * N) := by
            have hdiv := Nat.div_add_mod (m - j - 1) (7 * N + 1)
            have hmod := Nat.mod_lt (m - j - 1) (show 0 < 7 * N + 1 by omega)
            have hcomm : (7 * N + 1) * q = q * (7 * N + 1) := mul_comm _ _
            have hdiv' : q * (7 * N + 1) + (m - j - 1) % (7 * N + 1) = m - j - 1 := by
              rw [← hcomm]; exact hdiv
            omega
          have hm_sub : M ≤ m - j := by omega
          have hnat : m * (7 * N + 1) ≤ 30 * N * (q * (7 * N + 1)) := by
            have h2M : m ≤ 2 * M + 1 := by omega
            have hstep1 : M ≤ q * (7 * N + 1) + 7 * N + 1 := by omega
            nlinarith [hN, hM_ge, h2M, hstep1]
          have hnat2 : m ≤ 30 * N * q := by
            have hpos7 : 0 < 7 * N + 1 := by omega
            have hnat' : m * (7 * N + 1) ≤ (30 * N * q) * (7 * N + 1) := by
              calc m * (7 * N + 1) ≤ 30 * N * (q * (7 * N + 1)) := hnat
              _ = (30 * N * q) * (7 * N + 1) := by ring
            exact Nat.le_of_mul_le_mul_right hnat' hpos7
          have hR : (m : ℝ) ≤ 30 * (N : ℝ) * (q : ℝ) := by exact_mod_cast hnat2
          rw [div_le_iff₀ (by positivity)]; linarith
        calc
          (1 - η0) ^ q ≤ (Real.exp (-η0)) ^ q := pow_le_pow_left₀ h1m_nn h1m q
          _ = Real.exp ((q : ℝ) * (-η0)) := (Real.exp_nat_mul (-η0) q).symm
          _ ≤ decay := by
                refine Real.exp_le_exp.mpr ?_
                have hmul := mul_le_mul_of_nonneg_left hq_ge (by dsimp only [η0]; positivity : (0 : ℝ) ≤ η0)
                have hL : (q : ℝ) * (-η0) = -(η0 * (q : ℝ)) := by ring
                have hR : -(η0 * (m : ℝ)) / (30 * (N : ℝ)) = -(η0 * ((m : ℝ) / (30 * (N : ℝ)))) := by ring
                rw [hL, hR]
                exact neg_le_neg hmul
      exact le_trans h1 (mul_le_mul_of_nonneg_left hpow_exp (by positivity))
    calc
      |∑ j ∈ Finset.Icc (N + 1) M, c j * (renewalSeq N p (m - j) - EX⁻¹)|
          ≤ ∑ j ∈ Finset.Icc (N + 1) M, |c j * (renewalSeq N p (m - j) - EX⁻¹)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.Icc (N + 1) M, |c j| * ((4 / (N : ℝ)) * decay) :=
            Finset.sum_le_sum hterm_head
      _ = (∑ j ∈ Finset.Icc (N + 1) M, |c j|) * ((4 / (N : ℝ)) * decay) := by rw [← Finset.sum_mul]
      _ ≤ 116 * ((4 / (N : ℝ)) * decay) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hc_abs : ∀ j : ℕ, |c j| = if N + 1 ≤ j then |bFull j - dTilde j| * ω ^ j else 0 := by
              intro j; dsimp only [c]; split_ifs
              · rw [abs_mul, abs_of_pos (pow_pos hω_pos j)]
              · simp
            simp_rw [hc_abs]
            exact le_trans (hS_ω_abs.sum_le_tsum (Finset.Icc (N + 1) M) (fun j _ => by split_ifs <;> positivity)) hS_ω_116
      _ ≤ 34 * decay := by
            have h1 : 116 * (4 / (N : ℝ)) ≤ 34 := by
              rw [mul_div_assoc', div_le_iff₀ hNpos]; linarith
            calc
              116 * ((4 / (N : ℝ)) * decay) = (116 * (4 / (N : ℝ))) * decay := by ring
              _ ≤ 34 * decay := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  -- Tail bound: ≤ 34000 * decay
  have hTail :
      |(∑ j ∈ Finset.Icc (M + 1) m, c j * (renewalSeq N p (m - j) - EX⁻¹)) -
        ∑' k : ℕ, c (k + (m + 1)) * EX⁻¹| ≤ 34000 * decay := by
    have hratio : (ω / v₁') ^ (M + 1) ≤ decay := by
      have hdiv : ω / v₁' ≤ Real.exp (-0.49 / (N : ℝ)) := by
        have h1 : ω / v₁' ≤ Real.exp (1 / (N : ℝ)) / Real.exp (1.49 / (N : ℝ)) :=
          div_le_div_of_nonneg_right hω_hi.le hv₁'_pos.le
        rw [← Real.exp_sub] at h1
        have heq : 1 / (N : ℝ) - 1.49 / (N : ℝ) = -0.49 / (N : ℝ) := by ring
        rwa [heq] at h1
      calc
        (ω / v₁') ^ (M + 1) ≤ (Real.exp (-0.49 / (N : ℝ))) ^ (M + 1) :=
          pow_le_pow_left₀ (by positivity) hdiv (M + 1)
        _ = Real.exp (((M + 1 : ℕ) : ℝ) * (-0.49 / (N : ℝ))) := (Real.exp_nat_mul _ (M + 1)).symm
        _ ≤ decay := by
              refine Real.exp_le_exp.mpr ?_
              have hM2 : (m : ℝ) ≤ 2 * ((M + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ 2 * (M + 1))
              have h_eta : η0 / 30 ≤ 0.49 / 2 := by dsimp only [η0]; norm_num
              have h1 : (η0 * (m : ℝ)) / (30 * (N : ℝ)) ≤ 0.49 * ((M + 1 : ℕ) : ℝ) / (N : ℝ) := by
                have h30 : (0 : ℝ) < 30 * (N : ℝ) := by positivity
                rw [div_le_div_iff₀ h30 hNpos]
                have h_e : η0 * (m : ℝ) ≤ (0.49 / 2 * 30) * (2 * ((M + 1 : ℕ) : ℝ)) := by
                  have hη_le : η0 ≤ 0.49 / 2 * 30 := by dsimp only [η0]; norm_num
                  exact mul_le_mul hη_le hM2 (Nat.cast_nonneg m) (by norm_num)
                have hmul := mul_le_mul_of_nonneg_right h_e hNpos.le
                linarith [show (0.49 / 2 * 30) * (2 * ((M + 1 : ℕ) : ℝ)) * (N : ℝ) =
                  0.49 * ((M + 1 : ℕ) : ℝ) * (30 * (N : ℝ)) by ring]
              have h2 : ((M + 1 : ℕ) : ℝ) * (-0.49 / (N : ℝ)) = -(0.49 * ((M + 1 : ℕ) : ℝ) / (N : ℝ)) := by ring
              have h3 : -(η0 * (m : ℝ)) / (30 * (N : ℝ)) = -((η0 * (m : ℝ)) / (30 * (N : ℝ))) := neg_div _ _
              linarith
    have hratio_lt1 : ω / v₁' ≤ 1 := by
      have h1 : ω ≤ v₁' := le_trans hω_hi.le (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by norm_num) hNpos.le))
      exact (div_le_one hv₁'_pos).mpr h1
    have hc_le_v1 : ∀ j : ℕ, M + 1 ≤ j →
        |c j| ≤ decay * (if N + 1 ≤ j then |bFull j - dTilde j| * v₁' ^ j else 0) := by
      intro j hj
      have hjN : N + 1 ≤ j := by omega
      simp only [c, hjN, ↓reduceIte, abs_mul, abs_of_pos (pow_pos hω_pos j)]
      have hpow_split : ω ^ j = (ω / v₁') ^ j * v₁' ^ j := by
        rw [div_pow, div_mul_cancel₀ _ (pow_pos hv₁'_pos j).ne']
      have hpow_le : (ω / v₁') ^ j ≤ (ω / v₁') ^ (M + 1) :=
        pow_le_pow_of_le_one (by positivity) hratio_lt1 hj
      calc
        |bFull j - dTilde j| * ω ^ j
            = (ω / v₁') ^ j * (|bFull j - dTilde j| * v₁' ^ j) := by rw [hpow_split]; ring
        _ ≤ (ω / v₁') ^ (M + 1) * (|bFull j - dTilde j| * v₁' ^ j) :=
              mul_le_mul_of_nonneg_right hpow_le (by positivity)
        _ ≤ decay * (|bFull j - dTilde j| * v₁' ^ j) :=
              mul_le_mul_of_nonneg_right hratio (by positivity)
    have hc_abs_sum : Summable (fun j : ℕ => |c j|) := by
      have hEq : (fun j : ℕ => |c j|) = fun j => if N + 1 ≤ j then |bFull j - dTilde j| * ω ^ j else 0 := by
        ext j; dsimp only [c]; split_ifs
        · rw [abs_mul, abs_of_pos (pow_pos hω_pos j)]
        · simp
      rw [hEq]; exact hS_ω_abs
    exact lemma_A_3_tail_bound N m M rfl c
      (fun j => if N + 1 ≤ j then |bFull j - dTilde j| * v₁' ^ j else 0)
      (renewalSeq N p) EX⁻¹ decay (inv_pos.mpr hEX_pos) hEX_inv_le1 (Real.exp_pos _)
      hu_nn hu_le1 (fun j => by split_ifs <;> positivity)
      hS_ω_signed hc_abs_sum hS_v1_abs hS_v1_bound hc_le_v1
  -- Final assembly: 34 + 34000 < 35000
  rw [hdiff_split]
  have htri := abs_add_le
    (∑ j ∈ Finset.Icc (N + 1) M, c j * (renewalSeq N p (m - j) - EX⁻¹))
    ((∑ j ∈ Finset.Icc (M + 1) m, c j * (renewalSeq N p (m - j) - EX⁻¹)) -
      ∑' k : ℕ, c (k + (m + 1)) * EX⁻¹)
  have hdecay_pos : 0 < decay := Real.exp_pos _
  linarith

end BoyleHandelman.Proofs
