/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import BoyleHandelman.Proofs.SizeBoundCore
import all BoyleHandelman.Defs.Basic
import all BoyleHandelman.Defs.Construction
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace BoyleHandelman.Proofs

open BoyleHandelman

/-! ### Part 1: Elementary real & logarithmic inequalities for Section 4.2/4.3 -/

private lemma log_42000_gt : (10.644 : ℝ) < Real.log 42000 := by
  have he10_lt : Real.exp 10 < 22026.5 := by
    have h1 := Real.exp_one_lt_d9
    have h10 : Real.exp 10 = (Real.exp 1) ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h10]
    have hpow : (Real.exp 1) ^ 10 < (2.7182818286 : ℝ) ^ 10 :=
      pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
    have hnum : (2.7182818286 : ℝ) ^ 10 < 22026.5 := by norm_num
    linarith
  have hq_gt : (1.90679 : ℝ) < 42000 / Real.exp 10 := by
    rw [lt_div_iff₀ (Real.exp_pos 10)]; linarith
  have hlog_q : (0.644 : ℝ) < Real.log 1.90679 := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 / 1.90679 by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num)] at h1
    linarith [Real.log_two_gt_d9]
  have hlog_42k : Real.log 42000 = 10 + Real.log (42000 / Real.exp 10) := by
    rw [Real.log_div (by norm_num) (Real.exp_pos 10).ne', Real.log_exp]; ring
  have hmono : Real.log 1.90679 < Real.log (42000 / Real.exp 10) :=
    Real.log_lt_log (by norm_num) hq_gt
  linarith

private lemma log_five_fourths_lt : Real.log (5 / 4 : ℝ) < 0.224 := by
  have hexp : (5 / 4 : ℝ) < Real.exp 0.224 := by
    have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.224 by norm_num) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial, Nat.cast_one, pow_zero, pow_one] at hsum
    linarith [show (1 : ℝ) / 1 + 0.224 / 1 + 0.224 ^ 2 / 2 + 0.224 ^ 3 / 6 > 5 / 4 by norm_num]
  rw [← Real.log_exp 0.224]
  exact Real.log_lt_log (by norm_num) hexp

private lemma rpow_21000_056_le : (21000 : ℝ) ^ (0.56 : ℝ) ≤ 263.4 := by
  have h25 : ((21000 : ℝ) ^ (0.56 : ℝ)) ^ (25 : ℕ) ≤ (263.4 : ℝ) ^ (25 : ℕ) := by
    conv_lhs => rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have hexp : (0.56 : ℝ) * ((25 : ℕ) : ℝ) = ((14 : ℕ) : ℝ) := by norm_num
    rw [hexp, Real.rpow_natCast]
    norm_num
  by_contra hlt
  push Not at hlt
  have := pow_lt_pow_left₀ hlt (by norm_num) (by norm_num : 25 ≠ 0)
  linarith

private lemma two_rpow_156_gt : (2.94 : ℝ) < (2 : ℝ) ^ (1.56 : ℝ) := by
  have h25 : (2.94 : ℝ) ^ (25 : ℕ) < ((2 : ℝ) ^ (1.56 : ℝ)) ^ (25 : ℕ) := by
    conv_rhs => rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have hexp : (1.56 : ℝ) * ((25 : ℕ) : ℝ) = ((39 : ℕ) : ℝ) := by norm_num
    rw [hexp, Real.rpow_natCast]
    norm_num
  by_contra hle
  push Not at hle
  have := pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) hle 25
  linarith

private lemma sum_geom_rpow_le {r₀ : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt1 : r₀ < 1) (N : ℕ) :
    ∑ d ∈ Finset.Icc 1 N, r₀⁻¹ ^ (2 * d) ≤ r₀⁻¹ ^ (2 * N) / (1 - r₀ ^ 2) := by
  rcases N with _ | N
  · simp
    rw [abs_of_pos hr₀_pos]
    exact hr₀_lt1.le
  · have hfactor : ∑ d ∈ Finset.Icc 1 (N + 1), r₀⁻¹ ^ (2 * d) =
        r₀⁻¹ ^ (2 * (N + 1)) * ∑ j ∈ Finset.range (N + 1), (r₀ ^ 2) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun d _ => N + 1 - d) ?_ ?_ ?_ ?_
      · intro d hd; rw [Finset.mem_Icc] at hd; rw [Finset.mem_range]; omega
      · intro a ha b hb h; rw [Finset.mem_Icc] at ha hb; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨N + 1 - j, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro d hd; rw [Finset.mem_Icc] at hd
        have h1 : 2 * (N + 1) = 2 * d + 2 * (N + 1 - d) := by omega
        have hcancel : r₀⁻¹ ^ (2 * (N + 1 - d)) * (r₀ ^ 2) ^ (N + 1 - d) = 1 := by
          rw [← pow_mul, ← mul_pow, inv_mul_cancel₀ hr₀_pos.ne', one_pow]
        rw [h1, pow_add, mul_assoc, hcancel, mul_one]
    rw [hfactor]
    have hgeom : ∑ j ∈ Finset.range (N + 1), (r₀ ^ 2) ^ j ≤ 1 / (1 - r₀ ^ 2) := by
      have hsq_lt : r₀ ^ 2 < 1 := by nlinarith
      have hsum := geom_sum_eq (ne_of_lt hsq_lt) (N + 1)
      rw [hsum]
      have h1 : ((r₀ ^ 2) ^ (N + 1) - 1) / (r₀ ^ 2 - 1) = (1 - (r₀ ^ 2) ^ (N + 1)) / (1 - r₀ ^ 2) := by
        have hne : r₀ ^ 2 - 1 ≠ 0 := by linarith
        have hne' : 1 - r₀ ^ 2 ≠ 0 := by linarith
        field_simp; ring
      rw [h1]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (sq_nonneg r₀) (N + 1)]) (by linarith)
    calc
      r₀⁻¹ ^ (2 * (N + 1)) * ∑ j ∈ Finset.range (N + 1), (r₀ ^ 2) ^ j
          ≤ r₀⁻¹ ^ (2 * (N + 1)) * (1 / (1 - r₀ ^ 2)) :=
            mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = r₀⁻¹ ^ (2 * (N + 1)) / (1 - r₀ ^ 2) := by ring

/-- Convexity of `exp` gives `(1 - α) + α * τ ≥ τ ^ α` whenever `τ > 0` and `α ∈ [0, 1]`. -/
private lemma exp_alpha_log_le_convex {α τ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hτ : 0 < τ) :
    Real.exp (α * Real.log τ) ≤ (1 - α) + α * τ := by
  set c : ℝ := Real.exp (α * Real.log τ)
  have hc_pos : 0 < c := Real.exp_pos _
  have h1 : 1 - α * Real.log τ ≤ c⁻¹ := by
    have := Real.add_one_le_exp (-(α * Real.log τ))
    rw [Real.exp_neg] at this; linarith
  have h2 : 1 + (1 - α) * Real.log τ ≤ τ * c⁻¹ := by
    have := Real.add_one_le_exp ((1 - α) * Real.log τ)
    have hEq : Real.exp ((1 - α) * Real.log τ) = τ * c⁻¹ := by
      dsimp only [c]
      rw [show (1 - α) * Real.log τ = Real.log τ + -(α * Real.log τ) by ring,
        Real.exp_add, Real.exp_log hτ, Real.exp_neg]
    linarith
  have hm1 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 - α by linarith)
  have hm2 := mul_le_mul_of_nonneg_left h2 hα0
  have hcomb : (1 : ℝ) ≤ ((1 - α) + α * τ) * c⁻¹ := by
    have hL : (1 - α) * (1 - α * Real.log τ) + α * (1 + (1 - α) * Real.log τ) = 1 := by ring
    have hR : (1 - α) * c⁻¹ + α * (τ * c⁻¹) = ((1 - α) + α * τ) * c⁻¹ := by ring
    linarith
  have hmul := mul_le_mul_of_nonneg_right hcomb hc_pos.le
  rw [one_mul, mul_assoc, inv_mul_cancel₀ hc_pos.ne', mul_one] at hmul
  exact hmul

private lemma log_le_div_e {x : ℝ} (hx : 0 < x) : Real.log x ≤ x / Real.exp 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx (Real.exp_pos 1))
  rw [Real.log_div hx.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
  linarith

/-! ### Part 2: Theorem 2 explicit dimension bound (eq. (1.1)) -/

/-- Helper 1 for explicit bound arithmetic: geometric sum, harmonic number, and `2 * Mstar`. -/
private lemma explicit_bound_r0_and_Mstar
    (k N : ℕ) (hk : 2 ≤ k) (hN_ge14 : 14 ≤ N)
    (G : ℝ) (hG_pos : 0 < G) (hG_lt1 : G < 1)
    (hN_lt_real : (N : ℝ) < (5 / (4 * G)) * Real.log (21000 * (k : ℝ) / G) + 1)
    (hN_le_135 : (N : ℝ) ≤ (1.35 / G) * Real.log (21000 * (k : ℝ) / G))
    (hLlog_gt : (10.644 : ℝ) < Real.log (21000 * (k : ℝ) / G)) :
    let r₀ : ℝ := 1 - G / 5
    let δ : ℝ := G / 2
    let Llog : ℝ := Real.log (21000 * (k : ℝ) / G)
    let η0 : ℝ := 1 / 373248
    let Mstar : ℕ := max (32 * N)
      ⌈(30 * (N : ℝ) / η0) *
        (12 + 4 * (k : ℝ) + ((k : ℝ) + 2) * Real.log (N : ℝ) + ((k : ℝ) - 1) * Real.log (1 / δ))⌉₊
    (∑ d ∈ Finset.Icc 1 N, r₀⁻¹ ^ (2 * d) ≤ (3 / G) * (412 * ((k : ℝ) / G) ^ (0.56 : ℝ))) ∧
    harmonicNum N < 1.1 * Llog ∧
    2 * (Mstar : ℝ) ≤ (0.43e8 : ℝ) * ((k : ℝ) / G) ^ (2.56 : ℝ) * Llog ^ 2 := by
  dsimp only
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  set r₀ : ℝ := 1 - G / 5
  set δ : ℝ := G / 2
  set Llog : ℝ := Real.log (21000 * (k : ℝ) / G)
  have hr₀_gt : (4 / 5 : ℝ) < r₀ := by dsimp only [r₀]; linarith
  have hr₀_pos : 0 < r₀ := by linarith
  have hr₀_lt1 : r₀ < 1 := by dsimp only [r₀]; linarith
  set η0 : ℝ := 1 / 373248
  set Mstar : ℕ := max (32 * N)
    ⌈(30 * (N : ℝ) / η0) *
      (12 + 4 * (k : ℝ) + ((k : ℝ) + 2) * Real.log (N : ℝ) + ((k : ℝ) - 1) * Real.log (1 / δ))⌉₊
  have hkG_ge2 : (2 : ℝ) ≤ (k : ℝ) / G := by rw [le_div_iff₀ hG_pos]; nlinarith
  have hr₀_pow : r₀⁻¹ ^ (2 * N) ≤ 412 * ((k : ℝ) / G) ^ (0.56 : ℝ) := by
    have hr₀_lb : Real.exp (G * Real.log (4 / 5 : ℝ)) ≤ r₀ := by
      have h := exp_alpha_log_le_convex hG_pos.le hG_lt1.le (show (0 : ℝ) < 4 / 5 by norm_num)
      have heq : (1 - G) + G * (4 / 5 : ℝ) = r₀ := by dsimp only [r₀]; ring
      linarith
    have hinv_ub : r₀⁻¹ ≤ Real.exp (G * Real.log (5 / 4 : ℝ)) := by
      have hneg : G * Real.log (4 / 5 : ℝ) = -(G * Real.log (5 / 4 : ℝ)) := by
        rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]; ring
      rw [hneg, Real.exp_neg] at hr₀_lb
      exact (inv_le_iff_one_le_mul₀ hr₀_pos).mpr (by
        have h1 := mul_le_mul_of_nonneg_left hr₀_lb (Real.exp_pos (G * Real.log (5 / 4 : ℝ))).le
        rw [mul_inv_cancel₀ (Real.exp_pos _).ne'] at h1; linarith)
    have h2GN : 2 * (N : ℝ) * G ≤ (5 / 2 : ℝ) * Llog + 2 := by
      have h1 := mul_le_mul_of_nonneg_right hN_lt_real.le (show 0 ≤ 2 * G by positivity)
      have h2 : (5 / (4 * G) * Llog + 1) * (2 * G) = (5 / 2 : ℝ) * Llog + 2 * G := by field_simp; ring
      linarith
    have hlog54_pos : 0 < Real.log (5 / 4 : ℝ) := Real.log_pos (by norm_num)
    have h2N_exp : r₀⁻¹ ^ (2 * N) ≤ (5 / 4 : ℝ) ^ 2 * (21000 * (k : ℝ) / G) ^ (0.56 : ℝ) := by
      calc
        r₀⁻¹ ^ (2 * N) ≤ (Real.exp (G * Real.log (5 / 4 : ℝ))) ^ (2 * N) :=
            pow_le_pow_left₀ (inv_nonneg.mpr hr₀_pos.le) hinv_ub (2 * N)
        _ = Real.exp ((2 * (N : ℝ) * G) * Real.log (5 / 4 : ℝ)) := by
            rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        _ ≤ Real.exp (((5 / 2 : ℝ) * Llog + 2) * Real.log (5 / 4 : ℝ)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h2GN hlog54_pos.le)
        _ = Real.exp (2 * Real.log (5 / 4 : ℝ)) * Real.exp (((5 / 2 : ℝ) * Real.log (5 / 4 : ℝ)) * Llog) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ (5 / 4 : ℝ) ^ 2 * Real.exp (0.56 * Llog) := by
            have h1 : Real.exp (2 * Real.log (5 / 4 : ℝ)) = (5 / 4 : ℝ) ^ 2 := by
              rw [show (2 : ℝ) * Real.log (5 / 4 : ℝ) = ((2 : ℕ) : ℝ) * Real.log (5 / 4 : ℝ) by norm_num,
                Real.exp_nat_mul, Real.exp_log (by norm_num)]
            have h2 : ((5 / 2 : ℝ) * Real.log (5 / 4 : ℝ)) * Llog ≤ 0.56 * Llog := by
              refine mul_le_mul_of_nonneg_right ?_ (by linarith)
              linarith [log_five_fourths_lt]
            rw [h1]
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) (by norm_num)
        _ = (5 / 4 : ℝ) ^ 2 * (21000 * (k : ℝ) / G) ^ (0.56 : ℝ) := by
            congr 1; rw [Real.rpow_def_of_pos (by positivity)]; congr 1; ring
    have hsplit : (21000 * (k : ℝ) / G) ^ (0.56 : ℝ) = (21000 : ℝ) ^ (0.56 : ℝ) * ((k : ℝ) / G) ^ (0.56 : ℝ) := by
      rw [mul_div_assoc, Real.mul_rpow (by norm_num) (by positivity)]
    rw [hsplit] at h2N_exp
    have h412 : (5 / 4 : ℝ) ^ 2 * (21000 : ℝ) ^ (0.56 : ℝ) ≤ 412 := by
      linarith [rpow_21000_056_le]
    calc
      r₀⁻¹ ^ (2 * N) ≤ (5 / 4 : ℝ) ^ 2 * ((21000 : ℝ) ^ (0.56 : ℝ) * ((k : ℝ) / G) ^ (0.56 : ℝ)) := h2N_exp
      _ = ((5 / 4 : ℝ) ^ 2 * (21000 : ℝ) ^ (0.56 : ℝ)) * ((k : ℝ) / G) ^ (0.56 : ℝ) := by ring
      _ ≤ 412 * ((k : ℝ) / G) ^ (0.56 : ℝ) :=
          mul_le_mul_of_nonneg_right h412 (Real.rpow_nonneg (by positivity) _)
  have hsum_r0 : ∑ d ∈ Finset.Icc 1 N, r₀⁻¹ ^ (2 * d) ≤ (3 / G) * (412 * ((k : ℝ) / G) ^ (0.56 : ℝ)) := by
    have h1 := sum_geom_rpow_le hr₀_pos hr₀_lt1 N
    have h1r0 : G / 3 ≤ 1 - r₀ ^ 2 := by
      have hfac : 1 - r₀ ^ 2 = (G / 5) * (2 - G / 5) := by dsimp only [r₀]; ring
      have h2 : (5 / 3 : ℝ) ≤ 2 - G / 5 := by linarith
      rw [hfac]
      have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ G / 5 by positivity)
      linarith
    calc
      ∑ d ∈ Finset.Icc 1 N, r₀⁻¹ ^ (2 * d)
          ≤ r₀⁻¹ ^ (2 * N) / (1 - r₀ ^ 2) := h1
      _ ≤ (412 * ((k : ℝ) / G) ^ (0.56 : ℝ)) / (G / 3) :=
          div_le_div₀ (by positivity) hr₀_pow (by positivity) h1r0
      _ = (3 / G) * (412 * ((k : ℝ) / G) ^ (0.56 : ℝ)) := by ring
  have hlogN_lt : Real.log (N : ℝ) < 1.001 * Llog := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have h1 : (N : ℝ) ≤ (21000 * (k : ℝ) / G) * (1.35 * Llog / 42000) := by
      have hmul : (21000 * (k : ℝ) / G) * (1.35 * Llog / 42000) = ((k : ℝ) / 2) * ((1.35 / G) * Llog) := by ring
      rw [hmul]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) / 2 := by linarith
      have hm := mul_le_mul_of_nonneg_right hk1 (show (0 : ℝ) ≤ (1.35 / G) * Llog by positivity)
      linarith
    have hlog1 : Real.log (N : ℝ) ≤ Llog + Real.log (1.35 * Llog / 42000) := by
      calc
        Real.log (N : ℝ) ≤ Real.log ((21000 * (k : ℝ) / G) * (1.35 * Llog / 42000)) :=
            Real.log_le_log hN_pos h1
        _ = Llog + Real.log (1.35 * Llog / 42000) :=
            Real.log_mul (by positivity) (by positivity)
    have hlog2 : Real.log (1.35 * Llog / 42000) < 0.001 * Llog := by
      have hdiv := log_le_div_e (show (0 : ℝ) < 1.35 * Llog / 42000 by positivity)
      have he2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hbound : 1.35 * Llog / 42000 / Real.exp 1 < 0.001 * Llog := by
        rw [div_lt_iff₀ (Real.exp_pos 1)]
        have hm := mul_lt_mul_of_pos_left he2 (show (0 : ℝ) < 0.001 * Llog by positivity)
        linarith
      linarith
    linarith
  have hHN_lt : harmonicNum N < 1.1 * Llog := by
    have := harmonicNum_le_one_add_log N (by omega)
    linarith
  have hlog_inv_δ : Real.log (1 / δ) < Llog := by
    refine Real.log_lt_log (by dsimp only [δ]; positivity) ?_
    dsimp only [δ]
    rw [one_div_div, div_lt_div_iff₀ hG_pos hG_pos]
    have hm := mul_lt_mul_of_pos_right (show (2 : ℝ) < 21000 * (k : ℝ) by linarith) hG_pos
    linarith
  have hkG_pow : (k : ℝ) / G ≤ (1 / 2.94 : ℝ) * ((k : ℝ) / G) ^ (2.56 : ℝ) := by
    have hpow_ge : (2.94 : ℝ) ≤ ((k : ℝ) / G) ^ (1.56 : ℝ) :=
      le_trans two_rpow_156_gt.le (Real.rpow_le_rpow (by norm_num) hkG_ge2 (by norm_num))
    have hsplit : ((k : ℝ) / G) ^ (2.56 : ℝ) = ((k : ℝ) / G) * ((k : ℝ) / G) ^ (1.56 : ℝ) := by
      conv_lhs => rw [show (2.56 : ℝ) = 1 + 1.56 by norm_num, Real.rpow_add (by positivity), Real.rpow_one]
    rw [hsplit]
    have hm := mul_le_mul_of_nonneg_left hpow_ge (show (0 : ℝ) ≤ (k : ℝ) / G by positivity)
    linarith
  have h2Mstar : 2 * (Mstar : ℝ) ≤ (0.43e8 : ℝ) * ((k : ℝ) / G) ^ (2.56 : ℝ) * Llog ^ 2 := by
    have hbrack : 12 + 4 * (k : ℝ) + ((k : ℝ) + 2) * Real.log (N : ℝ) + ((k : ℝ) - 1) * Real.log (1 / δ) <
        3.5 * (k : ℝ) * Llog := by
      have h1 : ((k : ℝ) + 2) * Real.log (N : ℝ) < ((k : ℝ) + 2) * (1.001 * Llog) :=
        mul_lt_mul_of_pos_left hlogN_lt (by positivity)
      have h2 : ((k : ℝ) - 1) * Real.log (1 / δ) < ((k : ℝ) - 1) * Llog :=
        mul_lt_mul_of_pos_left hlog_inv_δ (by linarith)
      have h12 : 12 + 4 * (k : ℝ) < 0.99 * (k : ℝ) * Llog := by
        have ha : 12 + 4 * (k : ℝ) ≤ 10 * (k : ℝ) := by linarith
        have hb : 10 * (k : ℝ) < 0.99 * (k : ℝ) * Llog := by
          have := mul_lt_mul_of_pos_left hLlog_gt (show (0 : ℝ) < 0.99 * (k : ℝ) by positivity)
          linarith
        linarith
      have h3 : ((k : ℝ) + 2) * (1.001 * Llog) + ((k : ℝ) - 1) * Llog ≤ 2.502 * (k : ℝ) * Llog := by
        have hcoeff : (k : ℝ) * 2.001 + 1.002 ≤ 2.502 * (k : ℝ) := by linarith
        have hmul := mul_le_mul_of_nonneg_right hcoeff (by linarith : (0 : ℝ) ≤ Llog)
        linarith [show ((k : ℝ) + 2) * (1.001 * Llog) + ((k : ℝ) - 1) * Llog = ((k : ℝ) * 2.001 + 1.002) * Llog by ring]
      linarith
    have hbrack_nn : 0 ≤ 12 + 4 * (k : ℝ) + ((k : ℝ) + 2) * Real.log (N : ℝ) + ((k : ℝ) - 1) * Real.log (1 / δ) := by
      have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
      have hlogδ_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by dsimp only [δ]; rw [one_div_div, le_div_iff₀ hG_pos]; linarith)
      have hm1 : 0 ≤ ((k : ℝ) + 2) * Real.log (N : ℝ) := mul_nonneg (by linarith) hlogN_nn
      have hm2 : 0 ≤ ((k : ℝ) - 1) * Real.log (1 / δ) := mul_nonneg (by linarith) hlogδ_nn
      linarith
    have hceil_arg : (30 * (N : ℝ) / η0) *
        (12 + 4 * (k : ℝ) + ((k : ℝ) + 2) * Real.log (N : ℝ) + ((k : ℝ) - 1) * Real.log (1 / δ)) ≤
        (5.3e7 : ℝ) * ((k : ℝ) / G) * Llog ^ 2 := by
      have hN_mul : 30 * (N : ℝ) / η0 ≤ (1.512e7 : ℝ) * (Llog / G) := by
        dsimp only [η0]
        have h1 : 30 * (N : ℝ) / (1 / 373248 : ℝ) = 11197440 * (N : ℝ) := by ring
        rw [h1]
        have h2 : 11197440 * ((1.35 / G) * Llog) = 15116544 * (Llog / G) := by ring
        have h3 := mul_le_mul_of_nonneg_left hN_le_135 (by norm_num : (0 : ℝ) ≤ 11197440)
        have h4 := mul_le_mul_of_nonneg_right (show (15116544 : ℝ) ≤ 1.512e7 by norm_num) (show (0 : ℝ) ≤ Llog / G by positivity)
        linarith
      calc
        (30 * (N : ℝ) / η0) *
            (12 + 4 * (k : ℝ) + ((k : ℝ) + 2) * Real.log (N : ℝ) + ((k : ℝ) - 1) * Real.log (1 / δ))
            ≤ ((1.512e7 : ℝ) * (Llog / G)) * (3.5 * (k : ℝ) * Llog) :=
              mul_le_mul hN_mul hbrack.le hbrack_nn (by positivity)
        _ = (5.292e7 : ℝ) * ((k : ℝ) / G) * Llog ^ 2 := by ring
        _ ≤ (5.3e7 : ℝ) * ((k : ℝ) / G) * Llog ^ 2 := by
              have h := mul_le_mul_of_nonneg_right (show (5.292e7 : ℝ) ≤ 5.3e7 by norm_num) (show 0 ≤ ((k : ℝ) / G) * Llog ^ 2 by positivity)
              linarith
    have hMstar_le : (Mstar : ℝ) ≤ (5.4e7 : ℝ) * ((k : ℝ) / G) * Llog ^ 2 := by
      dsimp only [Mstar]
      rw [Nat.cast_max]
      refine max_le ?_ ?_
      · have : ((32 * N : ℕ) : ℝ) = 32 * (N : ℝ) := by push_cast; ring
        rw [this]
        have h1 : 32 * ((1.35 / G) * Llog) ≤ (5.4e7 : ℝ) * ((k : ℝ) / G) * Llog ^ 2 := by
          have hkL : (20 : ℝ) ≤ (k : ℝ) * Llog := by
            have := mul_le_mul hk2 hLlog_gt.le (by norm_num) (by linarith)
            linarith
          have hLG : 0 ≤ Llog / G := by positivity
          have hm := mul_le_mul_of_nonneg_right (show (43.2 : ℝ) ≤ (5.4e7 : ℝ) * ((k : ℝ) * Llog) by linarith) hLG
          linarith [show 32 * ((1.35 / G) * Llog) = 43.2 * (Llog / G) by ring,
            show (5.4e7 : ℝ) * ((k : ℝ) * Llog) * (Llog / G) = (5.4e7 : ℝ) * ((k : ℝ) / G) * Llog ^ 2 by ring]
        linarith [mul_le_mul_of_nonneg_left hN_le_135 (by norm_num : (0 : ℝ) ≤ 32)]
      · have hceil_lt : (⌈(30 * (N : ℝ) / η0) *
            (12 + 4 * (k : ℝ) + ((k : ℝ) + 2) * Real.log (N : ℝ) + ((k : ℝ) - 1) * Real.log (1 / δ))⌉₊ : ℝ) <
            (30 * (N : ℝ) / η0) *
            (12 + 4 * (k : ℝ) + ((k : ℝ) + 2) * Real.log (N : ℝ) + ((k : ℝ) - 1) * Real.log (1 / δ)) + 1 :=
          Nat.ceil_lt_add_one (mul_nonneg (by dsimp only [η0]; positivity) hbrack_nn)
        have h1_le : (1 : ℝ) ≤ (0.1e7 : ℝ) * ((k : ℝ) / G) * Llog ^ 2 := by
          have hL2 : (100 : ℝ) ≤ Llog ^ 2 := by
            have := pow_le_pow_left₀ (by norm_num) (show (10 : ℝ) ≤ Llog by linarith) 2
            linarith [show (10 : ℝ) ^ 2 = 100 by norm_num]
          have hm := mul_le_mul hkG_ge2 hL2 (by norm_num) (by linarith)
          linarith
        linarith
    have hmul2 : 2 * (Mstar : ℝ) ≤ (1.08e8 : ℝ) * ((k : ℝ) / G) * Llog ^ 2 := by linarith
    have hstep : (1.08e8 : ℝ) * ((k : ℝ) / G) * Llog ^ 2 ≤ (0.43e8 : ℝ) * ((k : ℝ) / G) ^ (2.56 : ℝ) * Llog ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hkG_pow (by norm_num : (0 : ℝ) ≤ 1.08e8)
      have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg Llog)
      have h3 := mul_le_mul_of_nonneg_right (show (1.08e8 : ℝ) * (1 / 2.94) ≤ 0.43e8 by norm_num)
        (show 0 ≤ ((k : ℝ) / G) ^ (2.56 : ℝ) * Llog ^ 2 by positivity)
      linarith
    linarith
  exact ⟨hsum_r0, hHN_lt, h2Mstar⟩

/-- Arithmetic assembly for Theorem 2 explicit dimension bound (eq. (1.1)). -/
private lemma explicit_bound_arith
    (k D SR N : ℕ) (hk : 2 ≤ k) (hN_ge14 : 14 ≤ N)
    (G Mplus : ℝ) (hG_pos : 0 < G) (hG_lt1 : G < 1) (hMplus_pos : 0 < Mplus)
    (hN_lt_real : (N : ℝ) < (5 / (4 * G)) * Real.log (21000 * (k : ℝ) / G) + 1)
    (hN_le_135 : (N : ℝ) ≤ (1.35 / G) * Real.log (21000 * (k : ℝ) / G))
    (hLlog_gt : (10.644 : ℝ) < Real.log (21000 * (k : ℝ) / G))
    (hD_eq :
      let η0 : ℝ := 1 / 373248
      let δ : ℝ := G / 2
      let Mstar : ℕ := max (32 * N)
        ⌈(30 * (N : ℝ) / η0) *
          (12 + 4 * (k : ℝ) + ((k : ℝ) + 2) * Real.log (N : ℝ) + ((k : ℝ) - 1) * Real.log (1 / δ))⌉₊
      D = 3 * SR + 2 * Mstar + 6 * N + 2 * k - 3)
    (hSR_bound :
      let C1p : ℝ := 2 + Real.exp (2 + Real.exp 1)
      let r₀ : ℝ := 1 - G / 5
      (SR : ℝ) ≤ 2 * (N : ℝ) ^ 2 + 4 * (k : ℝ) ^ 2 * (N : ℝ) ^ 2 / Mplus +
        576 * C1p * (k : ℝ) ^ 2 * (N : ℝ) * harmonicNum N * (∑ d ∈ Finset.Icc 1 N, r₀⁻¹ ^ (2 * d))) :
    (D : ℝ) ≤
      (22 * (k : ℝ) ^ 2 / (Mplus * G ^ 2)) * (Real.log (21000 * (k : ℝ) / G)) ^ 2 +
      (4.2e8 : ℝ) * ((k : ℝ) / G) ^ (2.56 : ℝ) * (Real.log (21000 * (k : ℝ) / G)) ^ 2 := by
  dsimp only at hD_eq hSR_bound
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  set C1p : ℝ := 2 + Real.exp (2 + Real.exp 1)
  have hC1_lt115 : C1p < 115 := C1prime_lt_115
  set r₀ : ℝ := 1 - G / 5
  have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; linarith
  set δ : ℝ := G / 2
  set Llog : ℝ := Real.log (21000 * (k : ℝ) / G)
  set η0 : ℝ := 1 / 373248
  set Mstar : ℕ := max (32 * N)
    ⌈(30 * (N : ℝ) / η0) *
      (12 + 4 * (k : ℝ) + ((k : ℝ) + 2) * Real.log (N : ℝ) + ((k : ℝ) - 1) * Real.log (1 / δ))⌉₊
  have hkG_ge2 : (2 : ℝ) ≤ (k : ℝ) / G := by rw [le_div_iff₀ hG_pos]; nlinarith
  have hkG_sq_pow : ((k : ℝ) / G) ^ 2 * ((k : ℝ) / G) ^ (0.56 : ℝ) = ((k : ℝ) / G) ^ (2.56 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (by positivity)]; norm_num
  obtain ⟨hsum_r0, hHN_lt, h2Mstar⟩ :=
    explicit_bound_r0_and_Mstar k N hk hN_ge14 G hG_pos hG_lt1 hN_lt_real hN_le_135 hLlog_gt
  change ∑ d ∈ Finset.Icc 1 N, r₀⁻¹ ^ (2 * d) ≤ (3 / G) * (412 * ((k : ℝ) / G) ^ (0.56 : ℝ)) at hsum_r0
  change harmonicNum N < 1.1 * Llog at hHN_lt
  change 2 * (Mstar : ℝ) ≤ (0.43e8 : ℝ) * ((k : ℝ) / G) ^ (2.56 : ℝ) * Llog ^ 2 at h2Mstar
  have h3SR : 3 * (SR : ℝ) ≤ 6 * (N : ℝ) ^ 2 +
      (22 * (k : ℝ) ^ 2 / (Mplus * G ^ 2)) * Llog ^ 2 +
      (3.7e8 : ℝ) * ((k : ℝ) / G) ^ (2.56 : ℝ) * Llog ^ 2 := by
    have hM_term : 3 * (4 * (k : ℝ) ^ 2 * (N : ℝ) ^ 2 / Mplus) ≤
        (22 * (k : ℝ) ^ 2 / (Mplus * G ^ 2)) * Llog ^ 2 := by
      have hN2 : (N : ℝ) ^ 2 ≤ (1.35 ^ 2 / G ^ 2) * Llog ^ 2 := by
        have h := pow_le_pow_left₀ (Nat.cast_nonneg N) hN_le_135 2
        rw [mul_pow, div_pow] at h; exact h
      calc
        3 * (4 * (k : ℝ) ^ 2 * (N : ℝ) ^ 2 / Mplus)
            = (12 * (k : ℝ) ^ 2 / Mplus) * (N : ℝ) ^ 2 := by ring
        _ ≤ (12 * (k : ℝ) ^ 2 / Mplus) * ((1.35 ^ 2 / G ^ 2) * Llog ^ 2) :=
            mul_le_mul_of_nonneg_left hN2 (by positivity)
        _ = 21.87 * (((k : ℝ) ^ 2 / (Mplus * G ^ 2)) * Llog ^ 2) := by ring
        _ ≤ 22 * (((k : ℝ) ^ 2 / (Mplus * G ^ 2)) * Llog ^ 2) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = (22 * (k : ℝ) ^ 2 / (Mplus * G ^ 2)) * Llog ^ 2 := by ring
    have hG_term : 3 * (576 * C1p * (k : ℝ) ^ 2 * (N : ℝ) * harmonicNum N * (∑ d ∈ Finset.Icc 1 N, r₀⁻¹ ^ (2 * d))) ≤
        (3.7e8 : ℝ) * ((k : ℝ) / G) ^ (2.56 : ℝ) * Llog ^ 2 := by
      have hHN_nn : 0 ≤ harmonicNum N := by unfold harmonicNum; exact Finset.sum_nonneg fun _ _ => by positivity
      have hsum_nn : 0 ≤ ∑ d ∈ Finset.Icc 1 N, r₀⁻¹ ^ (2 * d) := Finset.sum_nonneg fun _ _ => by positivity
      calc
        3 * (576 * C1p * (k : ℝ) ^ 2 * (N : ℝ) * harmonicNum N * (∑ d ∈ Finset.Icc 1 N, r₀⁻¹ ^ (2 * d)))
            ≤ 3 * (576 * 115 * (k : ℝ) ^ 2 * ((1.35 / G) * Llog) * (1.1 * Llog) *
                ((3 / G) * (412 * ((k : ℝ) / G) ^ (0.56 : ℝ)))) := by
              have h1 : C1p * (N : ℝ) ≤ 115 * ((1.35 / G) * Llog) :=
                mul_le_mul hC1_lt115.le hN_le_135 (Nat.cast_nonneg N) (by norm_num)
              have h2 : harmonicNum N * (∑ d ∈ Finset.Icc 1 N, r₀⁻¹ ^ (2 * d)) ≤
                  (1.1 * Llog) * ((3 / G) * (412 * ((k : ℝ) / G) ^ (0.56 : ℝ))) :=
                mul_le_mul hHN_lt.le hsum_r0 hsum_nn (by positivity)
              have h3 : (C1p * (N : ℝ)) * (harmonicNum N * (∑ d ∈ Finset.Icc 1 N, r₀⁻¹ ^ (2 * d))) ≤
                  (115 * ((1.35 / G) * Llog)) * ((1.1 * Llog) * ((3 / G) * (412 * ((k : ℝ) / G) ^ (0.56 : ℝ)))) :=
                mul_le_mul h1 h2 (mul_nonneg hHN_nn hsum_nn) (by positivity)
              have h4 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 3 * 576 * (k : ℝ) ^ 2 by positivity)
              linarith
        _ = (364742611.2 : ℝ) * ((((k : ℝ) / G) ^ 2 * ((k : ℝ) / G) ^ (0.56 : ℝ)) * Llog ^ 2) := by ring
        _ = (364742611.2 : ℝ) * (((k : ℝ) / G) ^ (2.56 : ℝ) * Llog ^ 2) := by rw [hkG_sq_pow]
        _ ≤ (3.7e8 : ℝ) * (((k : ℝ) / G) ^ (2.56 : ℝ) * Llog ^ 2) :=
              mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = (3.7e8 : ℝ) * ((k : ℝ) / G) ^ (2.56 : ℝ) * Llog ^ 2 := by ring
    have hmul3 := mul_le_mul_of_nonneg_left hSR_bound (by norm_num : (0 : ℝ) ≤ 3)
    linarith
  have hrem : 6 * (N : ℝ) ^ 2 + 6 * (N : ℝ) + 2 * (k : ℝ) ≤
      15 * ((k : ℝ) / G) ^ (2.56 : ℝ) * Llog ^ 2 := by
    have hkG_sq_le : ((k : ℝ) / G) ^ 2 ≤ ((k : ℝ) / G) ^ (2.56 : ℝ) := by
      have h1 : (1 : ℝ) ≤ ((k : ℝ) / G) ^ (0.56 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      rw [← hkG_sq_pow]
      have := mul_le_mul_of_nonneg_left h1 (sq_nonneg ((k : ℝ) / G))
      linarith
    have h1G_le : 1 / G ≤ (k : ℝ) / G := div_le_div_of_nonneg_right (by linarith) hG_pos.le
    have hN2 : (N : ℝ) ^ 2 ≤ 1.35 ^ 2 * ((k : ℝ) / G) ^ 2 * Llog ^ 2 := by
      have hle : (N : ℝ) ≤ 1.35 * ((k : ℝ) / G) * Llog := by
        have hm := mul_le_mul_of_nonneg_left h1G_le (by norm_num : (0 : ℝ) ≤ 1.35)
        have hm2 := mul_le_mul_of_nonneg_right hm (by linarith : (0 : ℝ) ≤ Llog)
        linarith [show 1.35 * (1 / G) * Llog = (1.35 / G) * Llog by ring]
      have h := pow_le_pow_left₀ (Nat.cast_nonneg N) hle 2
      rw [mul_pow, mul_pow] at h; exact h
    have h6N : 6 * (N : ℝ) ≤ 1 * ((k : ℝ) / G) ^ 2 * Llog ^ 2 := by
      have h3 : (1 / G) ≤ ((k : ℝ) / G) ^ 2 / 2 := by
        have hm := mul_le_mul h1G_le hkG_ge2 (by norm_num) (by positivity)
        rw [sq]; linarith
      have hL10 : (10 : ℝ) * Llog ≤ Llog ^ 2 := by
        have := mul_le_mul_of_nonneg_right (show (10 : ℝ) ≤ Llog by linarith) (by linarith : (0 : ℝ) ≤ Llog)
        rw [sq]; linarith
      have hmul := mul_le_mul h3 hL10 (by positivity) (by positivity)
      have h6 := mul_le_mul_of_nonneg_left hN_le_135 (by norm_num : (0 : ℝ) ≤ 6)
      linarith [show 6 * ((1.35 / G) * Llog) = 0.81 * ((1 / G) * (10 * Llog)) by ring,
        show ((k : ℝ) / G) ^ 2 / 2 * Llog ^ 2 = 0.5 * (((k : ℝ) / G) ^ 2 * Llog ^ 2) by ring]
    have h2k : 2 * (k : ℝ) ≤ 1 * ((k : ℝ) / G) ^ 2 * Llog ^ 2 := by
      have h1 : (k : ℝ) ≤ (k : ℝ) / G := (le_div_iff₀ hG_pos).mpr (mul_le_of_le_one_right (by positivity) hG_lt1.le)
      have h2 : (k : ℝ) ≤ ((k : ℝ) / G) ^ 2 := by
        have := mul_le_mul h1 hkG_ge2 (by norm_num) (by positivity)
        rw [sq]; linarith
      have hL2 : (2 : ℝ) ≤ Llog ^ 2 := by
        have := pow_le_pow_left₀ (by norm_num) (show (2 : ℝ) ≤ Llog by linarith) 2
        linarith [show (2 : ℝ) ^ 2 = 4 by norm_num]
      have hm := mul_le_mul h2 hL2 (by norm_num) (by positivity)
      linarith
    have hsum1 : 6 * (N : ℝ) ^ 2 + 6 * (N : ℝ) + 2 * (k : ℝ) ≤ 15 * ((k : ℝ) / G) ^ 2 * Llog ^ 2 := by
      have hcoeff : 6 * 1.35 ^ 2 + 1 + 1 ≤ (15 : ℝ) := by norm_num
      have hm := mul_le_mul_of_nonneg_right hcoeff (show (0 : ℝ) ≤ ((k : ℝ) / G) ^ 2 * Llog ^ 2 by positivity)
      linarith
    have hstep := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkG_sq_le (by norm_num : (0 : ℝ) ≤ 15)) (sq_nonneg Llog)
    linarith
  have hD_le : (D : ℝ) ≤ 3 * (SR : ℝ) + 2 * (Mstar : ℝ) + 6 * (N : ℝ) + 2 * (k : ℝ) := by
    have hnat : D ≤ 3 * SR + 2 * Mstar + 6 * N + 2 * k := by omega
    exact_mod_cast hnat
  have htot := mul_le_mul_of_nonneg_right (show (3.7e8 : ℝ) + 0.43e8 + 15 ≤ 4.2e8 by norm_num)
    (show 0 ≤ ((k : ℝ) / G) ^ (2.56 : ℝ) * Llog ^ 2 by positivity)
  linarith [show ((3.7e8 : ℝ) + 0.43e8 + 15) * (((k : ℝ) / G) ^ (2.56 : ℝ) * Llog ^ 2) =
    (3.7e8 : ℝ) * ((k : ℝ) / G) ^ (2.56 : ℝ) * Llog ^ 2 +
    (0.43e8 : ℝ) * ((k : ℝ) / G) ^ (2.56 : ℝ) * Llog ^ 2 +
    15 * ((k : ℝ) / G) ^ (2.56 : ℝ) * Llog ^ 2 by ring,
    show (4.2e8 : ℝ) * (((k : ℝ) / G) ^ (2.56 : ℝ) * Llog ^ 2) =
      (4.2e8 : ℝ) * ((k : ℝ) / G) ^ (2.56 : ℝ) * Llog ^ 2 by ring]

/-- Theorem 2 explicit polynomial realization-dimension bound (eq. (1.1)), parameterized on
`hsubdiv : SubdivTheorem` (Proposition 2.6). -/
theorem theorem_2_explicit_dimension_bound_of (hsubdiv : SubdivTheorem)
    (R : Subring ℝ) (hR : R ≠ ⊥)
    {k : ℕ} (Λ : Fin k → ℂ) (hk : 2 ≤ k) (hBH : SatisfiesBH R Λ) :
    ∃ (D : ℕ) (A : Matrix (Fin D) (Fin D) ℝ),
      MatrixOverRNonneg R A ∧ IsPrimitive A ∧ HasNonzeroSpectrum A Λ ∧
      (D : ℝ) ≤
        (22 * (k : ℝ) ^ 2 / (traceFloor Λ * (spectralGap Λ) ^ 2)) *
          (Real.log (21000 * (k : ℝ) / spectralGap Λ)) ^ 2 +
        (4.2e8 : ℝ) * ((k : ℝ) / spectralGap Λ) ^ (2.56 : ℝ) *
          (Real.log (21000 * (k : ℝ) / spectralGap Λ)) ^ 2 := by
  have hBH_orig := hBH
  obtain ⟨h_nz, ⟨i₀, lam₁, hlam₁_pos, hΛi₀, hdom⟩, _, _⟩ := hBH
  have hpr : perronRoot Λ = lam₁ := perronRoot_eq_of_perron hlam₁_pos hΛi₀ hdom
  obtain ⟨hρ_pos, hρ_lt, _, _⟩ := secondaryRadius_spec hk h_nz hlam₁_pos hΛi₀ hdom
  set G : ℝ := spectralGap Λ
  set τ : ℝ := secondaryRadius Λ / perronRoot Λ
  have hG_eq : G = 1 - τ := rfl
  have hτ_pos : 0 < τ := div_pos hρ_pos (hpr ▸ hlam₁_pos)
  have hτ_lt1 : τ < 1 := (div_lt_one (hpr ▸ hlam₁_pos)).mpr hρ_lt
  have hG_pos : 0 < G := by linarith
  have hG_lt1 : G < 1 := by linarith
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hMplus_pos : 0 < traceFloor Λ := (section_1_trace_floor_pos_proved R Λ hk hBH_orig).2.2
  set C1p : ℝ := 2 + Real.exp (2 + Real.exp 1)
  have hC1_lt115 : C1p < 115 := C1prime_lt_115
  set r₀ : ℝ := 1 - G / 5
  set δ : ℝ := G / 2
  set Llog : ℝ := Real.log (21000 * (k : ℝ) / G)
  set N : ℕ := ⌈(5 / (4 * G)) * Llog⌉₊
  have hr₀_gt : (4 / 5 : ℝ) < r₀ := by dsimp only [r₀]; linarith
  have hr₀_pos : 0 < r₀ := by linarith
  have hr₀_lt1 : r₀ < 1 := by dsimp only [r₀]; linarith
  have hτ_lt_r0 : τ < r₀ := by dsimp only [r₀]; linarith
  have hLlog_gt : (10.644 : ℝ) < Llog := by
    have harg : (42000 : ℝ) < 21000 * (k : ℝ) / G := by
      rw [lt_div_iff₀ hG_pos]; nlinarith
    exact lt_trans log_42000_gt (Real.log_lt_log (by norm_num) harg)
  have hN_ge_real : (5 / (4 * G)) * Llog ≤ (N : ℝ) := Nat.le_ceil _
  have hN_lt_real : (N : ℝ) < (5 / (4 * G)) * Llog + 1 := Nat.ceil_lt_add_one (by positivity)
  have hN_ge14 : 14 ≤ N := by
    have h13 : (13 : ℝ) < (N : ℝ) := by
      have : (13 : ℝ) < (5 / (4 * G)) * Llog := by
        rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]; nlinarith
      linarith
    have : 13 < N := by exact_mod_cast h13
    omega
  have hN_gt_75G : 7.5 / G < (N : ℝ) := by
    have : 7.5 / G < (5 / (4 * G)) * Llog := by
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ hG_pos (by positivity)]; nlinarith
    linarith
  have hN_le_135 : (N : ℝ) ≤ (1.35 / G) * Llog := by
    have h1 : (1 : ℝ) < (0.1 / G) * Llog := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ hG_pos]; nlinarith
    have h2 : (5 / (4 * G)) * Llog + (0.1 / G) * Llog = (1.35 / G) * Llog := by ring
    linarith
  have h1_sub_ratio : (4 / 5 : ℝ) * G ≤ 1 - τ / r₀ := by
    have heq : 1 - τ / r₀ = (4 / 5 : ℝ) * G / r₀ := by
      rw [sub_eq_iff_eq_add, ← add_div, eq_div_iff hr₀_pos.ne']
      dsimp only [r₀]; rw [hG_eq]; ring
    rw [heq]
    exact (le_div_iff₀ hr₀_pos).mpr (by nlinarith)
  have hδ_le : δ ≤ 1 - τ / r₀ := by dsimp only [δ]; linarith
  have hr₀_br : Real.exp (1.5 / (N : ℝ)) < r₀⁻¹ := by
    have hr₀_exp : r₀ ≤ Real.exp (-G / 5) := by
      have := Real.add_one_le_exp (-G / 5); dsimp only [r₀]; linarith
    have hinv_ge : Real.exp (G / 5) ≤ r₀⁻¹ := by
      have h1 := mul_le_mul_of_nonneg_left hr₀_exp (Real.exp_pos (G / 5)).le
      rw [neg_div, Real.exp_neg, mul_inv_cancel₀ (Real.exp_pos (G / 5)).ne'] at h1
      have h2 := (le_div_iff₀ hr₀_pos).mpr (by linarith : Real.exp (G / 5) * r₀ ≤ 1)
      rwa [one_div] at h2
    have hexp_lt : 1.5 / (N : ℝ) < G / 5 := by
      have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
      rw [div_lt_div_iff₀ hNpos (by norm_num)]
      have h1 := (div_lt_iff₀ hG_pos).mp hN_gt_75G
      linarith
    exact lt_of_lt_of_le (Real.exp_lt_exp.mpr hexp_lt) hinv_ge
  have hτ_cond :
      let ratio : ℝ := τ / r₀
      ratio ^ (N + 1) / (((N + 1 : ℕ) : ℝ) * (1 - ratio)) ≤ 1 / (144 * C1p * (k : ℝ) * (N : ℝ)) := by
    dsimp only
    set ratio : ℝ := τ / r₀
    have hrat_pos : 0 < ratio := div_pos hτ_pos hr₀_pos
    have hrat_lt1 : ratio < 1 := (div_lt_one hr₀_pos).mpr hτ_lt_r0
    have hrat_exp : ratio ≤ Real.exp (-(4 / 5 : ℝ) * G) := by
      have := Real.add_one_le_exp (-(4 / 5 : ℝ) * G); linarith
    have hpow_le : ratio ^ (N + 1) ≤ G / (21000 * (k : ℝ)) := by
      calc
        ratio ^ (N + 1) ≤ ratio ^ N := pow_le_pow_of_le_one hrat_pos.le hrat_lt1.le (Nat.le_succ N)
        _ ≤ (Real.exp (-(4 / 5 : ℝ) * G)) ^ N := pow_le_pow_left₀ hrat_pos.le hrat_exp N
        _ = Real.exp (-((4 / 5 : ℝ) * G * (N : ℝ))) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-Llog) := by
            refine Real.exp_le_exp.mpr ?_
            have h1 := mul_le_mul_of_nonneg_left hN_ge_real (show (0 : ℝ) ≤ (4 / 5) * G by positivity)
            have h2 : (4 / 5 : ℝ) * G * (5 / (4 * G) * Llog) = Llog := by field_simp
            linarith
        _ = G / (21000 * (k : ℝ)) := by
            rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    have hden_ge : (N : ℝ) * ((4 / 5 : ℝ) * G) ≤ ((N + 1 : ℕ) : ℝ) * (1 - ratio) := by
      have hN1 : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ N
      exact mul_le_mul hN1 h1_sub_ratio (by positivity) (by positivity)
    calc
      ratio ^ (N + 1) / (((N + 1 : ℕ) : ℝ) * (1 - ratio))
          ≤ (G / (21000 * (k : ℝ))) / ((N : ℝ) * ((4 / 5 : ℝ) * G)) :=
            div_le_div₀ (by positivity) hpow_le (by positivity) hden_ge
      _ = 1 / (16800 * (k : ℝ) * (N : ℝ)) := by field_simp [hG_pos.ne']; ring
      _ ≤ 1 / (144 * C1p * (k : ℝ) * (N : ℝ)) := by
            refine one_div_le_one_div_of_le (by positivity) ?_
            have hkn : (0 : ℝ) < (k : ℝ) * (N : ℝ) := by positivity
            nlinarith
  obtain ⟨D, SR, A, hA_R, hA_prim, hA_spec, hD_eq, hSR_bound⟩ :=
    size_bound_realization_core hsubdiv R hR Λ hk hBH_orig N hN_ge14 r₀ δ
      hr₀_pos hr₀_lt1 hτ_lt_r0 hr₀_br (by dsimp only [δ]; positivity) hδ_le hτ_cond
  exact ⟨D, A, hA_R, hA_prim, hA_spec,
    explicit_bound_arith k D SR N hk hN_ge14 G (traceFloor Λ) hG_pos hG_lt1 hMplus_pos
      hN_lt_real hN_le_135 hLlog_gt hD_eq hSR_bound⟩

/-! ### Part 3: Theorem 2 general-`α` bound (`α ∈ (0, 1)`) -/

/-- Helper 1 for general-`α` arithmetic: bounds on `Nα`, `log Nα`, `harmonicNum Nα`, and `∑ r₀⁻¹^(2d)`. -/
private lemma general_alpha_N_and_r0
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (k Nα : ℕ) (hk : 2 ≤ k)
    (G τ : ℝ) (_hτ_pos : 0 < τ) (hG_pos : 0 < G) (hG_lt1 : G < 1)
    (hneg_log_r0_pos : 0 < -Real.log (1 - α * G))
    (hneg_log_r0_gt : α * G < -Real.log (1 - α * G))
    (hneg_log_r0_le : -Real.log (1 - α * G) ≤ Real.log (1 / (1 - α)))
    (hlog_ratio_ge : (1 - α) * G ≤ Real.log ((1 - α * G) / τ))
    (hlog_ratio_pos : 0 < Real.log ((1 - α * G) / τ))
    (hratio_conc : (-Real.log (1 - α * G)) / Real.log ((1 - α * G) / τ) ≤ α / (1 - α))
    (hNα_def :
      let C1p : ℝ := 2 + Real.exp (2 + Real.exp 1)
      let Cα : ℝ := 144 * C1p / (1 - α)
      Nα = max 14 (max ⌈2 / (-Real.log (1 - α * G))⌉₊
        ⌈Real.log (Cα * (k : ℝ) / G) / Real.log ((1 - α * G) / τ)⌉₊)) :
    let C1p : ℝ := 2 + Real.exp (2 + Real.exp 1)
    let Cα : ℝ := 144 * C1p / (1 - α)
    let Aα : ℝ := 14 / Real.log 2 + (2 / α + 1) / Real.log 2 + (1 + Real.log Cα / Real.log 2 + 1 / Real.log 2) / (1 - α) + 2
    let Bα : ℝ := Real.log (1 / (1 - α))
    let Kr0 : ℝ := Real.exp (32 * Bα + 4) * Cα ^ (2 * α / (1 - α))
    let KH : ℝ := (1 + Real.log Aα + 2) / Real.log 2 + 2
    let L0 : ℝ := Real.log ((k : ℝ) / G)
    let r₀ : ℝ := 1 - α * G
    (Nα : ℝ) ≤ Aα * (L0 / G) ∧
    Real.log (Nα : ℝ) ≤ KH * L0 ∧
    harmonicNum Nα ≤ KH * L0 ∧
    ∑ d ∈ Finset.Icc 1 Nα, r₀⁻¹ ^ (2 * d) ≤ (Kr0 / (α * G)) * ((k : ℝ) / G) ^ (2 * α / (1 - α)) := by
  dsimp only at hNα_def ⊢
  set C1p : ℝ := 2 + Real.exp (2 + Real.exp 1)
  have hC1_pos : 0 < C1p := by linarith [C1prime_gt_100]
  set Cα : ℝ := 144 * C1p / (1 - α)
  have hCα_gt1 : 1 < Cα := by dsimp only [Cα]; rw [one_lt_div (by linarith)]; linarith [C1prime_gt_100]
  have hlogCα_pos : 0 < Real.log Cα := Real.log_pos hCα_gt1
  set Aα : ℝ := 14 / Real.log 2 + (2 / α + 1) / Real.log 2 + (1 + Real.log Cα / Real.log 2 + 1 / Real.log 2) / (1 - α) + 2
  have hAα_gt1 : 1 < Aα := by
    have h1 : 0 < 14 / Real.log 2 := div_pos (by norm_num) (Real.log_pos (by norm_num))
    have h2 : 0 < (2 / α + 1) / Real.log 2 := div_pos (by positivity) (Real.log_pos (by norm_num))
    have h3 : 0 < (1 + Real.log Cα / Real.log 2 + 1 / Real.log 2) / (1 - α) := div_pos (by positivity) (by linarith)
    dsimp only [Aα]; linarith
  set Bα : ℝ := Real.log (1 / (1 - α))
  set Kr0 : ℝ := Real.exp (32 * Bα + 4) * Cα ^ (2 * α / (1 - α))
  set KH : ℝ := (1 + Real.log Aα + 2) / Real.log 2 + 2
  set r₀ : ℝ := 1 - α * G
  have hr₀_gt : 1 - α < r₀ := by dsimp only [r₀]; nlinarith
  have hr₀_pos : 0 < r₀ := by linarith
  have hr₀_lt1 : r₀ < 1 := by dsimp only [r₀]; nlinarith
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hN14 : 14 ≤ Nα := by rw [hNα_def]; exact le_max_left _ _
  set L0 : ℝ := Real.log ((k : ℝ) / G)
  have hkG_ge2 : (2 : ℝ) ≤ (k : ℝ) / G := by rw [le_div_iff₀ hG_pos]; nlinarith
  have hL0_ge : Real.log 2 ≤ L0 := Real.log_le_log (by norm_num) hkG_ge2
  have hL0_pos : 0 < L0 := lt_of_lt_of_le (Real.log_pos (by norm_num)) hL0_ge
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hNα_le : (Nα : ℝ) ≤ Aα * (L0 / G) := by
    have hLG_ge : Real.log 2 ≤ L0 / G := by
      have : L0 ≤ L0 / G := (le_div_iff₀ hG_pos).mpr (mul_le_of_le_one_right hL0_pos.le hG_lt1.le)
      linarith
    have h14 : (14 : ℝ) ≤ (14 / Real.log 2) * (L0 / G) := by
      have hL1 : (1 : ℝ) ≤ (1 / Real.log 2) * (L0 / G) := by
        rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hlog2_pos]; linarith
      have hm := mul_le_mul_of_nonneg_left hL1 (by norm_num : (0 : ℝ) ≤ 14)
      linarith [show 14 * (1 / Real.log 2 * (L0 / G)) = (14 / Real.log 2) * (L0 / G) by ring]
    have hbr_le : (⌈2 / (-Real.log r₀)⌉₊ : ℝ) ≤ ((2 / α + 1) / Real.log 2) * (L0 / G) := by
      have h1 : (⌈2 / (-Real.log r₀)⌉₊ : ℝ) < 2 / (-Real.log r₀) + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : 2 / (-Real.log r₀) ≤ 2 / (α * G) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hneg_log_r0_gt.le
      have h3 : 2 / (α * G) + 1 ≤ (2 / α + 1) * (1 / G) := by
        have : (1 : ℝ) ≤ 1 / G := (one_le_div hG_pos).mpr hG_lt1.le
        have h4 : 2 / (α * G) = (2 / α) * (1 / G) := by ring
        linarith
      have h4 : (1 : ℝ) / G ≤ (1 / Real.log 2) * (L0 / G) := by
        have hL1 : (1 : ℝ) ≤ L0 / Real.log 2 := (one_le_div hlog2_pos).mpr hL0_ge
        have hm := mul_le_mul_of_nonneg_right hL1 (show (0 : ℝ) ≤ 1 / G by positivity)
        linarith [show (L0 / Real.log 2) * (1 / G) = (1 / Real.log 2) * (L0 / G) by ring]
      have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2 / α + 1 by positivity)
      have h6 : (2 / α + 1) * (1 / Real.log 2 * (L0 / G)) = ((2 / α + 1) / Real.log 2) * (L0 / G) := by ring
      linarith
    have htau_le : (⌈Real.log (Cα * (k : ℝ) / G) / Real.log (r₀ / τ)⌉₊ : ℝ) ≤
        ((1 + Real.log Cα / Real.log 2 + 1 / Real.log 2) / (1 - α)) * (L0 / G) := by
      have hlog_split : Real.log (Cα * (k : ℝ) / G) = Real.log Cα + L0 := by
        rw [mul_div_assoc, Real.log_mul (by positivity) (by positivity)]
      have hlog_le : Real.log (Cα * (k : ℝ) / G) ≤ (1 + Real.log Cα / Real.log 2) * L0 := by
        rw [hlog_split]
        have : Real.log Cα ≤ (Real.log Cα / Real.log 2) * L0 := by
          have hm := mul_le_mul_of_nonneg_left ((one_le_div hlog2_pos).mpr hL0_ge) hlogCα_pos.le
          linarith [show Real.log Cα * (L0 / Real.log 2) = (Real.log Cα / Real.log 2) * L0 by ring]
        linarith
      have hceil : (⌈Real.log (Cα * (k : ℝ) / G) / Real.log (r₀ / τ)⌉₊ : ℝ) <
          Real.log (Cα * (k : ℝ) / G) / Real.log (r₀ / τ) + 1 := Nat.ceil_lt_add_one (by rw [hlog_split]; positivity)
      have hdiv_le : Real.log (Cα * (k : ℝ) / G) / Real.log (r₀ / τ) ≤
          ((1 + Real.log Cα / Real.log 2) / (1 - α)) * (L0 / G) := by
        calc
          Real.log (Cα * (k : ℝ) / G) / Real.log (r₀ / τ)
              ≤ ((1 + Real.log Cα / Real.log 2) * L0) / ((1 - α) * G) :=
                div_le_div₀ (by positivity) hlog_le (by positivity) hlog_ratio_ge
          _ = ((1 + Real.log Cα / Real.log 2) / (1 - α)) * (L0 / G) := by
                rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv, div_eq_mul_inv]; ring
      have h1_le : (1 : ℝ) ≤ ((1 / Real.log 2) / (1 - α)) * (L0 / G) := by
        have h1 : (1 : ℝ) ≤ 1 / (1 - α) := (one_le_div (by linarith)).mpr (by linarith)
        have h2 : (1 : ℝ) ≤ (1 / Real.log 2) * (L0 / G) := by
          rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hlog2_pos]; linarith
        have h3 := mul_le_mul h1 h2 (by norm_num) (by positivity)
        have heq : (1 / (1 - α)) * ((1 / Real.log 2) * (L0 / G)) = ((1 / Real.log 2) / (1 - α)) * (L0 / G) := by ring
        linarith
      have hsum_eq : ((1 + Real.log Cα / Real.log 2) / (1 - α)) * (L0 / G) +
          ((1 / Real.log 2) / (1 - α)) * (L0 / G) =
          ((1 + Real.log Cα / Real.log 2 + 1 / Real.log 2) / (1 - α)) * (L0 / G) := by ring
      linarith
    have hmax : (Nα : ℝ) = max (14 : ℝ) (max (⌈2 / (-Real.log r₀)⌉₊ : ℝ)
        (⌈Real.log (Cα * (k : ℝ) / G) / Real.log (r₀ / τ)⌉₊ : ℝ)) := by
      rw [hNα_def]; push_cast; rfl
    rw [hmax]
    have hA_ge1 : (14 / Real.log 2) * (L0 / G) ≤ Aα * (L0 / G) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity); dsimp only [Aα]
      have : 0 < (2 / α + 1) / Real.log 2 := by positivity
      have : 0 < (1 + Real.log Cα / Real.log 2 + 1 / Real.log 2) / (1 - α) := div_pos (by positivity) (by linarith)
      linarith
    have hA_ge2 : ((2 / α + 1) / Real.log 2) * (L0 / G) ≤ Aα * (L0 / G) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity); dsimp only [Aα]
      have : 0 < 14 / Real.log 2 := by positivity
      have : 0 < (1 + Real.log Cα / Real.log 2 + 1 / Real.log 2) / (1 - α) := div_pos (by positivity) (by linarith)
      linarith
    have hA_ge3 : ((1 + Real.log Cα / Real.log 2 + 1 / Real.log 2) / (1 - α)) * (L0 / G) ≤ Aα * (L0 / G) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity); dsimp only [Aα]
      have : 0 < 14 / Real.log 2 := by positivity
      have : 0 < (2 / α + 1) / Real.log 2 := by positivity
      linarith
    exact max_le (le_trans h14 hA_ge1) (max_le (le_trans hbr_le hA_ge2) (le_trans htau_le hA_ge3))
  have hr₀_pow : r₀⁻¹ ^ (2 * Nα) ≤ Kr0 * ((k : ℝ) / G) ^ (2 * α / (1 - α)) := by
    have hlog_C_pos : 0 < Real.log (Cα * (k : ℝ) / G) := by
      refine Real.log_pos ?_; rw [one_lt_div hG_pos]
      have h1 : (1 : ℝ) < Cα * (k : ℝ) := by
        have := mul_lt_mul hCα_gt1 hk2 (by norm_num) (by linarith)
        linarith
      linarith
    have hN_ub : (Nα : ℝ) ≤ 14 + (2 / (-Real.log r₀) + 1) +
        (Real.log (Cα * (k : ℝ) / G) / Real.log (r₀ / τ) + 1) := by
      have hmax : (Nα : ℝ) = max (14 : ℝ) (max (⌈2 / (-Real.log r₀)⌉₊ : ℝ)
          (⌈Real.log (Cα * (k : ℝ) / G) / Real.log (r₀ / τ)⌉₊ : ℝ)) := by
        rw [hNα_def]; push_cast; rfl
      rw [hmax]
      have h1 : (⌈2 / (-Real.log r₀)⌉₊ : ℝ) < 2 / (-Real.log r₀) + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : (⌈Real.log (Cα * (k : ℝ) / G) / Real.log (r₀ / τ)⌉₊ : ℝ) <
          Real.log (Cα * (k : ℝ) / G) / Real.log (r₀ / τ) + 1 := Nat.ceil_lt_add_one (by positivity)
      have hnn1 : 0 ≤ 2 / (-Real.log r₀) + 1 := by positivity
      have hnn2 : 0 ≤ Real.log (Cα * (k : ℝ) / G) / Real.log (r₀ / τ) + 1 := by positivity
      exact max_le (by linarith) (max_le (by linarith) (by linarith))
    have hexp_le : 2 * (Nα : ℝ) * (-Real.log r₀) ≤
        (32 * Bα + 4) + (2 * α / (1 - α)) * Real.log (Cα * (k : ℝ) / G) := by
      have hmul := mul_le_mul_of_nonneg_right hN_ub (show 0 ≤ 2 * (-Real.log r₀) by positivity)
      have hterm1 : (14 + 1 + 1) * (2 * (-Real.log r₀)) ≤ 32 * Bα := by linarith
      have hterm2 : (2 / (-Real.log r₀)) * (2 * (-Real.log r₀)) = 4 := by
        rw [div_eq_mul_inv,
          show 2 * (-Real.log r₀)⁻¹ * (2 * -Real.log r₀) = 4 * ((-Real.log r₀)⁻¹ * (-Real.log r₀)) by ring,
          inv_mul_cancel₀ hneg_log_r0_pos.ne', mul_one]
      have hterm3 : (Real.log (Cα * (k : ℝ) / G) / Real.log (r₀ / τ)) * (2 * (-Real.log r₀)) ≤
          (2 * α / (1 - α)) * Real.log (Cα * (k : ℝ) / G) := by
        have heq : (Real.log (Cα * (k : ℝ) / G) / Real.log (r₀ / τ)) * (2 * (-Real.log r₀)) =
            2 * ((-Real.log r₀) / Real.log (r₀ / τ)) * Real.log (Cα * (k : ℝ) / G) := by ring
        rw [heq]
        have h2 := mul_le_mul_of_nonneg_left hratio_conc (by norm_num : (0 : ℝ) ≤ 2)
        have h3 := mul_le_mul_of_nonneg_right h2 hlog_C_pos.le
        linarith [show 2 * (α / (1 - α)) * Real.log (Cα * (k : ℝ) / G) =
          (2 * α / (1 - α)) * Real.log (Cα * (k : ℝ) / G) by ring]
      have hexpand : (14 + (2 / (-Real.log r₀) + 1) + (Real.log (Cα * (k : ℝ) / G) / Real.log (r₀ / τ) + 1)) *
          (2 * (-Real.log r₀)) =
          (14 + 1 + 1) * (2 * (-Real.log r₀)) + (2 / (-Real.log r₀)) * (2 * (-Real.log r₀)) +
          (Real.log (Cα * (k : ℝ) / G) / Real.log (r₀ / τ)) * (2 * (-Real.log r₀)) := by ring
      linarith
    have hpow_eq : r₀⁻¹ ^ (2 * Nα) = Real.exp (2 * (Nα : ℝ) * (-Real.log r₀)) := by
      have h1 : r₀⁻¹ = Real.exp (-Real.log r₀) := by rw [Real.exp_neg, Real.exp_log hr₀_pos]
      rw [h1, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [hpow_eq]
    calc
      Real.exp (2 * (Nα : ℝ) * (-Real.log r₀))
          ≤ Real.exp ((32 * Bα + 4) + (2 * α / (1 - α)) * Real.log (Cα * (k : ℝ) / G)) :=
            Real.exp_le_exp.mpr hexp_le
      _ = Real.exp (32 * Bα + 4) * (Cα * (k : ℝ) / G) ^ (2 * α / (1 - α)) := by
            rw [Real.exp_add, Real.rpow_def_of_pos (by positivity)]; congr 1; congr 1; ring
      _ = Kr0 * ((k : ℝ) / G) ^ (2 * α / (1 - α)) := by
            rw [mul_div_assoc, Real.mul_rpow (by positivity) (by positivity)]; dsimp only [Kr0]; ring
  have hlogNα_le : Real.log (Nα : ℝ) ≤ KH * L0 := by
    have hNα_pos : (0 : ℝ) < (Nα : ℝ) := by positivity
    have hlog1 : Real.log (Nα : ℝ) ≤ Real.log Aα + Real.log L0 + Real.log (1 / G) := by
      calc
        Real.log (Nα : ℝ) ≤ Real.log (Aα * (L0 / G)) := Real.log_le_log hNα_pos hNα_le
        _ = Real.log Aα + Real.log (L0 * (1 / G)) := by rw [Real.log_mul (by positivity) (by positivity), div_eq_mul_inv, one_div]
        _ = Real.log Aα + Real.log L0 + Real.log (1 / G) := by rw [Real.log_mul hL0_pos.ne' (by positivity)]; ring
    have hlogL0 : Real.log L0 ≤ L0 := by linarith [Real.log_le_sub_one_of_pos hL0_pos]
    have hlog1G : Real.log (1 / G) ≤ L0 :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hG_pos.le)
    have hlogA : Real.log Aα ≤ (Real.log Aα / Real.log 2) * L0 := by
      have : 0 ≤ Real.log Aα := Real.log_nonneg hAα_gt1.le
      have hm := mul_le_mul_of_nonneg_left ((one_le_div hlog2_pos).mpr hL0_ge) this
      linarith [show Real.log Aα * (L0 / Real.log 2) = (Real.log Aα / Real.log 2) * L0 by ring]
    have hKH_ge : (Real.log Aα / Real.log 2 + 2) * L0 ≤ KH * L0 := by
      refine mul_le_mul_of_nonneg_right ?_ hL0_pos.le; dsimp only [KH]
      have : 0 ≤ (1 + 2) / Real.log 2 := by positivity
      linarith [show (1 + Real.log Aα + 2) / Real.log 2 = Real.log Aα / Real.log 2 + (1 + 2) / Real.log 2 by ring]
    linarith
  have hHNα_le : harmonicNum Nα ≤ KH * L0 := by
    have h1 := harmonicNum_le_one_add_log Nα (by omega)
    have hNα_pos : (0 : ℝ) < (Nα : ℝ) := by positivity
    have hlog1 : Real.log (Nα : ℝ) ≤ Real.log Aα + L0 + L0 := by
      have hA : Real.log (Nα : ℝ) ≤ Real.log (Aα * (L0 / G)) := Real.log_le_log hNα_pos hNα_le
      rw [Real.log_mul (by positivity) (by positivity), div_eq_mul_inv, ← one_div,
        Real.log_mul hL0_pos.ne' (by positivity)] at hA
      have hlogL0 : Real.log L0 ≤ L0 := by linarith [Real.log_le_sub_one_of_pos hL0_pos]
      have hlog1G : Real.log (1 / G) ≤ L0 :=
        Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hG_pos.le)
      linarith
    have h1A : 1 + Real.log Aα ≤ ((1 + Real.log Aα) / Real.log 2) * L0 := by
      have : 0 ≤ 1 + Real.log Aα := by linarith [Real.log_nonneg hAα_gt1.le]
      have hm := mul_le_mul_of_nonneg_left ((one_le_div hlog2_pos).mpr hL0_ge) this
      linarith [show (1 + Real.log Aα) * (L0 / Real.log 2) = ((1 + Real.log Aα) / Real.log 2) * L0 by ring]
    have hKH_ge : ((1 + Real.log Aα) / Real.log 2 + 2) * L0 ≤ KH * L0 := by
      refine mul_le_mul_of_nonneg_right ?_ hL0_pos.le; dsimp only [KH]
      have : 0 ≤ 2 / Real.log 2 := by positivity
      linarith [show (1 + Real.log Aα + 2) / Real.log 2 = (1 + Real.log Aα) / Real.log 2 + 2 / Real.log 2 by ring]
    linarith
  have hsum_r0 : ∑ d ∈ Finset.Icc 1 Nα, r₀⁻¹ ^ (2 * d) ≤ (Kr0 / (α * G)) * ((k : ℝ) / G) ^ (2 * α / (1 - α)) := by
    have h1 := sum_geom_rpow_le hr₀_pos hr₀_lt1 Nα
    have h1r0 : α * G ≤ 1 - r₀ ^ 2 := by
      have hfac : 1 - r₀ ^ 2 = (1 - r₀) * (1 + r₀) := by ring
      have h1r : 1 - r₀ = α * G := by dsimp only [r₀]; ring
      rw [hfac, h1r]
      have hm := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 1 + r₀ by linarith) (show 0 ≤ α * G by positivity)
      linarith
    calc
      ∑ d ∈ Finset.Icc 1 Nα, r₀⁻¹ ^ (2 * d) ≤ r₀⁻¹ ^ (2 * Nα) / (1 - r₀ ^ 2) := h1
      _ ≤ (Kr0 * ((k : ℝ) / G) ^ (2 * α / (1 - α))) / (α * G) :=
          div_le_div₀ (by positivity) hr₀_pow (by positivity) h1r0
      _ = (Kr0 / (α * G)) * ((k : ℝ) / G) ^ (2 * α / (1 - α)) := by ring
  exact ⟨hNα_le, hlogNα_le, hHNα_le, hsum_r0⟩

/-- Helper 2 for general-`α` arithmetic: uniform bound `Mstar ≤ KM * (k/G) * L0^2`. -/
private lemma general_alpha_Mstar_le
    (α Aα Bα KH G : ℝ) (_hα0 : 0 < α) (hα1 : α < 1) (hAα_pos : 0 < Aα)
    (hBα_eq : Bα = Real.log (1 / (1 - α))) (hBα_pos : 0 < Bα) (hKH_pos : 0 < KH)
    (hG_pos : 0 < G) (hG_lt1 : G < 1)
    (k Nα : ℕ) (hk : 2 ≤ k) (hN14 : 14 ≤ Nα)
    (hNα_le : (Nα : ℝ) ≤ Aα * (Real.log ((k : ℝ) / G) / G))
    (hlogNα_le : Real.log (Nα : ℝ) ≤ KH * Real.log ((k : ℝ) / G)) :
    let η0 : ℝ := 1 / 373248
    let δ : ℝ := (1 - α) * G
    let KM : ℝ := 32 * Aα / Real.log 2 +
      (30 * Aα / η0) * ((12 + 4) / Real.log 2 + 3 * KH + 1 + Bα / Real.log 2) + 2 / (Real.log 2) ^ 2
    let Mstar : ℕ := max (32 * Nα)
      ⌈(30 * (Nα : ℝ) / η0) *
        (12 + 4 * (k : ℝ) + ((k : ℝ) + 2) * Real.log (Nα : ℝ) + ((k : ℝ) - 1) * Real.log (1 / δ))⌉₊
    (Mstar : ℝ) ≤ KM * ((k : ℝ) / G) * (Real.log ((k : ℝ) / G)) ^ 2 := by
  dsimp only
  set η0 : ℝ := 1 / 373248
  set δ : ℝ := (1 - α) * G
  set L0 : ℝ := Real.log ((k : ℝ) / G)
  set KM : ℝ := 32 * Aα / Real.log 2 +
    (30 * Aα / η0) * ((12 + 4) / Real.log 2 + 3 * KH + 1 + Bα / Real.log 2) + 2 / (Real.log 2) ^ 2
  set Mstar : ℕ := max (32 * Nα)
    ⌈(30 * (Nα : ℝ) / η0) *
      (12 + 4 * (k : ℝ) + ((k : ℝ) + 2) * Real.log (Nα : ℝ) + ((k : ℝ) - 1) * Real.log (1 / δ))⌉₊
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkG_ge2 : (2 : ℝ) ≤ (k : ℝ) / G := by
    rw [le_div_iff₀ hG_pos]; linarith [mul_le_of_le_one_right (by norm_num : (0 : ℝ) ≤ 2) hG_lt1.le]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL0_ge : Real.log 2 ≤ L0 := Real.log_le_log (by norm_num) hkG_ge2
  have hL0_pos : 0 < L0 := lt_of_lt_of_le hlog2_pos hL0_ge
  have hδ_pos : 0 < δ := mul_pos (by linarith) hG_pos
  have hδ_le1 : δ ≤ 1 := by
    dsimp only [δ]
    have := mul_le_mul_of_nonneg_left hG_lt1.le (show 0 ≤ 1 - α by linarith)
    linarith
  have hlog_inv_δ : Real.log (1 / δ) ≤ Bα + L0 := by
    have h1 : 1 / δ = (1 / (1 - α)) * (1 / G) := by dsimp only [δ]; field_simp
    rw [h1, Real.log_mul (ne_of_gt (div_pos (by norm_num) (by linarith))) (by positivity), ← hBα_eq]
    have h2 : Real.log (1 / G) ≤ L0 :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hG_pos.le)
    linarith
  have hbrack : 12 + 4 * (k : ℝ) + ((k : ℝ) + 2) * Real.log (Nα : ℝ) + ((k : ℝ) - 1) * Real.log (1 / δ) ≤
      ((12 + 4) / Real.log 2 + 3 * KH + 1 + Bα / Real.log 2) * (k : ℝ) * L0 := by
    have h12 : 12 + 4 * (k : ℝ) ≤ ((12 + 4) / Real.log 2) * (k : ℝ) * L0 := by
      have h1 : 12 + 4 * (k : ℝ) ≤ (12 + 4) * (k : ℝ) := by linarith
      have h2 : (1 : ℝ) ≤ L0 / Real.log 2 := (one_le_div hlog2_pos).mpr hL0_ge
      have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ (12 + 4) * (k : ℝ) by positivity)
      linarith [show (12 + 4) * (k : ℝ) * (L0 / Real.log 2) = ((12 + 4) / Real.log 2) * (k : ℝ) * L0 by ring]
    have hk2_le : (k : ℝ) + 2 ≤ 3 * (k : ℝ) := by linarith
    have hlogN_term : ((k : ℝ) + 2) * Real.log (Nα : ℝ) ≤ (3 * KH) * (k : ℝ) * L0 := by
      have hlogN_nn : 0 ≤ Real.log (Nα : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Nα))
      calc ((k : ℝ) + 2) * Real.log (Nα : ℝ) ≤ (3 * (k : ℝ)) * (KH * L0) :=
            mul_le_mul hk2_le hlogNα_le hlogN_nn (by positivity)
        _ = (3 * KH) * (k : ℝ) * L0 := by ring
    have hδ_term : ((k : ℝ) - 1) * Real.log (1 / δ) ≤ (1 + Bα / Real.log 2) * (k : ℝ) * L0 := by
      have hlogδ_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ_pos).mpr hδ_le1)
      have hB : Bα ≤ (Bα / Real.log 2) * L0 := by
        have hm := mul_le_mul_of_nonneg_left ((one_le_div hlog2_pos).mpr hL0_ge) hBα_pos.le
        linarith [show Bα * (L0 / Real.log 2) = (Bα / Real.log 2) * L0 by ring]
      calc ((k : ℝ) - 1) * Real.log (1 / δ) ≤ (k : ℝ) * (Bα + L0) :=
            mul_le_mul (by linarith) hlog_inv_δ hlogδ_nn (by positivity)
        _ ≤ (k : ℝ) * ((Bα / Real.log 2) * L0 + L0) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (1 + Bα / Real.log 2) * (k : ℝ) * L0 := by ring
    linarith
  dsimp only [Mstar]
  rw [Nat.cast_max]
  refine max_le ?_ ?_
  · have : ((32 * Nα : ℕ) : ℝ) = 32 * (Nα : ℝ) := by push_cast; ring
    rw [this]
    have h1 : 32 * (Aα * (L0 / G)) ≤ (32 * Aα / Real.log 2) * ((k : ℝ) / G) * L0 ^ 2 := by
      have hL1 : (1 : ℝ) ≤ L0 / Real.log 2 := (one_le_div hlog2_pos).mpr hL0_ge
      have hprod : (1 : ℝ) ≤ (k : ℝ) * (L0 / Real.log 2) := by
        have := mul_le_mul (show (1 : ℝ) ≤ (k : ℝ) by linarith) hL1 (by norm_num) (by positivity)
        linarith
      have h2 := mul_le_mul_of_nonneg_left hprod (show (0 : ℝ) ≤ 32 * Aα * (L0 / G) by positivity)
      linarith [show 32 * Aα * (L0 / G) * ((k : ℝ) * (L0 / Real.log 2)) =
        (32 * Aα / Real.log 2) * ((k : ℝ) / G) * L0 ^ 2 by ring]
    have h2 : (32 * Aα / Real.log 2) * ((k : ℝ) / G) * L0 ^ 2 ≤ KM * ((k : ℝ) / G) * L0 ^ 2 := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (sq_nonneg L0)
      dsimp only [KM, η0]
      have : 0 ≤ (30 * Aα / (1 / 373248 : ℝ)) * ((12 + 4) / Real.log 2 + 3 * KH + 1 + Bα / Real.log 2) + 2 / (Real.log 2) ^ 2 := by positivity
      linarith
    linarith [mul_le_mul_of_nonneg_left hNα_le (by norm_num : (0 : ℝ) ≤ 32)]
  · have hbr_nn : 0 ≤ 12 + 4 * (k : ℝ) + ((k : ℝ) + 2) * Real.log (Nα : ℝ) + ((k : ℝ) - 1) * Real.log (1 / δ) := by
      have h1 : 0 ≤ Real.log (Nα : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Nα))
      have h2 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ_pos).mpr hδ_le1)
      have hm1 : 0 ≤ ((k : ℝ) + 2) * Real.log (Nα : ℝ) := mul_nonneg (by linarith) h1
      have hm2 : 0 ≤ ((k : ℝ) - 1) * Real.log (1 / δ) := mul_nonneg (by linarith) h2
      linarith
    have hceil_lt : (⌈(30 * (Nα : ℝ) / η0) *
        (12 + 4 * (k : ℝ) + ((k : ℝ) + 2) * Real.log (Nα : ℝ) + ((k : ℝ) - 1) * Real.log (1 / δ))⌉₊ : ℝ) <
        (30 * (Nα : ℝ) / η0) *
        (12 + 4 * (k : ℝ) + ((k : ℝ) + 2) * Real.log (Nα : ℝ) + ((k : ℝ) - 1) * Real.log (1 / δ)) + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg (by dsimp only [η0]; positivity) hbr_nn)
    have hprod_le : (30 * (Nα : ℝ) / η0) *
        (12 + 4 * (k : ℝ) + ((k : ℝ) + 2) * Real.log (Nα : ℝ) + ((k : ℝ) - 1) * Real.log (1 / δ)) ≤
        ((30 * Aα / η0) * ((12 + 4) / Real.log 2 + 3 * KH + 1 + Bα / Real.log 2)) * ((k : ℝ) / G) * L0 ^ 2 := by
      have h30 : 30 * (Nα : ℝ) / η0 ≤ (30 * Aα / η0) * (L0 / G) := by
        have := mul_le_mul_of_nonneg_left hNα_le (show 0 ≤ 30 / η0 by dsimp only [η0]; positivity)
        linarith [show 30 / η0 * (Nα : ℝ) = 30 * (Nα : ℝ) / η0 by ring,
          show 30 / η0 * (Aα * (L0 / G)) = 30 * Aα / η0 * (L0 / G) by ring]
      calc
        (30 * (Nα : ℝ) / η0) *
            (12 + 4 * (k : ℝ) + ((k : ℝ) + 2) * Real.log (Nα : ℝ) + ((k : ℝ) - 1) * Real.log (1 / δ))
            ≤ ((30 * Aα / η0) * (L0 / G)) *
              (((12 + 4) / Real.log 2 + 3 * KH + 1 + Bα / Real.log 2) * (k : ℝ) * L0) :=
              mul_le_mul h30 hbrack hbr_nn (by dsimp only [η0]; positivity)
        _ = ((30 * Aα / η0) * ((12 + 4) / Real.log 2 + 3 * KH + 1 + Bα / Real.log 2)) * ((k : ℝ) / G) * L0 ^ 2 := by ring
    have h1_le : (1 : ℝ) ≤ (2 / (Real.log 2) ^ 2) * ((k : ℝ) / G) * L0 ^ 2 := by
      have hL2 : (Real.log 2) ^ 2 ≤ L0 ^ 2 := pow_le_pow_left₀ hlog2_pos.le hL0_ge 2
      have h1 : (1 : ℝ) ≤ (1 / (Real.log 2) ^ 2) * L0 ^ 2 := by
        rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (sq_pos_of_pos hlog2_pos)]; linarith
      have hm := mul_le_mul hkG_ge2 h1 (by norm_num) (by positivity)
      linarith [show (k : ℝ) / G * (1 / (Real.log 2) ^ 2 * L0 ^ 2) * 2 =
        (2 / (Real.log 2) ^ 2) * ((k : ℝ) / G) * L0 ^ 2 by ring]
    have hKM_ge : ((30 * Aα / η0) * ((12 + 4) / Real.log 2 + 3 * KH + 1 + Bα / Real.log 2) +
        2 / (Real.log 2) ^ 2) * ((k : ℝ) / G) * L0 ^ 2 ≤ KM * ((k : ℝ) / G) * L0 ^ 2 := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (sq_nonneg L0)
      dsimp only [KM]; linarith [show 0 ≤ 32 * Aα / Real.log 2 by positivity]
    linarith

/-- Helper 3 for general-`α` arithmetic: pure polynomial combination of the uniform bounds with abstract constants. -/
private lemma general_alpha_final_combine
    (α C1p Aα KH Kr0 KM G Mplus r₀ : ℝ)
    (hα0 : 0 < α) (hα1 : α < 1) (hC1_pos : 0 < C1p) (hAα_pos : 0 < Aα)
    (hKH_pos : 0 < KH) (hKr0_pos : 0 < Kr0) (hKM_pos : 0 < KM)
    (hG_pos : 0 < G) (hG_lt1 : G < 1) (hMplus_pos : 0 < Mplus) (hr₀_pos : 0 < r₀)
    (k D SR Nα Mstar : ℕ) (hk : 2 ≤ k)
    (hD_eq : D = 3 * SR + 2 * Mstar + 6 * Nα + 2 * k - 3)
    (hSR_bound : (SR : ℝ) ≤ 2 * (Nα : ℝ) ^ 2 + 4 * (k : ℝ) ^ 2 * (Nα : ℝ) ^ 2 / Mplus +
      576 * C1p * (k : ℝ) ^ 2 * (Nα : ℝ) * harmonicNum Nα * (∑ d ∈ Finset.Icc 1 Nα, r₀⁻¹ ^ (2 * d)))
    (hNα_le : (Nα : ℝ) ≤ Aα * (Real.log ((k : ℝ) / G) / G))
    (hHNα_le : harmonicNum Nα ≤ KH * Real.log ((k : ℝ) / G))
    (hsum_r0 : ∑ d ∈ Finset.Icc 1 Nα, r₀⁻¹ ^ (2 * d) ≤ (Kr0 / (α * G)) * ((k : ℝ) / G) ^ (2 * α / (1 - α)))
    (hMstar_le : (Mstar : ℝ) ≤ KM * ((k : ℝ) / G) * (Real.log ((k : ℝ) / G)) ^ 2) :
    let Ctot : ℝ := 12 * Aα ^ 2 + 3 * (576 * C1p * Aα * KH * (Kr0 / α)) + 2 * KM +
      6 * Aα ^ 2 + 6 * Aα / Real.log 2 + 4 / (Real.log 2) ^ 2
    (D : ℝ) ≤
      Ctot * (((k : ℝ) ^ 2 / (Mplus * G ^ 2)) * (Real.log ((k : ℝ) / G)) ^ 2 +
        ((k : ℝ) / G) ^ (2 + 2 * α / (1 - α)) * (Real.log ((k : ℝ) / G)) ^ 2) := by
  dsimp only
  set Ctot : ℝ := 12 * Aα ^ 2 + 3 * (576 * C1p * Aα * KH * (Kr0 / α)) + 2 * KM +
    6 * Aα ^ 2 + 6 * Aα / Real.log 2 + 4 / (Real.log 2) ^ 2
  set L0 : ℝ := Real.log ((k : ℝ) / G)
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkG_ge2 : (2 : ℝ) ≤ (k : ℝ) / G := by
    rw [le_div_iff₀ hG_pos]; linarith [mul_le_of_le_one_right (by norm_num : (0 : ℝ) ≤ 2) hG_lt1.le]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL0_ge : Real.log 2 ≤ L0 := Real.log_le_log (by norm_num) hkG_ge2
  have hL0_pos : 0 < L0 := lt_of_lt_of_le hlog2_pos hL0_ge
  set Xpow : ℝ := ((k : ℝ) / G) ^ (2 + 2 * α / (1 - α))
  have hXpow_ge_sq : ((k : ℝ) / G) ^ 2 ≤ Xpow := by
    have hexp_pos : 0 ≤ 2 * α / (1 - α) := div_nonneg (by positivity) (by linarith)
    have hsplit : Xpow = ((k : ℝ) / G) ^ 2 * ((k : ℝ) / G) ^ (2 * α / (1 - α)) := by
      dsimp only [Xpow]; rw [Real.rpow_add (by positivity), Real.rpow_two]
    rw [hsplit]
    have hge1 : (1 : ℝ) ≤ ((k : ℝ) / G) ^ (2 * α / (1 - α)) := Real.one_le_rpow (by linarith) hexp_pos
    have hm := mul_le_mul_of_nonneg_left hge1 (sq_nonneg ((k : ℝ) / G))
    linarith
  have hXpow_ge_1 : (k : ℝ) / G ≤ Xpow := by
    have : (k : ℝ) / G ≤ ((k : ℝ) / G) ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ (k : ℝ) / G by linarith) (show (0 : ℝ) ≤ (k : ℝ) / G by positivity)
      rw [sq]; linarith
    linarith
  have hD_le : (D : ℝ) ≤ 3 * (SR : ℝ) + 2 * (Mstar : ℝ) + 6 * (Nα : ℝ) + 2 * (k : ℝ) := by
    have : D ≤ 3 * SR + 2 * Mstar + 6 * Nα + 2 * k := by omega
    exact_mod_cast this
  have hM_term : 3 * (4 * (k : ℝ) ^ 2 * (Nα : ℝ) ^ 2 / Mplus) ≤
      (12 * Aα ^ 2) * (((k : ℝ) ^ 2 / (Mplus * G ^ 2)) * L0 ^ 2) := by
    have hN2 : (Nα : ℝ) ^ 2 ≤ Aα ^ 2 * (L0 ^ 2 / G ^ 2) := by
      have h := pow_le_pow_left₀ (Nat.cast_nonneg Nα) hNα_le 2
      rw [mul_pow, div_pow] at h; exact h
    calc
      3 * (4 * (k : ℝ) ^ 2 * (Nα : ℝ) ^ 2 / Mplus)
          = (12 * (k : ℝ) ^ 2 / Mplus) * (Nα : ℝ) ^ 2 := by ring
      _ ≤ (12 * (k : ℝ) ^ 2 / Mplus) * (Aα ^ 2 * (L0 ^ 2 / G ^ 2)) :=
          mul_le_mul_of_nonneg_left hN2 (by positivity)
      _ = (12 * Aα ^ 2) * (((k : ℝ) ^ 2 / (Mplus * G ^ 2)) * L0 ^ 2) := by ring
  have hG_term : 3 * (576 * C1p * (k : ℝ) ^ 2 * (Nα : ℝ) * harmonicNum Nα * (∑ d ∈ Finset.Icc 1 Nα, r₀⁻¹ ^ (2 * d))) ≤
      (3 * (576 * C1p * Aα * KH * (Kr0 / α))) * (Xpow * L0 ^ 2) := by
    have hHN_nn : 0 ≤ harmonicNum Nα := by unfold harmonicNum; exact Finset.sum_nonneg fun _ _ => by positivity
    have hsum_nn : 0 ≤ ∑ d ∈ Finset.Icc 1 Nα, r₀⁻¹ ^ (2 * d) := Finset.sum_nonneg fun _ _ => by positivity
    have hsplit : ((k : ℝ) / G) ^ 2 * ((k : ℝ) / G) ^ (2 * α / (1 - α)) = Xpow := by
      dsimp only [Xpow]; rw [Real.rpow_add (by positivity), Real.rpow_two]
    calc
      3 * (576 * C1p * (k : ℝ) ^ 2 * (Nα : ℝ) * harmonicNum Nα * (∑ d ∈ Finset.Icc 1 Nα, r₀⁻¹ ^ (2 * d)))
          ≤ 3 * (576 * C1p * (k : ℝ) ^ 2 * (Aα * (L0 / G)) * (KH * L0) *
              ((Kr0 / (α * G)) * ((k : ℝ) / G) ^ (2 * α / (1 - α)))) := by
            have h1 : (Nα : ℝ) * harmonicNum Nα ≤ (Aα * (L0 / G)) * (KH * L0) :=
              mul_le_mul hNα_le hHNα_le hHN_nn (by positivity)
            have h2 := mul_le_mul h1 hsum_r0 hsum_nn (by positivity)
            have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 3 * (576 * C1p * (k : ℝ) ^ 2) by positivity)
            linarith
      _ = (3 * (576 * C1p * Aα * KH * (Kr0 / α))) *
            ((((k : ℝ) / G) ^ 2 * ((k : ℝ) / G) ^ (2 * α / (1 - α))) * L0 ^ 2) := by ring
      _ = (3 * (576 * C1p * Aα * KH * (Kr0 / α))) * (Xpow * L0 ^ 2) := by rw [hsplit]
  have h6N2 : 6 * (Nα : ℝ) ^ 2 ≤ (6 * Aα ^ 2) * (Xpow * L0 ^ 2) := by
    have h1 : (Nα : ℝ) ^ 2 ≤ Aα ^ 2 * ((k : ℝ) / G) ^ 2 * L0 ^ 2 := by
      have hle : (Nα : ℝ) ≤ Aα * ((k : ℝ) / G) * L0 := by
        have : L0 / G ≤ ((k : ℝ) / G) * L0 := by
          have hm := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (k : ℝ) by linarith) (show 0 ≤ L0 / G by positivity)
          linarith [show (k : ℝ) * (L0 / G) = ((k : ℝ) / G) * L0 by ring]
        linarith [mul_le_mul_of_nonneg_left this (show 0 ≤ Aα by linarith)]
      have h2 := pow_le_pow_left₀ (Nat.cast_nonneg Nα) hle 2
      rw [mul_pow, mul_pow] at h2; exact h2
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXpow_ge_sq (show 0 ≤ 6 * Aα ^ 2 by positivity)) (sq_nonneg L0)
    linarith
  have h6N : 6 * (Nα : ℝ) ≤ (6 * Aα / Real.log 2) * (Xpow * L0 ^ 2) := by
    have h1 : 6 * (Nα : ℝ) ≤ 6 * (Aα * (L0 / G)) := mul_le_mul_of_nonneg_left hNα_le (by norm_num)
    have h2 : L0 / G ≤ (1 / Real.log 2) * ((k : ℝ) / G) * L0 ^ 2 := by
      have hL1 : (1 : ℝ) ≤ L0 / Real.log 2 := (one_le_div hlog2_pos).mpr hL0_ge
      have hprod : (1 : ℝ) ≤ (k : ℝ) * (L0 / Real.log 2) := by
        have := mul_le_mul (show (1 : ℝ) ≤ (k : ℝ) by linarith) hL1 (by norm_num) (by positivity)
        linarith
      have h3 := mul_le_mul_of_nonneg_left hprod (show 0 ≤ L0 / G by positivity)
      linarith [show (L0 / G) * ((k : ℝ) * (L0 / Real.log 2)) = (1 / Real.log 2) * ((k : ℝ) / G) * L0 ^ 2 by ring]
    have h3 : (6 * Aα / Real.log 2) * ((k : ℝ) / G) * L0 ^ 2 ≤ (6 * Aα / Real.log 2) * (Xpow * L0 ^ 2) := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXpow_ge_1 (show 0 ≤ 6 * Aα / Real.log 2 by positivity)) (sq_nonneg L0)
      linarith
    have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 6 * Aα by positivity)
    linarith [show 6 * Aα * ((1 / Real.log 2) * ((k : ℝ) / G) * L0 ^ 2) = (6 * Aα / Real.log 2) * ((k : ℝ) / G) * L0 ^ 2 by ring]
  have h2k : 2 * (k : ℝ) ≤ (4 / (Real.log 2) ^ 2) * (Xpow * L0 ^ 2) := by
    have hk_le : (k : ℝ) ≤ (k : ℝ) / G := (le_div_iff₀ hG_pos).mpr (mul_le_of_le_one_right (by positivity) hG_lt1.le)
    have h1 : (1 : ℝ) ≤ (1 / (Real.log 2) ^ 2) * L0 ^ 2 := by
      have := pow_le_pow_left₀ hlog2_pos.le hL0_ge 2
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (sq_pos_of_pos hlog2_pos)]; linarith
    have h2 : 2 * (k : ℝ) ≤ (2 / (Real.log 2) ^ 2) * (Xpow * L0 ^ 2) := by
      have h3 := mul_le_mul (show 2 * (k : ℝ) ≤ 2 * Xpow by linarith) h1 (by norm_num) (by positivity)
      linarith [show 2 * Xpow * ((1 / (Real.log 2) ^ 2) * L0 ^ 2) = (2 / (Real.log 2) ^ 2) * (Xpow * L0 ^ 2) by ring]
    have h3 : (2 / (Real.log 2) ^ 2) * (Xpow * L0 ^ 2) ≤ (4 / (Real.log 2) ^ 2) * (Xpow * L0 ^ 2) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
    linarith
  have h2M : 2 * (Mstar : ℝ) ≤ (2 * KM) * (Xpow * L0 ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hMstar_le (by norm_num : (0 : ℝ) ≤ 2)
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXpow_ge_1 (show 0 ≤ 2 * KM by positivity)) (sq_nonneg L0)
    linarith [show 2 * (KM * ((k : ℝ) / G) * L0 ^ 2) = 2 * KM * ((k : ℝ) / G) * L0 ^ 2 by ring,
      show 2 * KM * Xpow * L0 ^ 2 = (2 * KM) * (Xpow * L0 ^ 2) by ring]
  have h3SR := mul_le_mul_of_nonneg_left hSR_bound (by norm_num : (0 : ℝ) ≤ 3)
  set T1 : ℝ := ((k : ℝ) ^ 2 / (Mplus * G ^ 2)) * L0 ^ 2
  set T2 : ℝ := Xpow * L0 ^ 2
  have hT1_nn : 0 ≤ T1 := by positivity
  have hT2_nn : 0 ≤ T2 := by positivity
  have hC1_le : 12 * Aα ^ 2 ≤ Ctot := by
    dsimp only [Ctot]
    have : 0 ≤ 3 * (576 * C1p * Aα * KH * (Kr0 / α)) + 2 * KM + 6 * Aα ^ 2 + 6 * Aα / Real.log 2 + 4 / (Real.log 2) ^ 2 := by positivity
    linarith
  have hC2_le : 3 * (576 * C1p * Aα * KH * (Kr0 / α)) + 2 * KM + 6 * Aα ^ 2 + 6 * Aα / Real.log 2 + 4 / (Real.log 2) ^ 2 ≤ Ctot := by
    dsimp only [Ctot]; linarith [show 0 ≤ 12 * Aα ^ 2 by positivity]
  have h1 := mul_le_mul_of_nonneg_right hC1_le hT1_nn
  have h2 := mul_le_mul_of_nonneg_right hC2_le hT2_nn
  linarith

/-- Arithmetic assembly for Theorem 2 general-`α` dimension bound. -/
private lemma general_alpha_arith
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (k D SR Nα : ℕ) (hk : 2 ≤ k)
    (G τ Mplus : ℝ) (hτ_pos : 0 < τ) (hG_pos : 0 < G) (hG_lt1 : G < 1)
    (hMplus_pos : 0 < Mplus)
    (hneg_log_r0_pos : 0 < -Real.log (1 - α * G))
    (hneg_log_r0_gt : α * G < -Real.log (1 - α * G))
    (hneg_log_r0_le : -Real.log (1 - α * G) ≤ Real.log (1 / (1 - α)))
    (hlog_ratio_ge : (1 - α) * G ≤ Real.log ((1 - α * G) / τ))
    (hlog_ratio_pos : 0 < Real.log ((1 - α * G) / τ))
    (hratio_conc : (-Real.log (1 - α * G)) / Real.log ((1 - α * G) / τ) ≤ α / (1 - α))
    (hNα_def :
      let C1p : ℝ := 2 + Real.exp (2 + Real.exp 1)
      let Cα : ℝ := 144 * C1p / (1 - α)
      Nα = max 14 (max ⌈2 / (-Real.log (1 - α * G))⌉₊
        ⌈Real.log (Cα * (k : ℝ) / G) / Real.log ((1 - α * G) / τ)⌉₊))
    (hD_eq :
      let η0 : ℝ := 1 / 373248
      let δ : ℝ := (1 - α) * G
      let Mstar : ℕ := max (32 * Nα)
        ⌈(30 * (Nα : ℝ) / η0) *
          (12 + 4 * (k : ℝ) + ((k : ℝ) + 2) * Real.log (Nα : ℝ) + ((k : ℝ) - 1) * Real.log (1 / δ))⌉₊
      D = 3 * SR + 2 * Mstar + 6 * Nα + 2 * k - 3)
    (hSR_bound :
      let C1p : ℝ := 2 + Real.exp (2 + Real.exp 1)
      let r₀ : ℝ := 1 - α * G
      (SR : ℝ) ≤ 2 * (Nα : ℝ) ^ 2 + 4 * (k : ℝ) ^ 2 * (Nα : ℝ) ^ 2 / Mplus +
        576 * C1p * (k : ℝ) ^ 2 * (Nα : ℝ) * harmonicNum Nα * (∑ d ∈ Finset.Icc 1 Nα, r₀⁻¹ ^ (2 * d))) :
    let C1p : ℝ := 2 + Real.exp (2 + Real.exp 1)
    let Cα : ℝ := 144 * C1p / (1 - α)
    let Aα : ℝ := 14 / Real.log 2 + (2 / α + 1) / Real.log 2 + (1 + Real.log Cα / Real.log 2 + 1 / Real.log 2) / (1 - α) + 2
    let Bα : ℝ := Real.log (1 / (1 - α))
    let Kr0 : ℝ := Real.exp (32 * Bα + 4) * Cα ^ (2 * α / (1 - α))
    let KH : ℝ := (1 + Real.log Aα + 2) / Real.log 2 + 2
    let η0 : ℝ := 1 / 373248
    let KM : ℝ := 32 * Aα / Real.log 2 +
      (30 * Aα / η0) * ((12 + 4) / Real.log 2 + 3 * KH + 1 + Bα / Real.log 2) + 2 / (Real.log 2) ^ 2
    let Ctot : ℝ := 12 * Aα ^ 2 + 3 * (576 * C1p * Aα * KH * (Kr0 / α)) + 2 * KM +
      6 * Aα ^ 2 + 6 * Aα / Real.log 2 + 4 / (Real.log 2) ^ 2
    (D : ℝ) ≤
      Ctot * (((k : ℝ) ^ 2 / (Mplus * G ^ 2)) * (Real.log ((k : ℝ) / G)) ^ 2 +
        ((k : ℝ) / G) ^ (2 + 2 * α / (1 - α)) * (Real.log ((k : ℝ) / G)) ^ 2) := by
  dsimp only at hNα_def hD_eq hSR_bound ⊢
  set C1p : ℝ := 2 + Real.exp (2 + Real.exp 1)
  have hC1_pos : 0 < C1p := by linarith [C1prime_gt_100]
  set Cα : ℝ := 144 * C1p / (1 - α)
  have hCα_gt1 : 1 < Cα := by dsimp only [Cα]; rw [one_lt_div (by linarith)]; linarith [C1prime_gt_100]
  have hlogCα_pos : 0 < Real.log Cα := Real.log_pos hCα_gt1
  set Aα : ℝ := 14 / Real.log 2 + (2 / α + 1) / Real.log 2 + (1 + Real.log Cα / Real.log 2 + 1 / Real.log 2) / (1 - α) + 2
  have hAα_gt1 : 1 < Aα := by
    have h1 : 0 < 14 / Real.log 2 := div_pos (by norm_num) (Real.log_pos (by norm_num))
    have h2 : 0 < (2 / α + 1) / Real.log 2 := div_pos (by positivity) (Real.log_pos (by norm_num))
    have h3 : 0 < (1 + Real.log Cα / Real.log 2 + 1 / Real.log 2) / (1 - α) := div_pos (by positivity) (by linarith)
    dsimp only [Aα]; linarith
  set Bα : ℝ := Real.log (1 / (1 - α))
  have hBα_pos : 0 < Bα := Real.log_pos (by rw [one_lt_div (by linarith)]; linarith)
  set Kr0 : ℝ := Real.exp (32 * Bα + 4) * Cα ^ (2 * α / (1 - α))
  have hKr0_pos : 0 < Kr0 := by positivity
  set KH : ℝ := (1 + Real.log Aα + 2) / Real.log 2 + 2
  have hKH_pos : 0 < KH := by
    have : 0 < Real.log Aα := Real.log_pos hAα_gt1
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    dsimp only [KH]; positivity
  set η0 : ℝ := 1 / 373248
  set KM : ℝ := 32 * Aα / Real.log 2 +
    (30 * Aα / η0) * ((12 + 4) / Real.log 2 + 3 * KH + 1 + Bα / Real.log 2) + 2 / (Real.log 2) ^ 2
  have hKM_pos : 0 < KM := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    dsimp only [KM, η0]; positivity
  set r₀ : ℝ := 1 - α * G
  have hr₀_pos : 0 < r₀ := by
    dsimp only [r₀]
    have h1 : α * G < 1 := by
      have := mul_lt_mul_of_pos_left hG_lt1 hα0
      linarith
    linarith
  set δ : ℝ := (1 - α) * G
  have hN14 : 14 ≤ Nα := by rw [hNα_def]; exact le_max_left _ _
  set L0 : ℝ := Real.log ((k : ℝ) / G)
  obtain ⟨hNα_le, hlogNα_le, hHNα_le, hsum_r0⟩ :=
    general_alpha_N_and_r0 α hα0 hα1 k Nα hk G τ hτ_pos hG_pos hG_lt1
      hneg_log_r0_pos hneg_log_r0_gt hneg_log_r0_le hlog_ratio_ge hlog_ratio_pos hratio_conc hNα_def
  change (Nα : ℝ) ≤ Aα * (L0 / G) at hNα_le
  change Real.log (Nα : ℝ) ≤ KH * L0 at hlogNα_le
  change harmonicNum Nα ≤ KH * L0 at hHNα_le
  change ∑ d ∈ Finset.Icc 1 Nα, r₀⁻¹ ^ (2 * d) ≤ (Kr0 / (α * G)) * ((k : ℝ) / G) ^ (2 * α / (1 - α)) at hsum_r0
  set Mstar : ℕ := max (32 * Nα)
    ⌈(30 * (Nα : ℝ) / η0) *
      (12 + 4 * (k : ℝ) + ((k : ℝ) + 2) * Real.log (Nα : ℝ) + ((k : ℝ) - 1) * Real.log (1 / δ))⌉₊
  have hMstar_le : (Mstar : ℝ) ≤ KM * ((k : ℝ) / G) * L0 ^ 2 :=
    general_alpha_Mstar_le α Aα Bα KH G hα0 hα1 (by linarith) rfl hBα_pos hKH_pos hG_pos hG_lt1
      k Nα hk hN14 hNα_le hlogNα_le
  exact general_alpha_final_combine α C1p Aα KH Kr0 KM G Mplus r₀
    hα0 hα1 hC1_pos (by linarith) hKH_pos hKr0_pos hKM_pos hG_pos hG_lt1 hMplus_pos hr₀_pos
    k D SR Nα Mstar hk hD_eq hSR_bound hNα_le hHNα_le hsum_r0 hMstar_le

/-- Theorem 2 general-`α` realization-dimension bound, parameterized on `hsubdiv : SubdivTheorem`. -/
theorem theorem_2_general_alpha_bound_of (hsubdiv : SubdivTheorem)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (R : Subring ℝ), R ≠ ⊥ →
      ∀ {k : ℕ} (Λ : Fin k → ℂ), 2 ≤ k → SatisfiesBH R Λ →
        ∃ (D : ℕ) (A : Matrix (Fin D) (Fin D) ℝ),
          MatrixOverRNonneg R A ∧ IsPrimitive A ∧ HasNonzeroSpectrum A Λ ∧
          (D : ℝ) ≤
            C * (((k : ℝ) ^ 2 / (traceFloor Λ * (spectralGap Λ) ^ 2)) *
                (Real.log ((k : ℝ) / spectralGap Λ)) ^ 2 +
              ((k : ℝ) / spectralGap Λ) ^ (2 + 2 * α / (1 - α)) *
                (Real.log ((k : ℝ) / spectralGap Λ)) ^ 2) := by
  set C1p : ℝ := 2 + Real.exp (2 + Real.exp 1)
  have hC1_pos : 0 < C1p := by linarith [C1prime_gt_100]
  set Cα : ℝ := 144 * C1p / (1 - α)
  have hCα_gt1 : 1 < Cα := by
    dsimp only [Cα]; rw [one_lt_div (by linarith)]; linarith [C1prime_gt_100]
  have hlogCα_pos : 0 < Real.log Cα := Real.log_pos hCα_gt1
  set Aα : ℝ := 14 / Real.log 2 + (2 / α + 1) / Real.log 2 + (1 + Real.log Cα / Real.log 2 + 1 / Real.log 2) / (1 - α) + 2
  have hAα_gt1 : 1 < Aα := by
    have h1 : 0 < 14 / Real.log 2 := div_pos (by norm_num) (Real.log_pos (by norm_num))
    have h2 : 0 < (2 / α + 1) / Real.log 2 := div_pos (by positivity) (Real.log_pos (by norm_num))
    have h3 : 0 < (1 + Real.log Cα / Real.log 2 + 1 / Real.log 2) / (1 - α) := div_pos (by positivity) (by linarith)
    dsimp only [Aα]; linarith
  set Bα : ℝ := Real.log (1 / (1 - α))
  have hBα_pos : 0 < Bα := Real.log_pos (by rw [one_lt_div (by linarith)]; linarith)
  set Kr0 : ℝ := Real.exp (32 * Bα + 4) * Cα ^ (2 * α / (1 - α))
  have hKr0_pos : 0 < Kr0 := by positivity
  set KH : ℝ := (1 + Real.log Aα + 2) / Real.log 2 + 2
  have hKH_pos : 0 < KH := by
    have : 0 < Real.log Aα := Real.log_pos hAα_gt1
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    dsimp only [KH]; positivity
  set η0 : ℝ := 1 / 373248
  set KM : ℝ := 32 * Aα / Real.log 2 +
    (30 * Aα / η0) * ((12 + 4) / Real.log 2 + 3 * KH + 1 + Bα / Real.log 2) + 2 / (Real.log 2) ^ 2
  have hKM_pos : 0 < KM := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    dsimp only [KM, η0]; positivity
  set Ctot : ℝ := 12 * Aα ^ 2 + 3 * (576 * C1p * Aα * KH * (Kr0 / α)) + 2 * KM +
    6 * Aα ^ 2 + 6 * Aα / Real.log 2 + 4 / (Real.log 2) ^ 2
  refine ⟨Ctot, by have : 0 < Real.log 2 := Real.log_pos (by norm_num); dsimp only [Ctot]; positivity, ?_⟩
  intro R hR k Λ hk hBH
  have hBH_orig := hBH
  obtain ⟨h_nz, ⟨i₀, lam₁, hlam₁_pos, hΛi₀, hdom⟩, _, _⟩ := hBH
  have hpr : perronRoot Λ = lam₁ := perronRoot_eq_of_perron hlam₁_pos hΛi₀ hdom
  obtain ⟨hρ_pos, hρ_lt, _, _⟩ := secondaryRadius_spec hk h_nz hlam₁_pos hΛi₀ hdom
  set G : ℝ := spectralGap Λ
  set τ : ℝ := secondaryRadius Λ / perronRoot Λ
  have hG_eq : G = 1 - τ := rfl
  have hτ_pos : 0 < τ := div_pos hρ_pos (hpr ▸ hlam₁_pos)
  have hτ_lt1 : τ < 1 := (div_lt_one (hpr ▸ hlam₁_pos)).mpr hρ_lt
  have hG_pos : 0 < G := by linarith
  have hG_lt1 : G < 1 := by linarith
  have hMplus_pos : 0 < traceFloor Λ := (section_1_trace_floor_pos_proved R Λ hk hBH_orig).2.2
  set r₀ : ℝ := 1 - α * G
  set δ : ℝ := (1 - α) * G
  have hr₀_gt : 1 - α < r₀ := by dsimp only [r₀]; nlinarith
  have hr₀_pos : 0 < r₀ := by linarith
  have hr₀_lt1 : r₀ < 1 := by dsimp only [r₀]; nlinarith
  have hτ_lt_r0 : τ < r₀ := by dsimp only [r₀]; nlinarith
  have hneg_log_r0_pos : 0 < -Real.log r₀ := by
    have : Real.log r₀ < 0 := Real.log_neg hr₀_pos hr₀_lt1
    linarith
  have hneg_log_r0_gt : α * G < -Real.log r₀ := by
    have hlt : Real.log r₀ < r₀ - 1 := by
      have h2 := Real.add_one_lt_exp (show r₀ - 1 ≠ 0 by linarith)
      have h3 : r₀ < Real.exp (r₀ - 1) := by linarith
      have := Real.log_lt_log hr₀_pos h3
      rwa [Real.log_exp] at this
    dsimp only [r₀] at hlt; linarith
  have hneg_log_r0_le : -Real.log r₀ ≤ Bα := by
    have h1 : Real.log (1 - α) < Real.log r₀ := Real.log_lt_log (by linarith) hr₀_gt
    have h2 : Bα = -Real.log (1 - α) := by
      dsimp only [Bα]; rw [Real.log_div (by norm_num) (by linarith), Real.log_one, zero_sub]
    linarith
  have h1_sub_ratio : δ ≤ 1 - τ / r₀ := by
    have heq : 1 - τ / r₀ = δ / r₀ := by
      rw [sub_eq_iff_eq_add, ← add_div, eq_div_iff hr₀_pos.ne']
      dsimp only [r₀, δ]; rw [hG_eq]; ring
    rw [heq]; exact (le_div_iff₀ hr₀_pos).mpr (by nlinarith [show 0 < δ by dsimp only [δ]; positivity])
  have hlog_ratio_ge : (1 - α) * G ≤ Real.log (r₀ / τ) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hτ_pos hr₀_pos)
    rw [Real.log_div hτ_pos.ne' hr₀_pos.ne'] at h
    rw [Real.log_div hr₀_pos.ne' hτ_pos.ne']
    dsimp only [δ] at h1_sub_ratio
    linarith
  have hlog_ratio_pos : 0 < Real.log (r₀ / τ) := lt_of_lt_of_le (by positivity) hlog_ratio_ge
  have hratio_conc : (-Real.log r₀) / Real.log (r₀ / τ) ≤ α / (1 - α) := by
    have hconv := exp_alpha_log_le_convex hα0.le hα1.le hτ_pos
    have hconv_r0 : Real.exp (α * Real.log τ) ≤ r₀ := by
      have : (1 - α) + α * τ = r₀ := by dsimp only [r₀]; rw [hG_eq]; ring
      linarith
    have hlog_c : α * Real.log τ ≤ Real.log r₀ := by
      have := Real.log_le_log (Real.exp_pos _) hconv_r0
      rwa [Real.log_exp] at this
    have hlog_rt : Real.log (r₀ / τ) = (-Real.log τ) - (-Real.log r₀) := by
      rw [Real.log_div hr₀_pos.ne' hτ_pos.ne']; ring
    rw [div_le_div_iff₀ hlog_ratio_pos (by linarith), hlog_rt]
    nlinarith
  set Nα : ℕ := max 14 (max ⌈2 / (-Real.log r₀)⌉₊ ⌈Real.log (Cα * (k : ℝ) / G) / Real.log (r₀ / τ)⌉₊)
  have hN14 : 14 ≤ Nα := le_max_left _ _
  have hN_ge_br : 2 / (-Real.log r₀) ≤ (Nα : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_left _ _) (le_max_right 14 _))
  have hN_ge_tau : Real.log (Cα * (k : ℝ) / G) / Real.log (r₀ / τ) ≤ (Nα : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) (le_max_right 14 _))
  have hr₀_br : Real.exp (1.5 / (Nα : ℝ)) < r₀⁻¹ := by
    have hNpos : (0 : ℝ) < (Nα : ℝ) := by positivity
    have h1 : 1.5 / (Nα : ℝ) < -Real.log r₀ := by
      have h2 := (div_le_iff₀ hneg_log_r0_pos).mp hN_ge_br
      rw [div_lt_iff₀ hNpos]; linarith
    have h2 : Real.exp (-Real.log r₀) = r₀⁻¹ := by rw [Real.exp_neg, Real.exp_log hr₀_pos]
    rw [← h2]; exact Real.exp_lt_exp.mpr h1
  have hτ_cond :
      let ratio : ℝ := τ / r₀
      ratio ^ (Nα + 1) / (((Nα + 1 : ℕ) : ℝ) * (1 - ratio)) ≤ 1 / (144 * C1p * (k : ℝ) * (Nα : ℝ)) := by
    dsimp only
    set ratio : ℝ := τ / r₀
    have hrat_pos : 0 < ratio := div_pos hτ_pos hr₀_pos
    have hrat_lt1 : ratio < 1 := (div_lt_one hr₀_pos).mpr hτ_lt_r0
    have hpow_le : ratio ^ (Nα + 1) ≤ G / (Cα * (k : ℝ)) := by
      have h1 : ratio = Real.exp (-Real.log (r₀ / τ)) := by
        rw [Real.exp_neg, Real.exp_log (div_pos hr₀_pos hτ_pos), inv_div]
      calc
        ratio ^ (Nα + 1) ≤ ratio ^ Nα := pow_le_pow_of_le_one hrat_pos.le hrat_lt1.le (Nat.le_succ Nα)
        _ = Real.exp (-((Nα : ℝ) * Real.log (r₀ / τ))) := by
            rw [h1, ← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-Real.log (Cα * (k : ℝ) / G)) := by
            refine Real.exp_le_exp.mpr ?_
            have := (div_le_iff₀ hlog_ratio_pos).mp hN_ge_tau; linarith
        _ = G / (Cα * (k : ℝ)) := by
            rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    have hden_ge : (Nα : ℝ) * δ ≤ ((Nα + 1 : ℕ) : ℝ) * (1 - ratio) :=
      mul_le_mul (by exact_mod_cast Nat.le_succ Nα) h1_sub_ratio (by dsimp only [δ]; positivity) (by positivity)
    calc
      ratio ^ (Nα + 1) / (((Nα + 1 : ℕ) : ℝ) * (1 - ratio))
          ≤ (G / (Cα * (k : ℝ))) / ((Nα : ℝ) * δ) :=
            div_le_div₀ (by positivity) hpow_le (by dsimp only [δ]; positivity) hden_ge
      _ = 1 / (144 * C1p * (k : ℝ) * (Nα : ℝ)) := by
            dsimp only [Cα, δ]; field_simp [hG_pos.ne', (show 1 - α ≠ 0 by linarith)]
  obtain ⟨D, SR, A, hA_R, hA_prim, hA_spec, hD_eq, hSR_bound⟩ :=
    size_bound_realization_core hsubdiv R hR Λ hk hBH_orig Nα hN14 r₀ δ
      hr₀_pos hr₀_lt1 hτ_lt_r0 hr₀_br (by dsimp only [δ]; positivity) h1_sub_ratio hτ_cond
  exact ⟨D, A, hA_R, hA_prim, hA_spec,
    general_alpha_arith α hα0 hα1 k D SR Nα hk G τ (traceFloor Λ) hτ_pos hG_pos hG_lt1
      hMplus_pos hneg_log_r0_pos hneg_log_r0_gt hneg_log_r0_le hlog_ratio_ge hlog_ratio_pos
      hratio_conc rfl hD_eq hSR_bound⟩

/-! ### Part 4: Universal trace scaling exponent `ν_*(k) = 1` -/

/-- Universal trace scaling exponent `\nu_*(k) = 1` wired directly from
`theorem_2_explicit_dimension_bound_of` and `JLL.lean`. -/
theorem theorem_2_trace_scaling_exponent_eq_one_wired (hsubdiv : SubdivTheorem)
    (R : Subring ℝ) (hR : R ≠ ⊥) (k : ℕ) (hk : 3 ≤ k) :
    sInf { ν : ℝ | ValidTraceExponent R k ν } = 1 :=
  theorem_2_trace_scaling_exponent_eq_one_of R hR k hk
    (fun Λ hBH => theorem_2_explicit_dimension_bound_of hsubdiv R hR Λ (by omega) hBH)

end BoyleHandelman.Proofs

