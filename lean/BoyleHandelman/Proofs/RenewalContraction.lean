/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import BoyleHandelman.Defs.Construction
import all BoyleHandelman.Defs.Construction
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

public section

namespace BoyleHandelman.Proofs

open BoyleHandelman

/-! ### Basic unfolding and bounds for `renewalSeq` -/

lemma renewalPrefix_eq (N : ℕ) (p : ℕ → ℝ) :
    ∀ (n : ℕ) (k : Fin (n + 1)), renewalPrefix N p n k = renewalSeq N p k.val
  | 0, k => by
    have hk0 : k.val = 0 := Nat.lt_one_iff.mp k.isLt
    have hk : k = ⟨0, Nat.lt_succ_self 0⟩ := Fin.ext hk0
    subst hk
    rfl
  | n + 1, k => by
    by_cases hk : k.val ≤ n
    · simp only [renewalPrefix, hk, ↓reduceDIte]
      exact renewalPrefix_eq N p n ⟨k.val, Nat.lt_succ_of_le hk⟩
    · have hkeq : k.val = n + 1 := by omega
      have hkf : k = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := Fin.ext hkeq
      subst hkf
      rfl

lemma renewalSeq_zero (N : ℕ) (p : ℕ → ℝ) : renewalSeq N p 0 = 1 := by
  unfold renewalSeq renewalPrefix
  rfl

lemma renewalSeq_succ (N : ℕ) (p : ℕ → ℝ) (s : ℕ) :
    renewalSeq N p (s + 1) =
      ∑ j ∈ Finset.Icc (N + 1) (min (s + 1) (2 * N)), p j * renewalSeq N p (s + 1 - j) := by
  have h1 : renewalSeq N p (s + 1) =
      renewalPrefix N p (s + 1) ⟨s + 1, Nat.lt_succ_self (s + 1)⟩ := rfl
  rw [h1]
  simp only [renewalPrefix, show ¬ s + 1 ≤ s by omega, ↓reduceDIte]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_Icc] at hj
  have hlt : s + 1 - j ≤ s := by omega
  simp only [hlt, ↓reduceDIte]
  rw [renewalPrefix_eq]

lemma renewalSeq_eq_sum_ite (N : ℕ) (p : ℕ → ℝ) (s : ℕ) (hs : 1 ≤ s) :
    renewalSeq N p s =
      ∑ j ∈ Finset.Icc (N + 1) (2 * N),
        if j ≤ s then p j * renewalSeq N p (s - j) else 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  rw [renewalSeq_succ, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext j
  simp only [Finset.mem_Icc, Finset.mem_filter]
  omega

lemma renewalSeq_eq_sum_of_ge (N : ℕ) (p : ℕ → ℝ) (s : ℕ) (hN : 1 ≤ N) (hs : 2 * N ≤ s) :
    renewalSeq N p s =
      ∑ j ∈ Finset.Icc (N + 1) (2 * N), p j * renewalSeq N p (s - j) := by
  rw [renewalSeq_eq_sum_ite N p s (by omega)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_Icc] at hj
  simp only [show j ≤ s by omega, ↓reduceIte]

lemma renewalSeq_eq_zero_of_le (N : ℕ) (p : ℕ → ℝ) (s : ℕ) (hs1 : 1 ≤ s) (hsN : s ≤ N) :
    renewalSeq N p s = 0 := by
  rw [renewalSeq_eq_sum_ite N p s hs1]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [Finset.mem_Icc] at hj
  simp only [show ¬ j ≤ s by omega, ↓reduceIte]

lemma renewalSeq_eq_p_of_mem_Icc (N : ℕ) (p : ℕ → ℝ) (s : ℕ)
    (hs1 : N + 1 ≤ s) (hs2 : s ≤ 2 * N) :
    renewalSeq N p s = p s := by
  rw [renewalSeq_eq_sum_ite N p s (by omega)]
  rw [Finset.sum_eq_single s]
  · simp [renewalSeq_zero]
  · intro j hj hne
    rw [Finset.mem_Icc] at hj
    split_ifs with hle
    · have hsub1 : 1 ≤ s - j := by omega
      have hsubN : s - j ≤ N := by omega
      rw [renewalSeq_eq_zero_of_le N p (s - j) hsub1 hsubN, mul_zero]
    · rfl
  · intro hnot
    exact (hnot (Finset.mem_Icc.mpr ⟨hs1, hs2⟩)).elim

lemma renewalSeq_nonneg (N : ℕ) (p : ℕ → ℝ)
    (hp : ∀ j : ℕ, N + 1 ≤ j → j ≤ 2 * N → 0 ≤ p j) :
    ∀ s : ℕ, 0 ≤ renewalSeq N p s := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · rw [renewalSeq_zero]; norm_num
    · rw [renewalSeq_eq_sum_ite N p s hs]
      refine Finset.sum_nonneg fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      split_ifs with hle
      · exact mul_nonneg (hp j hj.1 hj.2) (ih (s - j) (by omega))
      · exact le_rfl

lemma renewalSeq_le_four_div (N : ℕ) (hN : 1 ≤ N) (p : ℕ → ℝ)
    (hp_nn : ∀ j : ℕ, N + 1 ≤ j → j ≤ 2 * N → 0 ≤ p j)
    (hp_hi : ∀ j : ℕ, N + 1 ≤ j → j ≤ 2 * N → p j ≤ 4 / (N : ℝ))
    (hp_sum : ∑ j ∈ Finset.Icc (N + 1) (2 * N), p j = 1) :
    ∀ s : ℕ, 1 ≤ s → renewalSeq N p s ≤ 4 / (N : ℝ) := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro hs
    by_cases h1 : s ≤ N
    · rw [renewalSeq_eq_zero_of_le N p s hs h1]
      positivity
    · by_cases h2 : s ≤ 2 * N
      · rw [renewalSeq_eq_p_of_mem_Icc N p s (by omega) h2]
        exact hp_hi s (by omega) h2
      · rw [renewalSeq_eq_sum_of_ge N p s hN (by omega)]
        calc
          ∑ j ∈ Finset.Icc (N + 1) (2 * N), p j * renewalSeq N p (s - j)
              ≤ ∑ j ∈ Finset.Icc (N + 1) (2 * N), p j * (4 / (N : ℝ)) := by
                refine Finset.sum_le_sum fun j hj => ?_
                rw [Finset.mem_Icc] at hj
                exact mul_le_mul_of_nonneg_left (ih (s - j) (by omega) (by omega))
                  (hp_nn j hj.1 hj.2)
          _ = (∑ j ∈ Finset.Icc (N + 1) (2 * N), p j) * (4 / (N : ℝ)) := by
                rw [← Finset.sum_mul]
          _ = 4 / (N : ℝ) := by rw [hp_sum, one_mul]

/-! ### Lemma A.1: Renewal lower bound -/

theorem lemma_A_1_renewal_lower_proved (N : ℕ) (hN : 14 ≤ N) (p : ℕ → ℝ)
    (hp_lo : ∀ j : ℕ, N + 1 ≤ j → j ≤ 2 * N → (1 : ℝ) / (6 * (N : ℝ)) ≤ p j)
    (_hp_hi : ∀ j : ℕ, N + 1 ≤ j → j ≤ 2 * N → p j ≤ 4 / (N : ℝ))
    (hp_sum : ∑ j ∈ Finset.Icc (N + 1) (2 * N), p j = 1) :
    ∀ s : ℕ, 3 * N + 2 ≤ s →
      (1 : ℝ) / (62208 * (N : ℝ)) ≤ renewalSeq N p s := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN14 : (14 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hp_nn : ∀ j : ℕ, N + 1 ≤ j → j ≤ 2 * N → 0 ≤ p j := fun j h1 h2 =>
    le_trans (by positivity) (hp_lo j h1 h2)
  have hu_nn : ∀ s : ℕ, 0 ≤ renewalSeq N p s := renewalSeq_nonneg N p hp_nn
  -- Range (1): s ∈ [N + 1, 2N]
  have hR1 : ∀ s : ℕ, N + 1 ≤ s → s ≤ 2 * N → (1 : ℝ) / (6 * (N : ℝ)) ≤ renewalSeq N p s := by
    intro s h1 h2
    rw [renewalSeq_eq_p_of_mem_Icc N p s h1 h2]
    exact hp_lo s h1 h2
  -- Range (2): s ∈ [2N + 2, 3N + 1]
  have hR2 : ∀ s : ℕ, 2 * N + 2 ≤ s → s ≤ 3 * N + 1 →
      ((s - 2 * N - 1 : ℕ) : ℝ) / (36 * (N : ℝ) ^ 2) ≤ renewalSeq N p s := by
    intro s h1 h2
    rw [renewalSeq_eq_sum_of_ge N p s (by omega) (by omega)]
    have hsub : Finset.Icc (N + 1) (s - (N + 1)) ⊆ Finset.Icc (N + 1) (2 * N) := by
      intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
    have hcard : (Finset.Icc (N + 1) (s - (N + 1))).card = s - 2 * N - 1 := by
      rw [Nat.card_Icc]; omega
    calc
      ((s - 2 * N - 1 : ℕ) : ℝ) / (36 * (N : ℝ) ^ 2)
          = ∑ _j ∈ Finset.Icc (N + 1) (s - (N + 1)),
              ((1 : ℝ) / (6 * (N : ℝ))) * ((1 : ℝ) / (6 * (N : ℝ))) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]
            ring
      _ ≤ ∑ j ∈ Finset.Icc (N + 1) (s - (N + 1)), p j * renewalSeq N p (s - j) := by
            refine Finset.sum_le_sum fun j hj => ?_
            rw [Finset.mem_Icc] at hj
            exact mul_le_mul (hp_lo j hj.1 (by omega))
              (hR1 (s - j) (by omega) (by omega)) (by positivity) (hp_nn j hj.1 (by omega))
      _ ≤ ∑ j ∈ Finset.Icc (N + 1) (2 * N), p j * renewalSeq N p (s - j) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ => ?_
            rw [Finset.mem_Icc] at hj
            exact mul_nonneg (hp_nn j hj.1 hj.2) (hu_nn _)
  -- Range (3): s ∈ [3N + 2, 4N]
  have hR3 : ∀ s : ℕ, 3 * N + 2 ≤ s → s ≤ 4 * N →
      (1 : ℝ) / (3456 * (N : ℝ)) ≤ renewalSeq N p s := by
    intro s h1 h2
    set t : ℕ := s - (3 * N + 1)
    have ht1 : 1 ≤ t := by omega
    have ht2 : t ≤ N - 1 := by omega
    have hs_eq : s = 3 * N + 1 + t := by omega
    rw [renewalSeq_eq_sum_of_ge N p s (by omega) (by omega)]
    by_cases hhalf : 2 * t ≤ N
    · -- Case 3a: 1 ≤ t ≤ N/2, j ∈ [N + 1 + t, 2N] gives s - j ∈ [N + 1 + t, 2N]
      have hsub : Finset.Icc (N + 1 + t) (2 * N) ⊆ Finset.Icc (N + 1) (2 * N) := by
        intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
      have hcard : (Finset.Icc (N + 1 + t) (2 * N)).card = N - t := by
        rw [Nat.card_Icc]; omega
      have hNt_ge : (N : ℝ) / 2 ≤ ((N - t : ℕ) : ℝ) := by
        have hle : N ≤ 2 * (N - t) := by omega
        have hleR : (N : ℝ) ≤ 2 * ((N - t : ℕ) : ℝ) := by exact_mod_cast hle
        linarith
      calc
        (1 : ℝ) / (3456 * (N : ℝ))
            ≤ (1 : ℝ) / (72 * (N : ℝ)) := by
              gcongr; norm_num
        _ ≤ ((N - t : ℕ) : ℝ) * (((1 : ℝ) / (6 * (N : ℝ))) * ((1 : ℝ) / (6 * (N : ℝ)))) := by
              have hmul : (N : ℝ) / 2 * (1 / (36 * (N : ℝ) ^ 2)) = 1 / (72 * (N : ℝ)) := by
                field_simp; ring
              have hmul2 : ((1 : ℝ) / (6 * (N : ℝ))) * ((1 : ℝ) / (6 * (N : ℝ))) =
                  1 / (36 * (N : ℝ) ^ 2) := by ring
              rw [hmul2, ← hmul]
              exact mul_le_mul_of_nonneg_right hNt_ge (by positivity)
        _ = ∑ _j ∈ Finset.Icc (N + 1 + t) (2 * N),
              ((1 : ℝ) / (6 * (N : ℝ))) * ((1 : ℝ) / (6 * (N : ℝ))) := by
              rw [Finset.sum_const, hcard, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.Icc (N + 1 + t) (2 * N), p j * renewalSeq N p (s - j) := by
              refine Finset.sum_le_sum fun j hj => ?_
              rw [Finset.mem_Icc] at hj
              exact mul_le_mul (hp_lo j (by omega) hj.2)
                (hR1 (s - j) (by omega) (by omega)) (by positivity) (hp_nn j (by omega) hj.2)
        _ ≤ ∑ j ∈ Finset.Icc (N + 1) (2 * N), p j * renewalSeq N p (s - j) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ => ?_
              rw [Finset.mem_Icc] at hj
              exact mul_nonneg (hp_nn j hj.1 hj.2) (hu_nn _)
    · -- Case 3b: N/2 < t ≤ N - 1, use j ∈ [N + 1, N + t - h] where h = (t + 1)/2
      set h : ℕ := (t + 1) / 2
      set f : ℕ := t / 2
      have hfh : f + h = t := by omega
      have h_fh_ge : N ^ 2 ≤ 16 * (f * h) := by
        have h2t : N + 1 ≤ 2 * t := by omega
        have h4fh : t ^ 2 - 1 ≤ 4 * (f * h) := by
          rcases Nat.even_or_odd t with ⟨k, hk⟩ | ⟨k, hk⟩
          · have hf : f = k := by omega
            have hh : h = k := by omega
            rw [hf, hh, hk]
            have : (k + k) ^ 2 = 4 * (k * k) := by ring
            omega
          · have hf : f = k := by omega
            have hh : h = k + 1 := by omega
            rw [hf, hh, hk]
            have : (2 * k + 1) ^ 2 - 1 = 4 * (k * (k + 1)) := by
              have h1 : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
              omega
            omega
        have hsq : N ^ 2 + 4 ≤ (2 * t) ^ 2 := by
          have : (N + 1) ^ 2 ≤ (2 * t) ^ 2 := Nat.pow_le_pow_left h2t 2
          nlinarith
        have h4 : 4 * (t ^ 2 - 1) = (2 * t) ^ 2 - 4 := by
          have ht2ge : 1 ≤ t ^ 2 := by nlinarith
          have : (2 * t) ^ 2 = 4 * t ^ 2 := by ring
          omega
        omega
      have hfhR : (N : ℝ) ^ 2 ≤ 16 * ((f : ℝ) * (h : ℝ)) := by exact_mod_cast h_fh_ge
      have hsub : Finset.Icc (N + 1) (N + f) ⊆ Finset.Icc (N + 1) (2 * N) := by
        intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
      have hcard : (Finset.Icc (N + 1) (N + f)).card = f := by
        rw [Nat.card_Icc]; omega
      calc
        (1 : ℝ) / (3456 * (N : ℝ))
            = (N : ℝ) ^ 2 / (16 * (216 * (N : ℝ) ^ 3)) := by field_simp; ring
        _ ≤ (16 * ((f : ℝ) * (h : ℝ))) / (16 * (216 * (N : ℝ) ^ 3)) := by
              exact div_le_div_of_nonneg_right hfhR (by positivity)
        _ = (f : ℝ) * (((1 : ℝ) / (6 * (N : ℝ))) * ((h : ℝ) / (36 * (N : ℝ) ^ 2))) := by
              field_simp; ring
        _ = ∑ _j ∈ Finset.Icc (N + 1) (N + f),
              ((1 : ℝ) / (6 * (N : ℝ))) * ((h : ℝ) / (36 * (N : ℝ) ^ 2)) := by
              rw [Finset.sum_const, hcard, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.Icc (N + 1) (N + f), p j * renewalSeq N p (s - j) := by
              refine Finset.sum_le_sum fun j hj => ?_
              rw [Finset.mem_Icc] at hj
              have h_s_j_lo : 2 * N + 2 ≤ s - j := by omega
              have h_s_j_hi : s - j ≤ 3 * N + 1 := by omega
              have h_h_le : (h : ℝ) ≤ ((s - j - 2 * N - 1 : ℕ) : ℝ) := by
                exact_mod_cast (by omega : h ≤ s - j - 2 * N - 1)
              have hu_ge : (h : ℝ) / (36 * (N : ℝ) ^ 2) ≤ renewalSeq N p (s - j) :=
                le_trans (div_le_div_of_nonneg_right h_h_le (by positivity))
                  (hR2 (s - j) h_s_j_lo h_s_j_hi)
              exact mul_le_mul (hp_lo j hj.1 (by omega)) hu_ge (by positivity)
                (hp_nn j hj.1 (by omega))
        _ ≤ ∑ j ∈ Finset.Icc (N + 1) (2 * N), p j * renewalSeq N p (s - j) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ => ?_
              rw [Finset.mem_Icc] at hj
              exact mul_nonneg (hp_nn j hj.1 hj.2) (hu_nn _)
  -- Range (4): s ∈ [4N + 1, 5N + 1]
  have hR4 : ∀ s : ℕ, 4 * N + 1 ≤ s → s ≤ 5 * N + 1 →
      (1 : ℝ) / (62208 * (N : ℝ)) ≤ renewalSeq N p s := by
    intro s h1 h2
    set t : ℕ := s - 4 * N
    have ht1 : 1 ≤ t := by omega
    have ht2 : t ≤ N + 1 := by omega
    have hs_eq : s = 4 * N + t := by omega
    rw [renewalSeq_eq_sum_of_ge N p s (by omega) (by omega)]
    by_cases hhalf : 2 * t ≤ N
    · -- Case 4a: 1 ≤ t ≤ N/2, choose j ∈ [N + t, N + t + ⌊N/2⌋ - 1] so s - j ∈ [2N + ⌈N/2⌉ + 1, 3N]
      set qN : ℕ := N / 2
      have h3q : N ≤ 3 * qN := by omega
      have h3qR : (N : ℝ) ≤ 3 * (qN : ℝ) := by exact_mod_cast h3q
      have hsub : Finset.Icc (N + t) (N + t + qN - 1) ⊆ Finset.Icc (N + 1) (2 * N) := by
        intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
      have hcard : (Finset.Icc (N + t) (N + t + qN - 1)).card = qN := by
        rw [Nat.card_Icc]; omega
      calc
        (1 : ℝ) / (62208 * (N : ℝ))
            ≤ (1 : ℝ) / (1296 * (N : ℝ)) := by gcongr; norm_num
        _ = (N : ℝ) / (3 * (432 * (N : ℝ) ^ 2)) := by field_simp; ring
        _ ≤ (3 * (qN : ℝ)) / (3 * (432 * (N : ℝ) ^ 2)) := by
              exact div_le_div_of_nonneg_right h3qR (by positivity)
        _ = (qN : ℝ) * (((1 : ℝ) / (6 * (N : ℝ))) * ((1 : ℝ) / (72 * (N : ℝ)))) := by
              field_simp; ring
        _ = ∑ _j ∈ Finset.Icc (N + t) (N + t + qN - 1),
              ((1 : ℝ) / (6 * (N : ℝ))) * ((1 : ℝ) / (72 * (N : ℝ))) := by
              rw [Finset.sum_const, hcard, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.Icc (N + t) (N + t + qN - 1), p j * renewalSeq N p (s - j) := by
              refine Finset.sum_le_sum fun j hj => ?_
              rw [Finset.mem_Icc] at hj
              have h_s_j_lo : 2 * N + 2 ≤ s - j := by omega
              have h_s_j_hi : s - j ≤ 3 * N + 1 := by omega
              have h_diff : N ≤ 2 * (s - j - 2 * N - 1) := by omega
              have h_diffR : (N : ℝ) ≤ 2 * ((s - j - 2 * N - 1 : ℕ) : ℝ) := by
                exact_mod_cast h_diff
              have hu_ge : (1 : ℝ) / (72 * (N : ℝ)) ≤ renewalSeq N p (s - j) := by
                calc
                  (1 : ℝ) / (72 * (N : ℝ))
                      = (N : ℝ) / (2 * (36 * (N : ℝ) ^ 2)) := by field_simp; ring
                  _ ≤ (2 * ((s - j - 2 * N - 1 : ℕ) : ℝ)) / (2 * (36 * (N : ℝ) ^ 2)) := by
                        exact div_le_div_of_nonneg_right h_diffR (by positivity)
                  _ = ((s - j - 2 * N - 1 : ℕ) : ℝ) / (36 * (N : ℝ) ^ 2) := by
                        field_simp
                  _ ≤ renewalSeq N p (s - j) := hR2 (s - j) h_s_j_lo h_s_j_hi
              exact mul_le_mul (hp_lo j (by omega) (by omega)) hu_ge (by positivity)
                (hp_nn j (by omega) (by omega))
        _ ≤ ∑ j ∈ Finset.Icc (N + 1) (2 * N), p j * renewalSeq N p (s - j) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ => ?_
              rw [Finset.mem_Icc] at hj
              exact mul_nonneg (hp_nn j hj.1 hj.2) (hu_nn _)
    · -- Case 4b: N/2 < t ≤ N + 1, choose j ∈ [N + 1, N + t - 2] so s - j ∈ [3N + 2, 3N + t - 1] ⊆ [3N + 2, 4N]
      have h3tm2 : N ≤ 3 * (t - 2) := by omega
      have h3tm2R : (N : ℝ) ≤ 3 * ((t - 2 : ℕ) : ℝ) := by exact_mod_cast h3tm2
      have hsub : Finset.Icc (N + 1) (N + t - 2) ⊆ Finset.Icc (N + 1) (2 * N) := by
        intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
      have hcard : (Finset.Icc (N + 1) (N + t - 2)).card = t - 2 := by
        rw [Nat.card_Icc]; omega
      calc
        (1 : ℝ) / (62208 * (N : ℝ))
            = (N : ℝ) / (3 * (20736 * (N : ℝ) ^ 2)) := by field_simp; norm_num
        _ ≤ (3 * ((t - 2 : ℕ) : ℝ)) / (3 * (20736 * (N : ℝ) ^ 2)) := by
              exact div_le_div_of_nonneg_right h3tm2R (by positivity)
        _ = ((t - 2 : ℕ) : ℝ) * (((1 : ℝ) / (6 * (N : ℝ))) * ((1 : ℝ) / (3456 * (N : ℝ)))) := by
              field_simp; ring
        _ = ∑ _j ∈ Finset.Icc (N + 1) (N + t - 2),
              ((1 : ℝ) / (6 * (N : ℝ))) * ((1 : ℝ) / (3456 * (N : ℝ))) := by
              rw [Finset.sum_const, hcard, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.Icc (N + 1) (N + t - 2), p j * renewalSeq N p (s - j) := by
              refine Finset.sum_le_sum fun j hj => ?_
              rw [Finset.mem_Icc] at hj
              exact mul_le_mul (hp_lo j hj.1 (by omega))
                (hR3 (s - j) (by omega) (by omega)) (by positivity) (hp_nn j hj.1 (by omega))
        _ ≤ ∑ j ∈ Finset.Icc (N + 1) (2 * N), p j * renewalSeq N p (s - j) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ => ?_
              rw [Finset.mem_Icc] at hj
              exact mul_nonneg (hp_nn j hj.1 hj.2) (hu_nn _)
  -- Range (5): strong induction for all s ≥ 3N + 2
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro hs
    by_cases h4N : s ≤ 4 * N
    · exact le_trans (by gcongr; norm_num) (hR3 s hs h4N)
    · by_cases h5N : s ≤ 5 * N + 1
      · exact hR4 s (by omega) h5N
      · rw [renewalSeq_eq_sum_of_ge N p s (by omega) (by omega)]
        calc
          (1 : ℝ) / (62208 * (N : ℝ))
              = (∑ j ∈ Finset.Icc (N + 1) (2 * N), p j) * ((1 : ℝ) / (62208 * (N : ℝ))) := by
                rw [hp_sum, one_mul]
          _ = ∑ j ∈ Finset.Icc (N + 1) (2 * N), p j * ((1 : ℝ) / (62208 * (N : ℝ))) := by
                rw [Finset.sum_mul]
          _ ≤ ∑ j ∈ Finset.Icc (N + 1) (2 * N), p j * renewalSeq N p (s - j) := by
                refine Finset.sum_le_sum fun j hj => ?_
                rw [Finset.mem_Icc] at hj
                exact mul_le_mul_of_nonneg_left (ih (s - j) (by omega) (by omega))
                  (hp_nn j hj.1 hj.2)

/-! ### Lemma A.2: Elementary Dobrushin renewal contraction -/

/-- Transition kernel `P_t(m, a)` propagating the window `B_t = [t, t + 2N - 1]` to `m ≥ t + 2N`. -/
def dobKernel (N : ℕ) (p : ℕ → ℝ) (t m a : ℕ) : ℝ :=
  ∑ r ∈ Finset.Icc (max (t + 2 * N) (a + N + 1)) (min m (a + 2 * N)),
    renewalSeq N p (m - r) * p (r - a)

private lemma dobKernel_nonneg (N : ℕ) (p : ℕ → ℝ)
    (hp_nn : ∀ j : ℕ, N + 1 ≤ j → j ≤ 2 * N → 0 ≤ p j) (t m a : ℕ) :
    0 ≤ dobKernel N p t m a := by
  unfold dobKernel
  refine Finset.sum_nonneg fun r hr => ?_
  rw [Finset.mem_Icc] at hr
  exact mul_nonneg (renewalSeq_nonneg N p hp_nn _) (hp_nn (r - a) (by omega) (by omega))

/-- Any sequence satisfying the renewal recurrence from `t + 2N` onward is represented by `dobKernel`. -/
private lemma linear_recurrence_eq_dobKernel (N : ℕ) (hN : 1 ≤ N) (p : ℕ → ℝ) (t : ℕ)
    (v : ℕ → ℝ)
    (hv : ∀ m : ℕ, t + 2 * N ≤ m →
      v m = ∑ j ∈ Finset.Icc (N + 1) (2 * N), p j * v (m - j)) :
    ∀ m : ℕ, t + 2 * N ≤ m →
      v m = ∑ a ∈ Finset.Ico t (t + 2 * N), dobKernel N p t m a * v a := by
  let vtilde : ℕ → ℝ := fun m =>
    if m < t + 2 * N then v m
    else ∑ a ∈ Finset.Ico t (t + 2 * N), dobKernel N p t m a * v a
  have hvtilde_rec : ∀ m : ℕ, t + 2 * N ≤ m →
      vtilde m = ∑ j ∈ Finset.Icc (N + 1) (2 * N), p j * vtilde (m - j) := by
    intro m hm
    have hnot : ¬ m < t + 2 * N := not_lt.mpr hm
    simp only [vtilde, hnot, ↓reduceIte]
    -- Expand dobKernel and split r = m from r < m
    have hsplit : ∀ a ∈ Finset.Ico t (t + 2 * N),
        dobKernel N p t m a =
          (if a + N + 1 ≤ m ∧ m ≤ a + 2 * N then p (m - a) else 0) +
          ∑ j ∈ Finset.Icc (N + 1) (2 * N),
            if t + 2 * N ≤ m - j then p j * dobKernel N p t (m - j) a else 0 := by
      intro a ha
      rw [Finset.mem_Ico] at ha
      unfold dobKernel
      -- Separate r = m from r ∈ [max(t+2N, a+N+1), min(m-1, a+2N)]
      have hstep1 :
          ∑ r ∈ Finset.Icc (max (t + 2 * N) (a + N + 1)) (min m (a + 2 * N)),
              renewalSeq N p (m - r) * p (r - a) =
            (if a + N + 1 ≤ m ∧ m ≤ a + 2 * N then p (m - a) else 0) +
            ∑ r ∈ Finset.Icc (max (t + 2 * N) (a + N + 1)) (min (m - 1) (a + 2 * N)),
              renewalSeq N p (m - r) * p (r - a) := by
        by_cases hm_in : a + N + 1 ≤ m ∧ m ≤ a + 2 * N
        · simp only [hm_in]
          have hmem : m ∈ Finset.Icc (max (t + 2 * N) (a + N + 1)) (min m (a + 2 * N)) := by
            rw [Finset.mem_Icc]; omega
          rw [← Finset.add_sum_erase _ _ hmem, Nat.sub_self, renewalSeq_zero, one_mul]
          congr 1
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext r
          simp only [Finset.mem_erase, Finset.mem_Icc]
          omega
        · simp only [hm_in, ↓reduceIte, zero_add]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext r
          simp only [Finset.mem_Icc]
          omega
      rw [hstep1]
      congr 1
      -- For r ≤ m - 1, expand renewalSeq N p (m - r)
      calc
        ∑ r ∈ Finset.Icc (max (t + 2 * N) (a + N + 1)) (min (m - 1) (a + 2 * N)),
            renewalSeq N p (m - r) * p (r - a)
            = ∑ r ∈ Finset.Icc (max (t + 2 * N) (a + N + 1)) (min (m - 1) (a + 2 * N)),
                ∑ j ∈ Finset.Icc (N + 1) (2 * N),
                  if j ≤ m - r then p j * (renewalSeq N p (m - r - j) * p (r - a)) else 0 := by
              refine Finset.sum_congr rfl fun r hr => ?_
              rw [Finset.mem_Icc] at hr
              rw [renewalSeq_eq_sum_ite N p (m - r) (by omega), Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => ?_
              split_ifs <;> ring
        _ = ∑ j ∈ Finset.Icc (N + 1) (2 * N),
              ∑ r ∈ Finset.Icc (max (t + 2 * N) (a + N + 1)) (min (m - 1) (a + 2 * N)),
                if j ≤ m - r then p j * (renewalSeq N p (m - r - j) * p (r - a)) else 0 := by
              rw [Finset.sum_comm]
        _ = ∑ j ∈ Finset.Icc (N + 1) (2 * N),
              if t + 2 * N ≤ m - j then
                p j * ∑ r ∈ Finset.Icc (max (t + 2 * N) (a + N + 1)) (min (m - j) (a + 2 * N)),
                  renewalSeq N p (m - j - r) * p (r - a)
              else 0 := by
              refine Finset.sum_congr rfl fun j hj => ?_
              rw [Finset.mem_Icc] at hj
              split_ifs with hmj
              · rw [Finset.mul_sum, ← Finset.sum_filter]
                refine Finset.sum_congr ?_ fun r hr => ?_
                · ext r
                  simp only [Finset.mem_filter, Finset.mem_Icc]
                  omega
                · rw [Finset.mem_Icc] at hr
                  have hsub : m - r - j = m - j - r := by omega
                  rw [hsub]
              · refine Finset.sum_eq_zero fun r hr => ?_
                rw [Finset.mem_Icc] at hr
                simp only [show ¬ j ≤ m - r by omega, ↓reduceIte]
    -- Now multiply by v a and sum over a ∈ Ico t (t + 2N)
    calc
      ∑ a ∈ Finset.Ico t (t + 2 * N), dobKernel N p t m a * v a
          = ∑ a ∈ Finset.Ico t (t + 2 * N),
              ((if a + N + 1 ≤ m ∧ m ≤ a + 2 * N then p (m - a) * v a else 0) +
               ∑ j ∈ Finset.Icc (N + 1) (2 * N),
                 if t + 2 * N ≤ m - j then p j * (dobKernel N p t (m - j) a * v a) else 0) := by
            refine Finset.sum_congr rfl fun a ha => ?_
            rw [hsplit a ha, add_mul, Finset.sum_mul]
            congr 1
            · split_ifs <;> ring
            · refine Finset.sum_congr rfl fun j _ => ?_
              split_ifs <;> ring
      _ = (∑ a ∈ Finset.Ico t (t + 2 * N),
            if a + N + 1 ≤ m ∧ m ≤ a + 2 * N then p (m - a) * v a else 0) +
          ∑ j ∈ Finset.Icc (N + 1) (2 * N),
            if t + 2 * N ≤ m - j then
              p j * ∑ a ∈ Finset.Ico t (t + 2 * N), dobKernel N p t (m - j) a * v a
            else 0 := by
            rw [Finset.sum_add_distrib, Finset.sum_comm]
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs
            · rw [Finset.mul_sum]
            · simp
      _ = (∑ j ∈ Finset.Icc (N + 1) (2 * N),
            if m - j < t + 2 * N then p j * v (m - j) else 0) +
          ∑ j ∈ Finset.Icc (N + 1) (2 * N),
            if t + 2 * N ≤ m - j then
              p j * ∑ a ∈ Finset.Ico t (t + 2 * N), dobKernel N p t (m - j) a * v a
            else 0 := by
            congr 1
            -- Reindex a ↔ m - j between Ico t (t + 2N) and Icc (N + 1) (2N)
            rw [← Finset.sum_filter, ← Finset.sum_filter]
            refine Finset.sum_bij (fun a _ => m - a) ?_ ?_ ?_ ?_
            · intro a ha
              rw [Finset.mem_filter, Finset.mem_Ico] at ha
              rw [Finset.mem_filter, Finset.mem_Icc]
              omega
            · intro a₁ ha₁ a₂ ha₂ heq
              rw [Finset.mem_filter, Finset.mem_Ico] at ha₁ ha₂
              omega
            · intro j hj
              rw [Finset.mem_filter, Finset.mem_Icc] at hj
              refine ⟨m - j, ?_, by omega⟩
              rw [Finset.mem_filter, Finset.mem_Ico]
              omega
            · intro a ha
              rw [Finset.mem_filter, Finset.mem_Ico] at ha
              have hma : m - (m - a) = a := by omega
              rw [hma]
      _ = ∑ j ∈ Finset.Icc (N + 1) (2 * N),
            p j * (if m - j < t + 2 * N then v (m - j)
              else ∑ a ∈ Finset.Ico t (t + 2 * N), dobKernel N p t (m - j) a * v a) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hlt : m - j < t + 2 * N
            · have hnot' : ¬ t + 2 * N ≤ m - j := by omega
              simp [hlt, hnot']
            · have hge' : t + 2 * N ≤ m - j := by omega
              simp [hlt, hge']
  -- Now prove v m = vtilde m for all m by strong induction
  have hveq : ∀ m : ℕ, v m = vtilde m := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases hlt : m < t + 2 * N
      · simp [vtilde, hlt]
      · have hge : t + 2 * N ≤ m := by omega
        rw [hv m hge, hvtilde_rec m hge]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_Icc] at hj
        rw [ih (m - j) (by omega)]
  intro m hm
  have h1 := hveq m
  simp only [vtilde, not_lt.mpr hm, ↓reduceIte] at h1
  exact h1

private lemma dobKernel_sum_eq_one (N : ℕ) (hN : 1 ≤ N) (p : ℕ → ℝ)
    (hp_sum : ∑ j ∈ Finset.Icc (N + 1) (2 * N), p j = 1) (t m : ℕ) (hm : t + 2 * N ≤ m) :
    ∑ a ∈ Finset.Ico t (t + 2 * N), dobKernel N p t m a = 1 := by
  have h := linear_recurrence_eq_dobKernel N hN p t (fun _ => (1 : ℝ))
    (fun k _ => by simp [hp_sum]) m hm
  simpa using h.symm

private lemma renewalSeq_eq_dobKernel (N : ℕ) (hN : 1 ≤ N) (p : ℕ → ℝ) (t m : ℕ)
    (hm : t + 2 * N ≤ m) :
    renewalSeq N p m =
      ∑ a ∈ Finset.Ico t (t + 2 * N), dobKernel N p t m a * renewalSeq N p a :=
  linear_recurrence_eq_dobKernel N hN p t (renewalSeq N p)
    (fun k hk => renewalSeq_eq_sum_of_ge N p k hN (by omega)) m hm

/-- Conserved renewal quantity `W_m = ∑_{a=0}^{2N-1} (∑_{j=max(N+1, a+1)}^{2N} p_j) u_{m-a}`. -/
private def conservedW (N : ℕ) (p : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ a ∈ Finset.range (2 * N),
    (∑ j ∈ Finset.Icc (max (N + 1) (a + 1)) (2 * N), p j) *
      (if a ≤ m then renewalSeq N p (m - a) else 0)

private lemma conservedW_zero (N : ℕ) (hN : 1 ≤ N) (p : ℕ → ℝ)
    (hp_sum : ∑ j ∈ Finset.Icc (N + 1) (2 * N), p j = 1) :
    conservedW N p 0 = 1 := by
  unfold conservedW
  rw [Finset.sum_eq_single 0]
  · simp [hp_sum, renewalSeq_zero]
  · intro a _ ha
    simp only [show ¬ a ≤ 0 by omega, ↓reduceIte, mul_zero]
  · intro hnot
    exact (hnot (Finset.mem_range.mpr (by omega))).elim

private lemma conservedW_succ (N : ℕ) (hN : 1 ≤ N) (p : ℕ → ℝ) (m : ℕ)
    (hp_sum : ∑ j ∈ Finset.Icc (N + 1) (2 * N), p j = 1) :
    conservedW N p (m + 1) = conservedW N p m := by
  -- Express W(m+1) by splitting a = 0 and a = b + 1 (b ∈ range (2N - 1))
  unfold conservedW
  have h2N : 2 * N = (2 * N - 1) + 1 := by omega
  have hLHS :
      ∑ a ∈ Finset.range (2 * N),
          (∑ j ∈ Finset.Icc (max (N + 1) (a + 1)) (2 * N), p j) *
            (if a ≤ m + 1 then renewalSeq N p (m + 1 - a) else 0) =
        renewalSeq N p (m + 1) +
        ∑ b ∈ Finset.range (2 * N - 1),
          (∑ j ∈ Finset.Icc (max (N + 1) (b + 2)) (2 * N), p j) *
            (if b ≤ m then renewalSeq N p (m - b) else 0) := by
    rw [show Finset.range (2 * N) = Finset.range ((2 * N - 1) + 1) by rw [← h2N]]
    rw [Finset.sum_range_succ' (f := fun a =>
      (∑ j ∈ Finset.Icc (max (N + 1) (a + 1)) (2 * N), p j) *
        (if a ≤ m + 1 then renewalSeq N p (m + 1 - a) else 0))]
    have h0 : max (N + 1) (0 + 1) = N + 1 := by omega
    rw [h0, hp_sum]
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, one_mul, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    have hiff : b + 1 ≤ m + 1 ↔ b ≤ m := by omega
    have hadd : 1 + (b + 1) = b + 2 := by omega
    simp only [hiff, Nat.succ_sub_succ_eq_sub, hadd]
  have hRHS :
      ∑ a ∈ Finset.range (2 * N),
          (∑ j ∈ Finset.Icc (max (N + 1) (a + 1)) (2 * N), p j) *
            (if a ≤ m then renewalSeq N p (m - a) else 0) =
        (∑ b ∈ Finset.range (2 * N - 1),
          (∑ j ∈ Finset.Icc (max (N + 1) (b + 1)) (2 * N), p j) *
            (if b ≤ m then renewalSeq N p (m - b) else 0)) +
        p (2 * N) * (if 2 * N - 1 ≤ m then renewalSeq N p (m - (2 * N - 1)) else 0) := by
    rw [show Finset.range (2 * N) = Finset.range ((2 * N - 1) + 1) by rw [← h2N]]
    rw [Finset.sum_range_succ]
    congr 1
    have hmax : max (N + 1) (2 * N - 1 + 1) = 2 * N := by omega
    rw [hmax, Finset.Icc_self, Finset.sum_singleton]
  -- Difference of tail sums for b ∈ range (2N - 1):
  -- ∑_{j=max(N+1,b+1)}^{2N} p j - ∑_{j=max(N+1,b+2)}^{2N} p j = if N ≤ b then p (b + 1) else 0
  have hdiff : ∀ b ∈ Finset.range (2 * N - 1),
      (∑ j ∈ Finset.Icc (max (N + 1) (b + 1)) (2 * N), p j) =
        (∑ j ∈ Finset.Icc (max (N + 1) (b + 2)) (2 * N), p j) +
        (if N ≤ b then p (b + 1) else 0) := by
    intro b hb
    rw [Finset.mem_range] at hb
    by_cases hNb : N ≤ b
    · simp only [hNb, ↓reduceIte]
      have h1 : max (N + 1) (b + 1) = b + 1 := by omega
      have h2 : max (N + 1) (b + 2) = b + 2 := by omega
      rw [h1, h2]
      have hmem : b + 1 ∈ Finset.Icc (b + 1) (2 * N) := by rw [Finset.mem_Icc]; omega
      rw [← Finset.add_sum_erase _ _ hmem, add_comm]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext j; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
    · simp only [hNb, ↓reduceIte, add_zero]
      have h1 : max (N + 1) (b + 1) = N + 1 := by omega
      have h2 : max (N + 1) (b + 2) = N + 1 := by omega
      rw [h1, h2]
  rw [hLHS, hRHS]
  have hcomb :
      ∑ b ∈ Finset.range (2 * N - 1),
          (∑ j ∈ Finset.Icc (max (N + 1) (b + 1)) (2 * N), p j) *
            (if b ≤ m then renewalSeq N p (m - b) else 0) =
        (∑ b ∈ Finset.range (2 * N - 1),
          (∑ j ∈ Finset.Icc (max (N + 1) (b + 2)) (2 * N), p j) *
            (if b ≤ m then renewalSeq N p (m - b) else 0)) +
        ∑ b ∈ Finset.range (2 * N - 1),
          (if N ≤ b then p (b + 1) else 0) *
            (if b ≤ m then renewalSeq N p (m - b) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [hdiff b hb, add_mul]
  rw [hcomb]
  -- Now show renewalSeq N p (m + 1) equals the two remaining terms
  have hrec :
      renewalSeq N p (m + 1) =
        (∑ b ∈ Finset.range (2 * N - 1),
          (if N ≤ b then p (b + 1) else 0) *
            (if b ≤ m then renewalSeq N p (m - b) else 0)) +
        p (2 * N) * (if 2 * N - 1 ≤ m then renewalSeq N p (m - (2 * N - 1)) else 0) := by
    rw [renewalSeq_eq_sum_ite N p (m + 1) (by omega)]
    have hsplit_top :
        ∑ j ∈ Finset.Icc (N + 1) (2 * N),
            (if j ≤ m + 1 then p j * renewalSeq N p (m + 1 - j) else 0) =
          (∑ j ∈ Finset.Icc (N + 1) (2 * N - 1),
            if j ≤ m + 1 then p j * renewalSeq N p (m + 1 - j) else 0) +
          (if 2 * N ≤ m + 1 then p (2 * N) * renewalSeq N p (m + 1 - 2 * N) else 0) := by
      have hmem : 2 * N ∈ Finset.Icc (N + 1) (2 * N) := by rw [Finset.mem_Icc]; omega
      rw [← Finset.add_sum_erase _ _ hmem, add_comm]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext j; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
    rw [hsplit_top]
    congr 1
    · -- Reindex j = b + 1
      simp only [ite_mul, zero_mul]
      rw [← Finset.sum_filter (p := fun b => N ≤ b)]
      refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_Icc] at hj
        rw [Finset.mem_filter, Finset.mem_range]; omega
      · intro j₁ hj₁ j₂ hj₂ heq
        rw [Finset.mem_Icc] at hj₁ hj₂; omega
      · intro b hb
        rw [Finset.mem_filter, Finset.mem_range] at hb
        exact ⟨b + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro j hj
        rw [Finset.mem_Icc] at hj
        have h2 : j - 1 + 1 = j := by omega
        have h3 : j ≤ m + 1 ↔ j - 1 ≤ m := by omega
        have h4 : m + 1 - j = m - (j - 1) := by omega
        simp only [h2, h3, h4]
        split_ifs <;> ring
    · have h1 : 2 * N ≤ m + 1 ↔ 2 * N - 1 ≤ m := by omega
      have h2 : m + 1 - 2 * N = m - (2 * N - 1) := by omega
      simp only [h1, h2]
      split_ifs <;> ring
  linarith

private lemma conservedW_eq_one (N : ℕ) (hN : 1 ≤ N) (p : ℕ → ℝ)
    (hp_sum : ∑ j ∈ Finset.Icc (N + 1) (2 * N), p j = 1) :
    ∀ m : ℕ, conservedW N p m = 1 := by
  intro m
  induction m with
  | zero => exact conservedW_zero N hN p hp_sum
  | succ m ih => rw [conservedW_succ N hN p m hp_sum, ih]

private lemma sum_tail_p_eq_EX (N : ℕ) (_hN : 1 ≤ N) (p : ℕ → ℝ) :
    ∑ a ∈ Finset.range (2 * N),
        (∑ j ∈ Finset.Icc (max (N + 1) (a + 1)) (2 * N), p j) =
      ∑ j ∈ Finset.Icc (N + 1) (2 * N), (j : ℝ) * p j := by
  have h1 :
      ∑ a ∈ Finset.range (2 * N),
          ∑ j ∈ Finset.Icc (max (N + 1) (a + 1)) (2 * N), p j =
        ∑ a ∈ Finset.range (2 * N),
          ∑ j ∈ Finset.Icc (N + 1) (2 * N), if a < j then p j else 0 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_Icc] at hj
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hflt : (Finset.range (2 * N)).filter (fun a => a < j) = Finset.range j := by
    ext a; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hflt, Finset.card_range]

theorem lemma_A_2_dobrushin_contraction_proved (N : ℕ) (hN : 14 ≤ N) (p : ℕ → ℝ)
    (hp_lo : ∀ j : ℕ, N + 1 ≤ j → j ≤ 2 * N → (1 : ℝ) / (6 * (N : ℝ)) ≤ p j)
    (hp_hi : ∀ j : ℕ, N + 1 ≤ j → j ≤ 2 * N → p j ≤ 4 / (N : ℝ))
    (hp_sum : ∑ j ∈ Finset.Icc (N + 1) (2 * N), p j = 1) :
    let EX : ℝ := ∑ j ∈ Finset.Icc (N + 1) (2 * N), (j : ℝ) * p j
    let η0 : ℝ := 1 / 373248
    ∀ s : ℕ, 1 ≤ s →
      |renewalSeq N p s - EX⁻¹| ≤ (4 / (N : ℝ)) * (1 - η0) ^ ((s - 1) / (7 * N + 1)) := by
  dsimp only
  set u := renewalSeq N p
  set EX : ℝ := ∑ j ∈ Finset.Icc (N + 1) (2 * N), (j : ℝ) * p j
  set η0 : ℝ := 1 / 373248
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hp_nn : ∀ j : ℕ, N + 1 ≤ j → j ≤ 2 * N → 0 ≤ p j := fun j h1 h2 =>
    le_trans (by positivity) (hp_lo j h1 h2)
  have hu_nn : ∀ s : ℕ, 0 ≤ u s := renewalSeq_nonneg N p hp_nn
  have hu_le : ∀ s : ℕ, 1 ≤ s → u s ≤ 4 / (N : ℝ) :=
    renewalSeq_le_four_div N (by omega) p hp_nn hp_hi hp_sum
  have hu_lower := lemma_A_1_renewal_lower_proved N hN p hp_lo hp_hi hp_sum
  -- Window max and min on B_t = Finset.Ico t (t + 2N)
  have hB_ne : ∀ t : ℕ, (Finset.Ico t (t + 2 * N)).Nonempty := fun t =>
    Finset.nonempty_Ico.mpr (by omega)
  let maxB : ℕ → ℝ := fun t => (Finset.Ico t (t + 2 * N)).sup' (hB_ne t) u
  let minB : ℕ → ℝ := fun t => (Finset.Ico t (t + 2 * N)).inf' (hB_ne t) u
  have hmin_le : ∀ t a, a ∈ Finset.Ico t (t + 2 * N) → minB t ≤ u a := fun t a ha =>
    Finset.inf'_le u ha
  have hle_max : ∀ t a, a ∈ Finset.Ico t (t + 2 * N) → u a ≤ maxB t := fun t a ha =>
    Finset.le_sup' u ha
  -- Convex combination bounds: for all s ≥ t, minB t ≤ u s ≤ maxB t
  have hconv : ∀ t s : ℕ, t ≤ s → minB t ≤ u s ∧ u s ≤ maxB t := by
    intro t s hts
    by_cases hlt : s < t + 2 * N
    · have hmem : s ∈ Finset.Ico t (t + 2 * N) := Finset.mem_Ico.mpr ⟨hts, hlt⟩
      exact ⟨hmin_le t s hmem, hle_max t s hmem⟩
    · have hge : t + 2 * N ≤ s := by omega
      have hrep := renewalSeq_eq_dobKernel N (by omega) p t s hge
      have hsum1 := dobKernel_sum_eq_one N (by omega) p hp_sum t s hge
      constructor
      · calc
          minB t = (∑ a ∈ Finset.Ico t (t + 2 * N), dobKernel N p t s a) * minB t := by
            rw [hsum1, one_mul]
          _ = ∑ a ∈ Finset.Ico t (t + 2 * N), dobKernel N p t s a * minB t := by
            rw [Finset.sum_mul]
          _ ≤ ∑ a ∈ Finset.Ico t (t + 2 * N), dobKernel N p t s a * u a := by
            refine Finset.sum_le_sum fun a ha =>
              mul_le_mul_of_nonneg_left (hmin_le t a ha) (dobKernel_nonneg N p hp_nn t s a)
          _ = u s := hrep.symm
      · calc
          u s = ∑ a ∈ Finset.Ico t (t + 2 * N), dobKernel N p t s a * u a := hrep
          _ ≤ ∑ a ∈ Finset.Ico t (t + 2 * N), dobKernel N p t s a * maxB t := by
            refine Finset.sum_le_sum fun a ha =>
              mul_le_mul_of_nonneg_left (hle_max t a ha) (dobKernel_nonneg N p hp_nn t s a)
          _ = (∑ a ∈ Finset.Ico t (t + 2 * N), dobKernel N p t s a) * maxB t := by
            rw [← Finset.sum_mul]
          _ = maxB t := by rw [hsum1, one_mul]
  -- Dobrushin kernel lower bound: for a ∈ [t+N, t+2N-1] and m ∈ B_{t+7N+1}, dobKernel ≥ η0 / N
  have hker_lb : ∀ t m a : ℕ,
      t + 7 * N + 1 ≤ m → m < t + 7 * N + 1 + 2 * N →
      t + N ≤ a → a < t + 2 * N →
      η0 / (N : ℝ) ≤ dobKernel N p t m a := by
    intro t m a hm1 hm2 ha1 ha2
    unfold dobKernel
    have hmax : max (t + 2 * N) (a + N + 1) = a + N + 1 := by omega
    have hmin : min m (a + 2 * N) = a + 2 * N := by omega
    rw [hmax, hmin]
    have hcard : (Finset.Icc (a + N + 1) (a + 2 * N)).card = N := by
      rw [Nat.card_Icc]; omega
    calc
      η0 / (N : ℝ)
          = (N : ℝ) * (((1 : ℝ) / (62208 * (N : ℝ))) * ((1 : ℝ) / (6 * (N : ℝ)))) := by
            simp only [η0]; field_simp; ring
      _ = ∑ _r ∈ Finset.Icc (a + N + 1) (a + 2 * N),
            ((1 : ℝ) / (62208 * (N : ℝ))) * ((1 : ℝ) / (6 * (N : ℝ))) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]
      _ ≤ ∑ r ∈ Finset.Icc (a + N + 1) (a + 2 * N), u (m - r) * p (r - a) := by
            refine Finset.sum_le_sum fun r hr => ?_
            rw [Finset.mem_Icc] at hr
            exact mul_le_mul (hu_lower (m - r) (by omega))
              (hp_lo (r - a) (by omega) (by omega)) (by positivity) (hu_nn _)
  -- Dobrushin contraction: maxB (t + 7N + 1) - minB (t + 7N + 1) ≤ (1 - η0) * (maxB t - minB t)
  have hdob : ∀ t : ℕ,
      maxB (t + 7 * N + 1) - minB (t + 7 * N + 1) ≤ (1 - η0) * (maxB t - minB t) := by
    intro t
    have hpair : ∀ m₁ ∈ Finset.Ico (t + 7 * N + 1) (t + 7 * N + 1 + 2 * N),
        ∀ m₂ ∈ Finset.Ico (t + 7 * N + 1) (t + 7 * N + 1 + 2 * N),
        u m₁ - u m₂ ≤ (1 - η0) * (maxB t - minB t) := by
      intro m₁ hm₁ m₂ hm₂
      rw [Finset.mem_Ico] at hm₁ hm₂
      let q : ℕ → ℝ := fun a => min (dobKernel N p t m₁ a) (dobKernel N p t m₂ a)
      have hq_le1 : ∀ a, q a ≤ dobKernel N p t m₁ a := fun a => min_le_left _ _
      have hq_le2 : ∀ a, q a ≤ dobKernel N p t m₂ a := fun a => min_le_right _ _
      have hq_nn : ∀ a, 0 ≤ q a := fun a =>
        le_min (dobKernel_nonneg N p hp_nn t m₁ a) (dobKernel_nonneg N p hp_nn t m₂ a)
      have hsum_q : η0 ≤ ∑ a ∈ Finset.Ico t (t + 2 * N), q a := by
        have hsub : Finset.Ico (t + N) (t + 2 * N) ⊆ Finset.Ico t (t + 2 * N) := by
          intro a ha; rw [Finset.mem_Ico] at ha ⊢; omega
        have hcard : (Finset.Ico (t + N) (t + 2 * N)).card = N := by
          rw [Nat.card_Ico]; omega
        calc
          η0 = (N : ℝ) * (η0 / (N : ℝ)) := by field_simp
          _ = ∑ _a ∈ Finset.Ico (t + N) (t + 2 * N), η0 / (N : ℝ) := by
                rw [Finset.sum_const, hcard, nsmul_eq_mul]
          _ ≤ ∑ a ∈ Finset.Ico (t + N) (t + 2 * N), q a := by
                refine Finset.sum_le_sum fun a ha => ?_
                rw [Finset.mem_Ico] at ha
                exact le_min (hker_lb t m₁ a hm₁.1 hm₁.2 ha.1 ha.2)
                  (hker_lb t m₂ a hm₂.1 hm₂.2 ha.1 ha.2)
          _ ≤ ∑ a ∈ Finset.Ico t (t + 2 * N), q a :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ => hq_nn a
      have hsum1 := dobKernel_sum_eq_one N (by omega) p hp_sum t m₁ (by omega)
      have hsum2 := dobKernel_sum_eq_one N (by omega) p hp_sum t m₂ (by omega)
      have hrep1 := renewalSeq_eq_dobKernel N (by omega) p t m₁ (by omega)
      have hrep2 := renewalSeq_eq_dobKernel N (by omega) p t m₂ (by omega)
      have hdiff_eq :
          u m₁ - u m₂ =
            (∑ a ∈ Finset.Ico t (t + 2 * N), (dobKernel N p t m₁ a - q a) * u a) -
            (∑ a ∈ Finset.Ico t (t + 2 * N), (dobKernel N p t m₂ a - q a) * u a) := by
        dsimp only [u]
        rw [hrep1, hrep2]
        simp only [sub_mul, Finset.sum_sub_distrib]
        ring
      have hub1 :
          ∑ a ∈ Finset.Ico t (t + 2 * N), (dobKernel N p t m₁ a - q a) * u a ≤
            (1 - ∑ a ∈ Finset.Ico t (t + 2 * N), q a) * maxB t := by
        calc
          ∑ a ∈ Finset.Ico t (t + 2 * N), (dobKernel N p t m₁ a - q a) * u a
              ≤ ∑ a ∈ Finset.Ico t (t + 2 * N), (dobKernel N p t m₁ a - q a) * maxB t := by
                refine Finset.sum_le_sum fun a ha =>
                  mul_le_mul_of_nonneg_left (hle_max t a ha) (sub_nonneg.mpr (hq_le1 a))
          _ = (∑ a ∈ Finset.Ico t (t + 2 * N), (dobKernel N p t m₁ a - q a)) * maxB t := by
                rw [← Finset.sum_mul]
          _ = (1 - ∑ a ∈ Finset.Ico t (t + 2 * N), q a) * maxB t := by
                rw [Finset.sum_sub_distrib, hsum1]
      have hlb2 :
          (1 - ∑ a ∈ Finset.Ico t (t + 2 * N), q a) * minB t ≤
            ∑ a ∈ Finset.Ico t (t + 2 * N), (dobKernel N p t m₂ a - q a) * u a := by
        calc
          (1 - ∑ a ∈ Finset.Ico t (t + 2 * N), q a) * minB t
              = (∑ a ∈ Finset.Ico t (t + 2 * N), (dobKernel N p t m₂ a - q a)) * minB t := by
                rw [Finset.sum_sub_distrib, hsum2]
          _ = ∑ a ∈ Finset.Ico t (t + 2 * N), (dobKernel N p t m₂ a - q a) * minB t := by
                rw [Finset.sum_mul]
          _ ≤ ∑ a ∈ Finset.Ico t (t + 2 * N), (dobKernel N p t m₂ a - q a) * u a := by
                refine Finset.sum_le_sum fun a ha =>
                  mul_le_mul_of_nonneg_left (hmin_le t a ha) (sub_nonneg.mpr (hq_le2 a))
      have hosc_nn : 0 ≤ maxB t - minB t := by
        obtain ⟨a, ha⟩ := hB_ne t
        linarith [hmin_le t a ha, hle_max t a ha]
      have hmul_le :
          (1 - ∑ a ∈ Finset.Ico t (t + 2 * N), q a) * (maxB t - minB t) ≤
            (1 - η0) * (maxB t - minB t) :=
        mul_le_mul_of_nonneg_right (by linarith) hosc_nn
      linarith
    -- Extract witnesses for sup' and inf'
    obtain ⟨m₁, hm₁, hm₁_eq⟩ := Finset.exists_mem_eq_sup' (hB_ne (t + 7 * N + 1)) u
    obtain ⟨m₂, hm₂, hm₂_eq⟩ := Finset.exists_mem_eq_inf' (hB_ne (t + 7 * N + 1)) u
    have h1 : maxB (t + 7 * N + 1) = u m₁ := hm₁_eq
    have h2 : minB (t + 7 * N + 1) = u m₂ := hm₂_eq
    rw [h1, h2]
    exact hpair m₁ hm₁ m₂ hm₂
  -- Base oscillation at t = 1: maxB 1 - minB 1 ≤ 4 / N
  have hosc_base : maxB 1 - minB 1 ≤ 4 / (N : ℝ) := by
    have hmax1 : maxB 1 ≤ 4 / (N : ℝ) := by
      refine Finset.sup'_le _ _ fun a ha => ?_
      rw [Finset.mem_Ico] at ha
      exact hu_le a (by omega)
    have hmin1 : 0 ≤ minB 1 := by
      refine Finset.le_inf' _ _ fun a _ => hu_nn a
    linarith
  -- Induction on r for t_r = 1 + r * (7N + 1)
  have hosc_r : ∀ r : ℕ,
      maxB (1 + r * (7 * N + 1)) - minB (1 + r * (7 * N + 1)) ≤
        (4 / (N : ℝ)) * (1 - η0) ^ r := by
    intro r
    induction r with
    | zero => simpa using hosc_base
    | succ r ih =>
      have htr : 1 + (r + 1) * (7 * N + 1) = (1 + r * (7 * N + 1)) + 7 * N + 1 := by ring
      rw [htr, pow_succ]
      have h1m : 0 ≤ 1 - η0 := by simp only [η0]; norm_num
      calc
        maxB ((1 + r * (7 * N + 1)) + 7 * N + 1) - minB ((1 + r * (7 * N + 1)) + 7 * N + 1)
            ≤ (1 - η0) * (maxB (1 + r * (7 * N + 1)) - minB (1 + r * (7 * N + 1))) :=
              hdob (1 + r * (7 * N + 1))
        _ ≤ (1 - η0) * ((4 / (N : ℝ)) * (1 - η0) ^ r) :=
              mul_le_mul_of_nonneg_left ih h1m
        _ = (4 / (N : ℝ)) * ((1 - η0) ^ r * (1 - η0)) := by ring
  -- Conserved quantity traps EX⁻¹ inside [minB t, maxB t] for every t ≥ 1
  have hEX_pos : 0 < EX := by
    have hle : ((N + 1 : ℕ) : ℝ) ≤ EX := by
      calc
        ((N + 1 : ℕ) : ℝ) = ((N + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.Icc (N + 1) (2 * N), p j := by
          rw [hp_sum, mul_one]
        _ = ∑ j ∈ Finset.Icc (N + 1) (2 * N), ((N + 1 : ℕ) : ℝ) * p j := by
          rw [Finset.mul_sum]
        _ ≤ ∑ j ∈ Finset.Icc (N + 1) (2 * N), (j : ℝ) * p j := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [Finset.mem_Icc] at hj
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj.1) (hp_nn j hj.1 hj.2)
    linarith [show (0 : ℝ) < ((N + 1 : ℕ) : ℝ) by positivity]
  have hEX_in : ∀ t : ℕ, minB t ≤ EX⁻¹ ∧ EX⁻¹ ≤ maxB t := by
    intro t
    let m := t + 2 * N
    have hW := conservedW_eq_one N (by omega) p hp_sum m
    have hsum_coeff := sum_tail_p_eq_EX N (by omega) p
    have hcoeff_nn : ∀ a : ℕ, 0 ≤ ∑ j ∈ Finset.Icc (max (N + 1) (a + 1)) (2 * N), p j := by
      intro a
      refine Finset.sum_nonneg fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      exact hp_nn j (le_trans (le_max_left _ _) hj.1) hj.2
    have hlo : minB t * EX ≤ 1 := by
      rw [← hW]
      unfold conservedW
      calc
        minB t * EX
            = (∑ a ∈ Finset.range (2 * N),
                ∑ j ∈ Finset.Icc (max (N + 1) (a + 1)) (2 * N), p j) * minB t := by
              rw [hsum_coeff]; ring
        _ = ∑ a ∈ Finset.range (2 * N),
              (∑ j ∈ Finset.Icc (max (N + 1) (a + 1)) (2 * N), p j) * minB t := by
              rw [Finset.sum_mul]
        _ ≤ ∑ a ∈ Finset.range (2 * N),
              (∑ j ∈ Finset.Icc (max (N + 1) (a + 1)) (2 * N), p j) *
                (if a ≤ m then u (m - a) else 0) := by
              refine Finset.sum_le_sum fun a ha => ?_
              rw [Finset.mem_range] at ha
              simp only [show a ≤ m by omega, ↓reduceIte]
              exact mul_le_mul_of_nonneg_left (hconv t (m - a) (by omega)).1 (hcoeff_nn a)
    have hhi : 1 ≤ maxB t * EX := by
      rw [← hW]
      unfold conservedW
      calc
        ∑ a ∈ Finset.range (2 * N),
              (∑ j ∈ Finset.Icc (max (N + 1) (a + 1)) (2 * N), p j) *
                (if a ≤ m then u (m - a) else 0)
            ≤ ∑ a ∈ Finset.range (2 * N),
                (∑ j ∈ Finset.Icc (max (N + 1) (a + 1)) (2 * N), p j) * maxB t := by
              refine Finset.sum_le_sum fun a ha => ?_
              rw [Finset.mem_range] at ha
              simp only [show a ≤ m by omega, ↓reduceIte]
              exact mul_le_mul_of_nonneg_left (hconv t (m - a) (by omega)).2 (hcoeff_nn a)
        _ = (∑ a ∈ Finset.range (2 * N),
              ∑ j ∈ Finset.Icc (max (N + 1) (a + 1)) (2 * N), p j) * maxB t := by
              rw [← Finset.sum_mul]
        _ = maxB t * EX := by rw [hsum_coeff]; ring
    constructor
    · have h1 : minB t ≤ 1 / EX := (le_div_iff₀ hEX_pos).mpr hlo
      simpa [one_div] using h1
    · have h2 : 1 / EX ≤ maxB t := (div_le_iff₀ hEX_pos).mpr hhi
      simpa [one_div] using h2
  -- Final assembly for any s ≥ 1
  intro s hs
  set r : ℕ := (s - 1) / (7 * N + 1)
  set tr : ℕ := 1 + r * (7 * N + 1)
  have htr_le : tr ≤ s := by
    have hdiv : r * (7 * N + 1) ≤ s - 1 := Nat.div_mul_le_self (s - 1) (7 * N + 1)
    omega
  have hu_in := hconv tr s htr_le
  have hex_in := hEX_in tr
  have habs : |u s - EX⁻¹| ≤ maxB tr - minB tr := by
    rw [abs_le]
    constructor <;> linarith
  exact le_trans habs (hosc_r r)

end BoyleHandelman.Proofs
