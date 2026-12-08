/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import BoyleHandelman.Defs.Basic
public import BoyleHandelman.Defs.Construction
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace BoyleHandelman.Proofs

open BoyleHandelman

/-- Every element of `(⊥ : Subring ℝ)` is an integer cast. -/
lemma mem_bot_iff_exists_int (x : ℝ) : x ∈ (⊥ : Subring ℝ) ↔ ∃ n : ℤ, (n : ℝ) = x := by
  constructor
  · intro hx
    rw [Subring.mem_bot] at hx
    rcases hx with ⟨n, rfl⟩
    exact ⟨n, rfl⟩
  · rintro ⟨n, rfl⟩
    exact intCast_mem (⊥ : Subring ℝ) n

/-- Lemma 2.1 (Density of `R_+`): for every unital subring `R \subset \mathbb{R}` with
`R \ne \mathbb{Z}`, `R_+ = R \cap (0, \infty)` is dense in `(0, \infty)`. -/
theorem lemma_2_1_dense_proved (R : Subring ℝ) (hR : R ≠ ⊥) :
    ∀ a b : ℝ, 0 < a → a < b → ∃ x : ℝ, RPos R x ∧ a < x ∧ x < b := by
  intro a b ha hab
  have hex : ∃ z : ℝ, z ∈ R ∧ ∀ n : ℤ, (n : ℝ) ≠ z := by
    by_contra h
    push Not at h
    apply hR
    apply le_antisymm _ bot_le
    intro z hz
    rw [mem_bot_iff_exists_int]
    exact h z hz
  rcases hex with ⟨z, hzR, hz_not_int⟩
  set y : ℝ := z - (Int.floor z : ℝ)
  have hyR : y ∈ R := R.sub_mem hzR (intCast_mem R (Int.floor z))
  have hy_nonneg : 0 ≤ y := sub_nonneg.mpr (Int.floor_le z)
  have hy_ne : y ≠ 0 := by
    intro h0
    apply hz_not_int (Int.floor z)
    linarith
  have hy_pos : 0 < y := lt_of_le_of_ne hy_nonneg (Ne.symm hy_ne)
  have hy_lt_one : y < 1 := by
    have hlt : z < (Int.floor z : ℝ) + 1 := Int.lt_floor_add_one z
    linarith
  have h_tend : Filter.Tendsto (fun n : ℕ => y ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hy_pos.le hy_lt_one
  have h_ev := (Metric.tendsto_atTop.mp h_tend) (b - a) (sub_pos.mpr hab)
  rcases h_ev with ⟨N, hN⟩
  set δ : ℝ := y ^ N
  have hδR : δ ∈ R := R.pow_mem hyR N
  have hδ_pos : 0 < δ := pow_pos hy_pos N
  have hδ_lt : δ < b - a := by
    have hdist := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos] at hdist
    exact hdist
  set m : ℤ := Int.floor (a / δ) + 1
  have hm_cast : (m : ℝ) = (Int.floor (a / δ) : ℝ) + 1 := by push_cast [m]; ring
  have ha_lt : a < (m : ℝ) * δ := by
    have h1 : a / δ < (Int.floor (a / δ) : ℝ) + 1 := Int.lt_floor_add_one (a / δ)
    rw [hm_cast]
    exact (div_lt_iff₀ hδ_pos).mp h1
  refine ⟨(m : ℝ) * δ, ⟨R.mul_mem (intCast_mem R m) hδR, by linarith⟩, ha_lt, ?_⟩
  have h1 : (Int.floor (a / δ) : ℝ) ≤ a / δ := Int.floor_le (a / δ)
  have h3 : (Int.floor (a / δ) : ℝ) * δ ≤ a := (le_div_iff₀ hδ_pos).mp h1
  rw [hm_cast]
  nlinarith

/-- Shared `R_+`-splitting lemma used by both Lemma 2.2 (`CyclePeeling.lean`) and Section 4
(`SizeBound.lean`): any `a \in R_+` splits as a sum of `M \ge 2` elements of `R_+ \cap (0, \varepsilon)`
whenever `2 a / M < \varepsilon`. -/
theorem split_in_RPos (R : Subring ℝ) (hR : R ≠ ⊥)
    (a : ℝ) (ha : RPos R a) (M : ℕ) (hM : 2 ≤ M)
    (ε : ℝ) (hε : 2 * a / (M : ℝ) < ε) :
    ∃ w : Fin M → ℝ, (∀ i : Fin M, RPos R (w i) ∧ w i < ε) ∧ ∑ i : Fin M, w i = a := by
  have ha_pos : 0 < a := ha.2
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hM_ge2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  set δ : ℝ := a / (2 * (M : ℝ) ^ 2)
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt_half : (M : ℝ) * δ = a / (2 * (M : ℝ)) := by
    dsimp [δ]; field_simp
  have hlo_pos : 0 < a / (M : ℝ) - δ := by
    have h1 : δ < a / (M : ℝ) := by
      dsimp [δ]
      rw [div_lt_div_iff₀ (by positivity) hM_pos]
      have hMlt : (M : ℝ) < 2 * (M : ℝ) ^ 2 := by nlinarith
      nlinarith
    linarith
  have hlo_lt_hi : a / (M : ℝ) - δ < a / (M : ℝ) + δ := by linarith
  have hchoice : ∀ i : Fin (M - 1), ∃ x : ℝ,
      RPos R x ∧ a / (M : ℝ) - δ < x ∧ x < a / (M : ℝ) + δ :=
    fun _ => lemma_2_1_dense_proved R hR (a / (M : ℝ) - δ) (a / (M : ℝ) + δ) hlo_pos hlo_lt_hi
  choose u hu_pos hu_lo hu_hi using hchoice
  let last : ℝ := a - ∑ i : Fin (M - 1), u i
  let w : Fin M → ℝ := fun i =>
    if h : i.val < M - 1 then u ⟨i.val, h⟩ else last
  have hM_eq : (M - 1) + 1 = M := Nat.sub_add_cancel (by omega)
  have hsum_eq : ∑ i : Fin M, w i = a := by
    have h1 : ∑ i : Fin M, w i = ∑ k : Fin ((M - 1) + 1), w (finCongr hM_eq k) :=
      (Equiv.sum_comp (finCongr hM_eq) w).symm
    rw [h1, Fin.sum_univ_castSucc]
    have hcast : ∑ k : Fin (M - 1), w (finCongr hM_eq k.castSucc) = ∑ k : Fin (M - 1), u k := by
      refine Finset.sum_congr rfl ?_
      intro k _
      simp [w, finCongr]
    have hlast : w (finCongr hM_eq (Fin.last (M - 1))) = last := by
      simp [w, finCongr]
    rw [hcast, hlast]
    dsimp [last]
    ring
  have hsum_lo : ((M - 1 : ℕ) : ℝ) * (a / (M : ℝ) - δ) < ∑ i : Fin (M - 1), u i := by
    have hne : (Finset.univ : Finset (Fin (M - 1))).Nonempty := by
      refine ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    calc ((M - 1 : ℕ) : ℝ) * (a / (M : ℝ) - δ)
        = ∑ _ : Fin (M - 1), (a / (M : ℝ) - δ) := by simp [mul_sub]
      _ < ∑ i : Fin (M - 1), u i := Finset.sum_lt_sum_of_nonempty hne (fun i _ => hu_lo i)
  have hsum_hi : ∑ i : Fin (M - 1), u i < ((M - 1 : ℕ) : ℝ) * (a / (M : ℝ) + δ) := by
    have hne : (Finset.univ : Finset (Fin (M - 1))).Nonempty := by
      refine ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    calc ∑ i : Fin (M - 1), u i
        < ∑ _ : Fin (M - 1), (a / (M : ℝ) + δ) :=
          Finset.sum_lt_sum_of_nonempty hne (fun i _ => hu_hi i)
      _ = ((M - 1 : ℕ) : ℝ) * (a / (M : ℝ) + δ) := by simp [mul_add]
  have hM1_cast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hlast_R : last ∈ R := by
    dsimp [last]
    exact R.sub_mem ha.1 (R.sum_mem fun i _ => (hu_pos i).1)
  have hlast_pos : 0 < last := by
    dsimp [last]
    rw [hM1_cast] at hsum_hi
    have hcalc : ((M : ℝ) - 1) * (a / (M : ℝ) + δ) =
        a - a / (M : ℝ) + ((M : ℝ) - 1) * δ := by field_simp
    have hbd : ((M : ℝ) - 1) * δ < a / (M : ℝ) := by
      have : ((M : ℝ) - 1) * δ < (M : ℝ) * δ := by nlinarith
      rw [hδ_lt_half] at this
      have : a / (2 * (M : ℝ)) < a / (M : ℝ) := by
        rw [div_lt_div_iff₀ (by positivity) hM_pos]; nlinarith
      linarith
    linarith
  have hlast_lt : last < ε := by
    dsimp [last]
    rw [hM1_cast] at hsum_lo
    have hcalc : ((M : ℝ) - 1) * (a / (M : ℝ) - δ) =
        a - a / (M : ℝ) - ((M : ℝ) - 1) * δ := by field_simp
    have hbd : ((M : ℝ) - 1) * δ < a / (M : ℝ) := by
      have : ((M : ℝ) - 1) * δ < (M : ℝ) * δ := by nlinarith
      rw [hδ_lt_half] at this
      have : a / (2 * (M : ℝ)) < a / (M : ℝ) := by
        rw [div_lt_div_iff₀ (by positivity) hM_pos]; nlinarith
      linarith
    have h2 : 2 * a / (M : ℝ) = a / (M : ℝ) + a / (M : ℝ) := by ring
    linarith
  refine ⟨w, fun i => ?_, hsum_eq⟩
  dsimp [w]
  split_ifs with h
  · refine ⟨hu_pos ⟨i.val, h⟩, ?_⟩
    have h1 := hu_hi ⟨i.val, h⟩
    have h2 : δ < a / (M : ℝ) := by
      dsimp [δ]; rw [div_lt_div_iff₀ (by positivity) hM_pos]
      have hMlt : (M : ℝ) < 2 * (M : ℝ) ^ 2 := by nlinarith
      nlinarith
    have h3 : 2 * a / (M : ℝ) = a / (M : ℝ) + a / (M : ℝ) := by ring
    linarith
  · exact ⟨⟨hlast_R, hlast_pos⟩, hlast_lt⟩

/-! ### Section 1: Coefficient reversal between `p_\Lambda(t)` and `q_\Lambda(t)` -/

private lemma prod_pPoly_natDegree_le {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∏ j ∈ s, (Polynomial.X - Polynomial.C (f j))).natDegree ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    calc ((Polynomial.X - Polynomial.C (f a)) * ∏ j ∈ s, (Polynomial.X - Polynomial.C (f j))).natDegree
        ≤ (Polynomial.X - Polynomial.C (f a)).natDegree +
            (∏ j ∈ s, (Polynomial.X - Polynomial.C (f j))).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 1 + s.card := by
          have h1 : (Polynomial.X - Polynomial.C (f a)).natDegree = 1 :=
            Polynomial.natDegree_X_sub_C (f a)
          omega
      _ = s.card + 1 := Nat.add_comm 1 s.card

private lemma prod_qPoly_coeff_rev {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∏ j ∈ s, (1 - Polynomial.C (f j) * Polynomial.X)).coeff 0 = 1 ∧
    (∀ n : ℕ, n ≤ s.card →
      (∏ j ∈ s, (1 - Polynomial.C (f j) * Polynomial.X)).coeff n =
      (∏ j ∈ s, (Polynomial.X - Polynomial.C (f j))).coeff (s.card - n)) ∧
    (∀ n : ℕ, s.card < n →
      (∏ j ∈ s, (1 - Polynomial.C (f j) * Polynomial.X)).coeff n = 0) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp, ?_, ?_⟩
    · intro n hn
      have hn0 : n = 0 := Nat.le_zero.mp hn
      subst hn0; simp
    · intro n hn
      simp only [Finset.card_empty] at hn
      simp [Polynomial.coeff_one, Nat.ne_of_gt hn]
  | insert a s ha ih =>
    rcases ih with ⟨ih0, ih_le, ih_gt⟩
    set P := ∏ j ∈ s, (Polynomial.X - Polynomial.C (f j))
    set Q := ∏ j ∈ s, (1 - Polynomial.C (f j) * Polynomial.X)
    have hP_deg : ∀ m : ℕ, s.card < m → P.coeff m = 0 := fun m hm =>
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (prod_pPoly_natDegree_le s f) hm)
    have hQ_ins : (∏ j ∈ insert a s, (1 - Polynomial.C (f j) * Polynomial.X)) =
        (1 - Polynomial.C (f a) * Polynomial.X) * Q := Finset.prod_insert ha
    have hP_ins : (∏ j ∈ insert a s, (Polynomial.X - Polynomial.C (f j))) =
        (Polynomial.X - Polynomial.C (f a)) * P := Finset.prod_insert ha
    have hQ_coeff : ∀ n : ℕ, ((1 - Polynomial.C (f a) * Polynomial.X) * Q).coeff n =
        Q.coeff n - f a * (if n = 0 then 0 else Q.coeff (n - 1)) := by
      intro n
      rw [sub_mul, one_mul, mul_assoc, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      cases n with
      | zero => simp
      | succ k => simp [Polynomial.coeff_X_mul]
    have hP_coeff : ∀ m : ℕ, ((Polynomial.X - Polynomial.C (f a)) * P).coeff m =
        (if m = 0 then 0 else P.coeff (m - 1)) - f a * P.coeff m := by
      intro m
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      cases m with
      | zero => simp
      | succ k => simp [Polynomial.coeff_X_mul]
    rw [hQ_ins, hP_ins, Finset.card_insert_of_notMem ha]
    refine ⟨?_, ?_, ?_⟩
    · rw [hQ_coeff 0]; simp [ih0]
    · intro n hn
      rw [hQ_coeff n, hP_coeff (s.card + 1 - n)]
      by_cases hn0 : n = 0
      · subst hn0
        have hpos : s.card + 1 - 0 ≠ 0 := by omega
        simp only [ite_true, mul_zero, sub_zero, hpos, ite_false]
        have h1 : s.card + 1 - 0 - 1 = s.card := by omega
        have h2 : s.card + 1 - 0 = s.card + 1 := by omega
        rw [h1, h2, hP_deg (s.card + 1) (by omega), mul_zero, sub_zero]
        simpa using ih_le 0 (Nat.zero_le _)
      · by_cases htop : n = s.card + 1
        · subst htop
          have hsub0 : s.card + 1 - (s.card + 1) = 0 := by omega
          simp only [hn0, ite_false, hsub0, ite_true, zero_sub]
          rw [ih_gt (s.card + 1) (by omega), zero_sub]
          have h1 : s.card + 1 - 1 = s.card := by omega
          rw [h1, ih_le s.card le_rfl]
          simp
        · have hn_le : n ≤ s.card := by omega
          have hsub_ne : s.card + 1 - n ≠ 0 := by omega
          simp only [hn0, ite_false, hsub_ne]
          have h1 : s.card + 1 - n - 1 = s.card - n := by omega
          have h2 : s.card + 1 - n = s.card - (n - 1) := by omega
          rw [h1, h2, ih_le n hn_le, ih_le (n - 1) (by omega)]
    · intro n hn
      rw [hQ_coeff n]
      have hn0 : n ≠ 0 := by omega
      simp only [hn0, ite_false]
      rw [ih_gt n (by omega), ih_gt (n - 1) (by omega), mul_zero, sub_zero]

/-- Section 1 equivalence: `p_\Lambda(t) \in R[t] \iff q_\Lambda(t) \in 1 + t R[t]`. -/
theorem section_1_coeffs_equiv_qPoly_proved (R : Subring ℝ) {k : ℕ} (Λ : Fin k → ℂ) :
    SatisfiesCoeffs R Λ ↔
      ((qPoly Λ).coeff 0 = 1 ∧ ∀ n : ℕ, ∃ c : ℝ, c ∈ R ∧ (qPoly Λ).coeff n = (c : ℂ)) := by
  have hrev := prod_qPoly_coeff_rev (Finset.univ : Finset (Fin k)) Λ
  simp only [Finset.card_univ, Fintype.card_fin] at hrev
  rcases hrev with ⟨hq0, hq_le, hq_gt⟩
  have hp_deg : ∀ m : ℕ, k < m → (pPoly Λ).coeff m = 0 := fun m hm =>
    Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (by
        have h := prod_pPoly_natDegree_le (Finset.univ : Finset (Fin k)) Λ
        rw [Finset.card_univ, Fintype.card_fin] at h
        exact h) hm)
  constructor
  · intro hC
    refine ⟨hq0, fun n => ?_⟩
    by_cases hn : n ≤ k
    · rw [qPoly, hq_le n hn]
      exact hC (k - n)
    · rw [qPoly, hq_gt n (by omega)]
      exact ⟨0, R.zero_mem, by simp⟩
  · rintro ⟨_, hqR⟩ n
    by_cases hn : n ≤ k
    · have h1 : (pPoly Λ).coeff n = (qPoly Λ).coeff (k - n) := by
        rw [qPoly, hq_le (k - n) (by omega)]
        congr 1; omega
      rw [h1]
      exact hqR (k - n)
    · rw [hp_deg n (by omega)]
      exact ⟨0, R.zero_mem, by simp⟩

/-! ### Helper lemmas for `perronRoot`, `secondaryRadius`, `spectralGap`, `traceFloor` -/

lemma dense_perronRoot_eq_of_perron {k : ℕ} {Λ : Fin k → ℂ} {i₀ : Fin k} {r : ℝ}
    (hr : 0 < r) (hi₀ : Λ i₀ = (r : ℂ)) (hdom : ∀ j : Fin k, j ≠ i₀ → ‖Λ j‖ < r) :
    perronRoot Λ = r := by
  unfold perronRoot
  apply le_antisymm
  · apply csSup_le
    · exact ⟨‖Λ i₀‖, ⟨i₀, rfl⟩⟩
    · rintro x ⟨j, rfl⟩
      dsimp only
      by_cases hj : j = i₀
      · subst hj; rw [hi₀, Complex.norm_real, Real.norm_of_nonneg hr.le]
      · exact (hdom j hj).le
  · apply le_csSup
    · exact (Set.finite_range _).bddAbove
    · refine ⟨i₀, ?_⟩
      dsimp only
      rw [hi₀, Complex.norm_real, Real.norm_of_nonneg hr.le]

lemma secondaryRadius_eq_of_two {Λ : Fin 2 → ℂ} {i₀ i₁ : Fin 2} {r : ℝ}
    (hr : 0 < r) (hne : i₁ ≠ i₀) (hi₀ : Λ i₀ = (r : ℂ)) (hdom : ‖Λ i₁‖ < r) :
    secondaryRadius Λ = ‖Λ i₁‖ := by
  have hP : perronRoot Λ = r := by
    apply dense_perronRoot_eq_of_perron hr hi₀
    intro j hj
    have : j = i₁ := by fin_cases i₀ <;> fin_cases i₁ <;> fin_cases j <;> simp_all
    subst this; exact hdom
  unfold secondaryRadius
  rw [hP]
  have hset : { x : ℝ | ∃ j : Fin 2, ‖Λ j‖ < r ∧ x = ‖Λ j‖ } = {‖Λ i₁‖} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, hjlt, rfl⟩
      have hji₀ : j ≠ i₀ := by
        intro h; subst h; rw [hi₀, Complex.norm_real, Real.norm_of_nonneg hr.le] at hjlt
        exact lt_irrefl _ hjlt
      have : j = i₁ := by fin_cases i₀ <;> fin_cases i₁ <;> fin_cases j <;> simp_all
      subst this; rfl
    · rintro rfl
      exact ⟨i₁, hdom, rfl⟩
  rw [hset, csSup_singleton]

/-! ### Section 1 & Fig. 1(b): Small-tuple realization (`k \in \{1, 2\}`) -/

private lemma charpoly_fin1 (a : ℂ) :
    Matrix.charpoly !![a] = Polynomial.X - Polynomial.C a := by
  rw [Matrix.charpoly, Matrix.charmatrix]
  simp

private lemma charpoly_fin2 (a b c d : ℂ) :
    Matrix.charpoly !![a, b; c, d] =
      Polynomial.X ^ 2 - Polynomial.C (a + d) * Polynomial.X + Polynomial.C (a * d - b * c) := by
  rw [Matrix.charpoly, Matrix.charmatrix]
  simp [Matrix.det_fin_two]
  ring

/-- Section 1 & Fig. 1(b) small-tuple realization (`k \in \{1, 2\}`). -/
theorem section_1_small_k_realization_proved (R : Subring ℝ) (hR : R ≠ ⊥) :
    (∀ (Λ : Fin 1 → ℂ), SatisfiesBH R Λ →
      ∃ A : Matrix (Fin 1) (Fin 1) ℝ,
        MatrixOverRNonneg R A ∧ IsPrimitive A ∧ HasNonzeroSpectrum A Λ) ∧
    (∀ (Λ : Fin 2 → ℂ), SatisfiesBH R Λ →
      spectralGap Λ < traceFloor Λ ∧
      ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
        MatrixOverRNonneg R A ∧ IsPrimitive A ∧ HasNonzeroSpectrum A Λ) := by
  constructor
  · -- k = 1
    intro Λ ⟨hnz, hP, hC, _⟩
    rcases hP with ⟨i₀, r, hr, hi₀, _⟩
    have hi0 : i₀ = 0 := Subsingleton.elim i₀ 0
    subst hi0
    have hp : pPoly Λ = Polynomial.X - Polynomial.C (r : ℂ) := by
      simp [pPoly, hi₀]
    rcases hC 0 with ⟨c, hcR, hc_eq⟩
    rw [hp] at hc_eq
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub] at hc_eq
    have hr_eq : r = -c := by
      have h1 : (-r : ℝ) = c := Complex.ofReal_injective (by simpa using hc_eq)
      linarith
    have hrR : r ∈ R := by rw [hr_eq]; exact R.neg_mem hcR
    refine ⟨!![r], ?_, ?_, ?_⟩
    · intro i j
      fin_cases i; fin_cases j
      exact ⟨hrR, hr.le⟩
    · refine ⟨by omega, ?_, ⟨1, le_rfl, ?_⟩⟩
      · intro i j; fin_cases i; fin_cases j; exact hr.le
      · intro i j; fin_cases i; fin_cases j; simp [hr]
    · refine ⟨hnz, le_rfl, ?_⟩
      have hmap : (!![r] : Matrix (Fin 1) (Fin 1) ℝ).map Complex.ofReal = !![(r : ℂ)] := by
        ext i j; fin_cases i; fin_cases j; simp
      rw [hmap, charpoly_fin1, hp]
      simp
  · -- k = 2
    intro Λ ⟨hnz, hP, hC, _⟩
    rcases hP with ⟨i₀, lam₁, hlam₁_pos, hi₀, hdom⟩
    let i₁ : Fin 2 := if i₀ = 0 then 1 else 0
    have hne : i₁ ≠ i₀ := by fin_cases i₀ <;> simp [i₁]
    have hdom₁ : ‖Λ i₁‖ < lam₁ := hdom i₁ hne
    have hpair : pPoly Λ = (Polynomial.X - Polynomial.C (Λ i₀)) * (Polynomial.X - Polynomial.C (Λ i₁)) := by
      unfold pPoly
      fin_cases i₀ <;> simp [i₁, Fin.prod_univ_two, mul_comm]
    have hpair_exp : pPoly Λ = Polynomial.X ^ 2 - Polynomial.C (Λ i₀ + Λ i₁) * Polynomial.X +
        Polynomial.C (Λ i₀ * Λ i₁) := by
      rw [hpair]
      simp only [map_add, map_mul]
      ring
    rcases hC 1 with ⟨c₁, hc₁R, hc₁_eq⟩
    rcases hC 0 with ⟨c₀, hc₀R, hc₀_eq⟩
    have hs1_eq : Λ i₀ + Λ i₁ = ((-c₁ : ℝ) : ℂ) := by
      rw [hpair_exp] at hc₁_eq
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_one, Polynomial.coeff_C_succ] at hc₁_eq
      norm_num at hc₁_eq
      push_cast
      linear_combination -hc₁_eq
    have hc0_eq : Λ i₀ * Λ i₁ = (c₀ : ℂ) := by
      rw [hpair_exp] at hc₀_eq
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero] at hc₀_eq
      norm_num at hc₀_eq
      exact hc₀_eq
    set s₁ : ℝ := -c₁
    have hs₁R : s₁ ∈ R := R.neg_mem hc₁R
    set r₂ : ℝ := s₁ - lam₁
    have hΛ₁ : Λ i₁ = (r₂ : ℂ) := by
      have h1 : (lam₁ : ℂ) + Λ i₁ = (s₁ : ℂ) := by rw [← hi₀]; exact hs1_eq
      dsimp [r₂]; push_cast; linear_combination h1
    have hr₂_ne : r₂ ≠ 0 := by
      intro h0; apply hnz i₁; rw [hΛ₁, h0]; simp
    have hr₂_abs_lt : |r₂| < lam₁ := by
      rw [hΛ₁, Complex.norm_real, Real.norm_eq_abs] at hdom₁
      exact hdom₁
    have hprod_eq : lam₁ * r₂ = c₀ := by
      apply Complex.ofReal_injective
      push_cast
      rw [← hi₀, ← hΛ₁]; exact hc0_eq
    have hs₁_eq_real : s₁ = lam₁ + r₂ := by dsimp [r₂]; ring
    have hs₁_pos : 0 < s₁ := by
      have := (abs_lt.mp hr₂_abs_lt).1
      linarith
    have hP_val : perronRoot Λ = lam₁ := dense_perronRoot_eq_of_perron hlam₁_pos hi₀ hdom
    have hsec_val : secondaryRadius Λ = |r₂| := by
      have h := secondaryRadius_eq_of_two hlam₁_pos hne hi₀ hdom₁
      rw [hΛ₁, Complex.norm_real, Real.norm_eq_abs] at h
      exact h
    -- Part 1: G(Λ) < M_+(Λ)
    have hG_lt_M : spectralGap Λ < traceFloor Λ := by
      set τ : ℝ := |r₂| / lam₁
      have hτ_pos : 0 < τ := div_pos (abs_pos.mpr hr₂_ne) hlam₁_pos
      have hτ_lt1 : τ < 1 := (div_lt_one hlam₁_pos).mpr hr₂_abs_lt
      have hG_eq : spectralGap Λ = 1 - τ := by
        unfold spectralGap; rw [hP_val, hsec_val]
      have hτ3_lt : τ ^ 3 < τ := by
        have hτ2 : τ ^ 2 < 1 := by nlinarith
        nlinarith
      have htr_re : ∀ n : ℕ, (powerTrace Λ n).re = lam₁ ^ n + r₂ ^ n := by
        intro n
        have hsum : powerTrace Λ n = (lam₁ : ℂ) ^ n + (r₂ : ℂ) ^ n := by
          unfold powerTrace
          have : ∑ j : Fin 2, (Λ j) ^ n = (Λ i₀) ^ n + (Λ i₁) ^ n := by
            fin_cases i₀ <;> simp [i₁, Fin.sum_univ_two, add_comm]
          rw [this, hi₀, hΛ₁]
        rw [hsum]
        norm_cast
      have hratio_ge : ∀ n : ℕ, 2 ≤ n → 1 - τ ^ 3 ≤ (powerTrace Λ n).re / lam₁ ^ n := by
        intro n hn
        rw [htr_re n, add_div, div_self (pow_ne_zero n hlam₁_pos.ne'), ← div_pow]
        have habs : |(r₂ / lam₁) ^ n| = τ ^ n := by
          rw [abs_pow, abs_div, abs_of_pos hlam₁_pos]
        have hge : -(τ ^ n) ≤ (r₂ / lam₁) ^ n := by
          have := neg_abs_le ((r₂ / lam₁) ^ n)
          linarith [habs]
        by_cases hn2 : n = 2
        · subst hn2
          have hsq : 0 ≤ (r₂ / lam₁) ^ 2 := sq_nonneg _
          have : 0 ≤ τ ^ 3 := by positivity
          linarith
        · have hn3 : 3 ≤ n := by omega
          have hpow : τ ^ n ≤ τ ^ 3 := pow_le_pow_of_le_one hτ_pos.le hτ_lt1.le hn3
          linarith
      have hnonempty : { x : ℝ | ∃ n : ℕ, 2 ≤ n ∧ 0 < (powerTrace Λ n).re ∧
          x = (powerTrace Λ n).re / (perronRoot Λ) ^ n }.Nonempty := by
        refine ⟨(powerTrace Λ 2).re / lam₁ ^ 2, 2, le_rfl, ?_, by rw [hP_val]⟩
        rw [htr_re 2]
        have : 0 < lam₁ ^ 2 := sq_pos_of_pos hlam₁_pos
        have : 0 ≤ r₂ ^ 2 := sq_nonneg r₂
        linarith
      have hM_ge : 1 - τ ^ 3 ≤ traceFloor Λ := by
        unfold traceFloor
        apply le_csInf hnonempty
        rintro x ⟨n, hn, _, rfl⟩
        rw [hP_val]
        exact hratio_ge n hn
      linarith
    -- Part 2: 2×2 primitive realization over R_{\ge 0}
    refine ⟨hG_lt_M, ?_⟩
    by_cases hr₂_neg : r₂ < 0
    · -- Companion matrix !![s₁, 1; -c₀, 0]
      have hnc₀_pos : 0 < -c₀ := by nlinarith
      have hnc₀R : -c₀ ∈ R := R.neg_mem hc₀R
      refine ⟨!![s₁, 1; -c₀, 0], ?_, ?_, ?_⟩
      · intro i j
        fin_cases i <;> fin_cases j
        · exact ⟨hs₁R, hs₁_pos.le⟩
        · exact ⟨R.one_mem, by norm_num⟩
        · exact ⟨hnc₀R, hnc₀_pos.le⟩
        · exact ⟨R.zero_mem, le_rfl⟩
      · refine ⟨by omega, ?_, ⟨2, by omega, ?_⟩⟩
        · intro i j
          fin_cases i <;> fin_cases j <;> simp [hs₁_pos.le, hnc₀_pos.le]
        · intro i j
          rw [sq]
          fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith
      · refine ⟨hnz, le_rfl, ?_⟩
        have hmap : (!![s₁, 1; -c₀, 0] : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal =
            !![(s₁ : ℂ), 1; ((-c₀ : ℝ) : ℂ), 0] := by
          ext i j; fin_cases i <;> fin_cases j <;> simp
        rw [hmap, charpoly_fin2, hpair_exp, hs1_eq, hc0_eq]
        simp [s₁]
    · -- r₂ > 0: pick a ∈ R_+ ∩ (r₂, lam₁), take !![a, 1; a*d - c₀, d]
      have hr₂_pos : 0 < r₂ := lt_of_le_of_ne (not_lt.mp hr₂_neg) (Ne.symm hr₂_ne)
      have hr₂_lt : r₂ < lam₁ := by rw [abs_of_pos hr₂_pos] at hr₂_abs_lt; exact hr₂_abs_lt
      rcases lemma_2_1_dense_proved R hR r₂ lam₁ hr₂_pos hr₂_lt with ⟨a, haR, hra, hal⟩
      set d : ℝ := s₁ - a
      have hdR : d ∈ R := R.sub_mem hs₁R haR.1
      have hd_pos : 0 < d := by linarith
      set c : ℝ := a * d - c₀
      have hcR : c ∈ R := R.sub_mem (R.mul_mem haR.1 hdR) hc₀R
      have hc_pos : 0 < c := by
        have : c = (lam₁ - a) * (a - r₂) := by
          dsimp [c, d]; rw [← hprod_eq, hs₁_eq_real]; ring
        rw [this]
        exact mul_pos (sub_pos.mpr hal) (sub_pos.mpr hra)
      refine ⟨!![a, 1; c, d], ?_, ?_, ?_⟩
      · intro i j
        fin_cases i <;> fin_cases j
        · exact ⟨haR.1, haR.2.le⟩
        · exact ⟨R.one_mem, by norm_num⟩
        · exact ⟨hcR, hc_pos.le⟩
        · exact ⟨hdR, hd_pos.le⟩
      · refine ⟨by omega, ?_, ⟨1, le_rfl, ?_⟩⟩
        · intro i j
          fin_cases i <;> fin_cases j <;> simp [haR.2.le, hc_pos.le, hd_pos.le]
        · intro i j
          fin_cases i <;> fin_cases j <;> simp [haR.2, hc_pos, hd_pos]
      · refine ⟨hnz, le_rfl, ?_⟩
        have hmap : (!![a, 1; c, d] : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal =
            !![(a : ℂ), 1; (c : ℂ), (d : ℂ)] := by
          ext i j; fin_cases i <;> fin_cases j <;> simp
        rw [hmap, charpoly_fin2, hpair_exp, hs1_eq, hc0_eq]
        have had : (a : ℂ) + (d : ℂ) = (s₁ : ℂ) := by
          norm_cast; dsimp [d]; ring
        have hdet : (a : ℂ) * (d : ℂ) - 1 * (c : ℂ) = (c₀ : ℂ) := by
          norm_cast; dsimp [c]; ring
        rw [had, hdet]
        simp [s₁]

/-! ### Section 6: Graded necessity for non-unital subrings & `2\mathbb{Z}[\sqrt{2}]` counterexample -/

private lemma coeff_prod_linear_finset {ι : Type*} [DecidableEq ι]
    (T : Finset ι) (a b : ι → ℝ) (k : ℕ) :
    (∏ i ∈ T, (Polynomial.C (a i) * Polynomial.X + Polynomial.C (b i))).coeff k =
      ∑ U ∈ T.powersetCard k, (∏ i ∈ U, a i) * (∏ i ∈ T \ U, b i) := by
  induction T using Finset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp
    | succ k =>
      have hempty : (∅ : Finset ι).powersetCard (k + 1) = ∅ := by
        ext U; simp only [Finset.mem_powersetCard, Finset.subset_empty, Finset.notMem_empty,
          iff_false, not_and]
        rintro rfl; simp
      rw [hempty]
      simp [Polynomial.coeff_one]
  | insert x s hx ih =>
    rw [Finset.prod_insert hx]
    have hmul : ((Polynomial.C (a x) * Polynomial.X + Polynomial.C (b x)) *
        ∏ i ∈ s, (Polynomial.C (a i) * Polynomial.X + Polynomial.C (b i))).coeff k =
        a x * (if k = 0 then 0 else
            (∏ i ∈ s, (Polynomial.C (a i) * Polynomial.X + Polynomial.C (b i))).coeff (k - 1)) +
        b x * (∏ i ∈ s, (Polynomial.C (a i) * Polynomial.X + Polynomial.C (b i))).coeff k := by
      rw [add_mul, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
      cases k with
      | zero => simp
      | succ k' => simp [Polynomial.coeff_X_mul]
    rw [hmul]
    cases k with
    | zero =>
      simp only [ite_true, mul_zero, zero_add]
      rw [ih 0]
      simp [Finset.powersetCard_zero, Finset.prod_insert hx, mul_comm]
    | succ k' =>
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      rw [Finset.powersetCard_succ_insert hx]
      have hdisj : Disjoint (s.powersetCard (k' + 1)) ((s.powersetCard k').image (insert x)) := by
        rw [Finset.disjoint_left]
        intro U hU1 hU2
        rw [Finset.mem_powersetCard] at hU1
        rw [Finset.mem_image] at hU2
        rcases hU2 with ⟨V, _, rfl⟩
        exact hx (hU1.1 (Finset.mem_insert_self x V))
      rw [Finset.sum_union hdisj, Finset.sum_image]
      · rw [ih k', ih (k' + 1), Finset.mul_sum, Finset.mul_sum, add_comm]
        congr 1
        · refine Finset.sum_congr rfl fun U hU => ?_
          rw [Finset.mem_powersetCard] at hU
          have hxU : x ∉ U := fun h => hx (hU.1 h)
          have hsdiff : insert x s \ U = insert x (s \ U) := Finset.insert_sdiff_of_notMem s hxU
          have hxSU : x ∉ s \ U := fun h => hx (Finset.mem_sdiff.mp h).1
          rw [hsdiff, Finset.prod_insert hxSU]; ring
        · refine Finset.sum_congr rfl fun V hV => ?_
          rw [Finset.mem_powersetCard] at hV
          have hxV : x ∉ V := fun h => hx (hV.1 h)
          have hsdiff : insert x s \ insert x V = s \ V := by
            ext y
            simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
            constructor
            · rintro ⟨rfl | hys, hyx, hyV⟩
              · exact absurd rfl hyx
              · exact ⟨hys, hyV⟩
            · rintro ⟨hys, hyV⟩
              exact ⟨Or.inr hys, fun h => hx (h ▸ hys), hyV⟩
          rw [Finset.prod_insert hxV, hsdiff]; ring
      · intro V₁ hV₁ V₂ hV₂ heq
        simp only [Finset.mem_coe, Finset.mem_powersetCard] at hV₁ hV₂
        have hx1 : x ∉ V₁ := fun h => hx (hV₁.1 h)
        have hx2 : x ∉ V₂ := fun h => hx (hV₂.1 h)
        have := congrArg (fun t => t.erase x) heq
        simpa [Finset.erase_insert hx1, Finset.erase_insert hx2] using this

/-- Section 6 graded necessity for non-unital subrings. -/
theorem section_6_nonunital_graded_necessity_proved (S : Set ℝ)
    (_h0 : (0 : ℝ) ∈ S)
    (_hadd : ∀ x y : ℝ, x ∈ S → y ∈ S → x + y ∈ S)
    (hneg : ∀ x : ℝ, x ∈ S → -x ∈ S)
    (_hmul : ∀ x y : ℝ, x ∈ S → y ∈ S → x * y ∈ S)
    {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) (hA : ∀ i j : Fin D, A i j ∈ S)
    (m : ℕ) (hm1 : 1 ≤ m) (hmD : m ≤ D) :
    (Matrix.charpoly A).coeff (D - m) ∈
      AddSubgroup.closure { x : ℝ | ∃ f : Fin m → ℝ, (∀ i : Fin m, f i ∈ S) ∧ x = ∏ i : Fin m, f i } := by
  classical
  let G : AddSubgroup ℝ :=
    AddSubgroup.closure { x : ℝ | ∃ f : Fin m → ℝ, (∀ i : Fin m, f i ∈ S) ∧ x = ∏ i : Fin m, f i }
  rw [Matrix.charpoly, Matrix.det_apply, Polynomial.finsetSum_coeff]
  refine G.sum_mem fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul, Polynomial.coeff_intCast_mul, ← zsmul_eq_mul]
  refine G.zsmul_mem ?_ (Equiv.Perm.sign σ : ℤ)
  have hprod_eq : ∏ i : Fin D, Matrix.charmatrix A (σ i) i =
      ∏ i : Fin D, (Polynomial.C (if σ i = i then (1 : ℝ) else 0) * Polynomial.X +
        Polynomial.C (-A (σ i) i)) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
    split_ifs <;> simp [sub_eq_add_neg]
  rw [hprod_eq, coeff_prod_linear_finset]
  refine G.sum_mem fun U hU => ?_
  rw [Finset.mem_powersetCard] at hU
  have hcard : (Finset.univ \ U).card = m := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hU.2]
    omega
  by_cases hU_fix : ∀ i ∈ U, σ i = i
  · have hprod1 : ∏ i ∈ U, (if σ i = i then (1 : ℝ) else 0) = 1 :=
      Finset.prod_eq_one fun i hi => by simp only [hU_fix i hi, ite_true]
    rw [hprod1, one_mul]
    have hcard_coe : Fintype.card ↑(Finset.univ \ U) = m := by
      rw [Fintype.card_coe]; exact hcard
    let e : Fin m ≃ ↑(Finset.univ \ U) := (Fintype.equivFinOfCardEq hcard_coe).symm
    have hprod_mem : (∏ i ∈ Finset.univ \ U, (-A (σ i) i)) ∈ G := by
      apply AddSubgroup.subset_closure
      refine ⟨fun j : Fin m => -A (σ (e j).1) (e j).1, fun j => hneg _ (hA _ _), ?_⟩
      rw [← Finset.prod_coe_sort (Finset.univ \ U)]
      exact (Equiv.prod_comp e (fun x : ↑(Finset.univ \ U) => -A (σ x.1) x.1)).symm
    exact hprod_mem
  · push Not at hU_fix
    rcases hU_fix with ⟨i, hiU, hne⟩
    have hprod0 : ∏ j ∈ U, (if σ j = j then (1 : ℝ) else 0) = 0 :=
      Finset.prod_eq_zero hiU (by simp only [hne, ite_false])
    rw [hprod0, zero_mul]
    exact G.zero_mem

/-- Section 6 non-unital counterexample over `2\mathbb{Z}[\sqrt{2}]`. -/
theorem section_6_nonunital_counterexample_proved :
    let s3 : ℂ := ((Real.sqrt 3 : ℝ) : ℂ)
    let Λ : Fin 2 → ℂ := ![1 + s3, 1 - s3]
    SatisfiesPerron Λ ∧
    pPoly Λ = Polynomial.X ^ 2 - Polynomial.C 2 * Polynomial.X - Polynomial.C 2 ∧
    ((-2 : ℝ) ∈ twoZSqrt2Set) ∧
    (∀ n : ℕ, 1 ≤ n → ∃ s : ℝ, 0 < s ∧ powerTrace Λ n = (s : ℂ)) ∧
    (∀ (D : ℕ) (A : Matrix (Fin D) (Fin D) ℝ),
      (∀ i j : Fin D, A i j ∈ twoZSqrt2Set) → ¬ HasNonzeroSpectrum A Λ) := by
  dsimp only
  set s3r : ℝ := Real.sqrt 3
  have hs3_sq : s3r ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_gt1 : 1 < s3r := by
    have : (1 : ℝ) < Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact this
  have h1s3_pos : 0 < 1 + s3r := by linarith
  have habs_lt : |1 - s3r| < 1 + s3r := by
    rw [abs_of_neg (by linarith)]; linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- SatisfiesPerron
    refine ⟨0, 1 + s3r, h1s3_pos, by simp [s3r], fun j hj => ?_⟩
    fin_cases j
    · exact absurd rfl hj
    · change ‖(1 : ℂ) - (s3r : ℂ)‖ < 1 + s3r
      have : (1 : ℂ) - (s3r : ℂ) = ((1 - s3r : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs]
      exact habs_lt
  · -- pPoly = X^2 - 2X - 2
    unfold pPoly
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsq : ((s3r : ℂ)) ^ 2 = 3 := by
      norm_cast
    calc (Polynomial.X - Polynomial.C (1 + (s3r : ℂ))) *
            (Polynomial.X - Polynomial.C (1 - (s3r : ℂ)))
        = Polynomial.X ^ 2 - Polynomial.C 2 * Polynomial.X +
            Polynomial.C (1 - ((s3r : ℂ)) ^ 2) := by
          simp only [map_add, map_sub, map_one, map_ofNat, map_pow]
          ring
      _ = Polynomial.X ^ 2 - Polynomial.C 2 * Polynomial.X - Polynomial.C 2 := by
          rw [hsq]
          norm_num
          ring
  · -- -2 ∈ 2ℤ[√2]
    exact ⟨-1, 0, by norm_num⟩
  · -- ∀ n ≥ 1, s_n > 0
    intro n hn
    refine ⟨(1 + s3r) ^ n + (1 - s3r) ^ n, ?_, ?_⟩
    · have h1 : |(1 - s3r) ^ n| < (1 + s3r) ^ n := by
        rw [abs_pow]
        exact pow_lt_pow_left₀ habs_lt (abs_nonneg _) (by omega)
      have h2 := neg_abs_le ((1 - s3r) ^ n)
      linarith
    · unfold powerTrace
      simp [Fin.sum_univ_two]
  · -- Unrealizability over 2ℤ[√2]
    intro D A hA ⟨_, h2D, hchar⟩
    have h0 : (0 : ℝ) ∈ twoZSqrt2Set := ⟨0, 0, by norm_num⟩
    have hadd : ∀ x y : ℝ, x ∈ twoZSqrt2Set → y ∈ twoZSqrt2Set → x + y ∈ twoZSqrt2Set := by
      rintro x y ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
      exact ⟨a₁ + a₂, b₁ + b₂, by push_cast; ring⟩
    have hneg : ∀ x : ℝ, x ∈ twoZSqrt2Set → -x ∈ twoZSqrt2Set := by
      rintro x ⟨a, b, rfl⟩
      exact ⟨-a, -b, by push_cast; ring⟩
    have hmul : ∀ x y : ℝ, x ∈ twoZSqrt2Set → y ∈ twoZSqrt2Set → x * y ∈ twoZSqrt2Set := by
      rintro x y ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
      refine ⟨2 * a₁ * a₂ + 4 * b₁ * b₂, 2 * a₁ * b₂ + 2 * b₁ * a₂, ?_⟩
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      push_cast
      linear_combination 4 * (b₁ : ℝ) * (b₂ : ℝ) * hsq2
    have hmem := section_6_nonunital_graded_necessity_proved twoZSqrt2Set h0 hadd hneg hmul A hA
      2 (by omega) h2D
    -- Compute (Matrix.charpoly A).coeff (D - 2) = -2.
    have hcoeff_eq : (Matrix.charpoly A).coeff (D - 2) = -2 := by
      have hmap : (A.map Complex.ofReal).charpoly = (Matrix.charpoly A).map Complex.ofRealHom := by
        change (A.map ⇑Complex.ofRealHom).charpoly = _
        exact Matrix.charpoly_map A Complex.ofRealHom
      have hp_eq : pPoly ![1 + ((s3r : ℝ) : ℂ), 1 - ((s3r : ℝ) : ℂ)] =
          Polynomial.X ^ 2 - Polynomial.C 2 * Polynomial.X - Polynomial.C 2 := by
        unfold pPoly
        simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hsq : ((s3r : ℂ)) ^ 2 = 3 := by norm_cast
        calc (Polynomial.X - Polynomial.C (1 + (s3r : ℂ))) *
                (Polynomial.X - Polynomial.C (1 - (s3r : ℂ)))
            = Polynomial.X ^ 2 - Polynomial.C 2 * Polynomial.X +
                Polynomial.C (1 - ((s3r : ℂ)) ^ 2) := by
              simp only [map_add, map_sub, map_one, map_ofNat, map_pow]; ring
          _ = Polynomial.X ^ 2 - Polynomial.C 2 * Polynomial.X - Polynomial.C 2 := by
              rw [hsq]; norm_num; ring
      have hc := congrArg (fun P => P.coeff (D - 2)) hchar
      rw [hmap, Polynomial.coeff_map, hp_eq, Polynomial.coeff_X_pow_mul'] at hc
      simp only [le_refl, ite_true, Nat.sub_self, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero] at hc
      norm_num at hc
      exact Complex.ofReal_injective (by simpa using hc)
    rw [hcoeff_eq] at hmem
    -- Show AddSubgroup.closure ⊆ 4ℤ[√2]
    let fourSub : AddSubgroup ℝ :=
      { carrier := { x : ℝ | ∃ a b : ℤ, x = 4 * (a : ℝ) + 4 * (b : ℝ) * Real.sqrt 2 }
        zero_mem' := ⟨0, 0, by norm_num⟩
        add_mem' := by
          rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
          exact ⟨a₁ + a₂, b₁ + b₂, by push_cast; ring⟩
        neg_mem' := by
          rintro _ ⟨a, b, rfl⟩
          exact ⟨-a, -b, by push_cast; ring⟩ }
    have hsub : AddSubgroup.closure
        { x : ℝ | ∃ f : Fin 2 → ℝ, (∀ i : Fin 2, f i ∈ twoZSqrt2Set) ∧ x = ∏ i : Fin 2, f i } ≤
        fourSub := by
      rw [AddSubgroup.closure_le]
      rintro x ⟨f, hf, rfl⟩
      rcases hf 0 with ⟨a₁, b₁, h1⟩
      rcases hf 1 with ⟨a₂, b₂, h2⟩
      rw [Fin.prod_univ_two, h1, h2]
      refine ⟨a₁ * a₂ + 2 * b₁ * b₂, a₁ * b₂ + b₁ * a₂, ?_⟩
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      push_cast
      linear_combination 4 * (b₁ : ℝ) * (b₂ : ℝ) * hsq2
    rcases hsub hmem with ⟨a, b, hab⟩
    by_cases hb : b = 0
    · subst hb
      simp only [Int.cast_zero, mul_zero, zero_mul, add_zero] at hab
      have hint : (-2 : ℤ) = 4 * a := by
        have : ((-2 : ℤ) : ℝ) = ((4 * a : ℤ) : ℝ) := by push_cast; linarith
        exact Int.cast_injective this
      omega
    · have hbR : (4 * (b : ℝ)) ≠ 0 := mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hb)
      have hrat : Real.sqrt 2 = (((-2 - 4 * a : ℤ) : ℚ) / ((4 * b : ℤ) : ℚ) : ℚ) := by
        push_cast
        field_simp [hbR]
        linarith
      exact irrational_sqrt_two ⟨((-2 - 4 * a : ℤ) : ℚ) / ((4 * b : ℤ) : ℚ), hrat.symm⟩

end BoyleHandelman.Proofs
