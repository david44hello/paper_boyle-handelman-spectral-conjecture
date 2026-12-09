/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import BoyleHandelman.Defs.Construction
import all BoyleHandelman.Defs.Construction
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.RingTheory.PowerSeries.Basic

public section

namespace BoyleHandelman.Proofs

open BoyleHandelman

private lemma coeff_one_sub_C_mul_X_pow_mul (w : ℝ) (k : ℕ) (f : PowerSeries ℝ) (n : ℕ) :
    PowerSeries.coeff n
        (((1 - Polynomial.C w * Polynomial.X ^ k : Polynomial ℝ) : PowerSeries ℝ) * f) =
      PowerSeries.coeff n f - if k ≤ n then w * PowerSeries.coeff (n - k) f else 0 := by
  have hcast :
      ((1 - Polynomial.C w * Polynomial.X ^ k : Polynomial ℝ) : PowerSeries ℝ) =
        1 - PowerSeries.C w * PowerSeries.X ^ k := by
    simp [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_pow, Polynomial.coe_X]
  rw [hcast, sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul']
  split_ifs <;> simp

private lemma coeff_poly_mul_eq_sum (p : Polynomial ℝ) (f : PowerSeries ℝ) (n : ℕ) :
    PowerSeries.coeff n ((p : PowerSeries ℝ) * f) =
      ∑ j ∈ Finset.range (n + 1), p.coeff j * PowerSeries.coeff (n - j) f := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i (p : PowerSeries ℝ) * PowerSeries.coeff j f)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.coeff_coe]

private lemma coeff_poly_mul_supp (d0 : Polynomial ℝ) (N : ℕ)
    (hd0_supp : ∀ j : ℕ, j < N + 1 ∨ 2 * N < j → d0.coeff j = 0)
    (f : PowerSeries ℝ) (n : ℕ) :
    PowerSeries.coeff n ((d0 : PowerSeries ℝ) * f) =
      ∑ j ∈ Finset.Icc (N + 1) (min n (2 * N)), d0.coeff j * PowerSeries.coeff (n - j) f := by
  rw [coeff_poly_mul_eq_sum]
  symm
  refine Finset.sum_subset ?_ ?_
  · intro j hj
    rw [Finset.mem_Icc] at hj
    rw [Finset.mem_range]
    omega
  · intro j hj hnot
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Icc] at hnot
    have h0 : d0.coeff j = 0 := by
      apply hd0_supp
      omega
    simp [h0]

private lemma coeff_one_sub_d0_mul (d0 : Polynomial ℝ) (N : ℕ)
    (hd0_supp : ∀ j : ℕ, j < N + 1 ∨ 2 * N < j → d0.coeff j = 0)
    (f : PowerSeries ℝ) (n : ℕ) :
    PowerSeries.coeff n (((1 - d0 : Polynomial ℝ) : PowerSeries ℝ) * f) =
      PowerSeries.coeff n f -
        ∑ j ∈ Finset.Icc (N + 1) (min n (2 * N)), d0.coeff j * PowerSeries.coeff (n - j) f := by
  rw [Polynomial.coe_sub, Polynomial.coe_one, sub_mul, one_mul, map_sub,
    coeff_poly_mul_supp d0 N hd0_supp]

private lemma prefS_succ {R : ℕ} (ks : Fin R → ℕ) (j : Fin R) :
    (∑ i : Fin R, if i.val < j.val + 1 then ks i else 0) =
      (∑ i : Fin R, if i.val < j.val then ks i else 0) + ks j := by
  have hpoint :
      ∀ i : Fin R,
        (if i.val < j.val + 1 then ks i else 0) =
          (if i.val < j.val then ks i else 0) + (if i = j then ks i else 0) := by
    intro i
    by_cases hij : i = j
    · subst hij; simp
    · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      by_cases hlt : i.val < j.val
      · have hlt' : i.val < j.val + 1 := Nat.lt_succ_of_lt hlt
        simp [hij, hlt, hlt']
      · have hlt' : ¬ i.val < j.val + 1 := by omega
        simp [hij, hlt, hlt']
  simp_rw [hpoint, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma prefP_succ {R : ℕ} (ks : Fin R → ℕ) (ws : Fin R → ℝ) (j : Fin R) :
    (∏ i : Fin R, if i.val < j.val + 1 then
        (1 - Polynomial.C (ws i) * Polynomial.X ^ (ks i)) else 1) =
      (1 - Polynomial.C (ws j) * Polynomial.X ^ (ks j)) *
        (∏ i : Fin R, if i.val < j.val then
          (1 - Polynomial.C (ws i) * Polynomial.X ^ (ks i)) else 1) := by
  have hpoint :
      ∀ i : Fin R,
        (if i.val < j.val + 1 then
            (1 - Polynomial.C (ws i) * Polynomial.X ^ (ks i)) else 1) =
          (if i = j then (1 - Polynomial.C (ws i) * Polynomial.X ^ (ks i)) else 1) *
          (if i.val < j.val then
            (1 - Polynomial.C (ws i) * Polynomial.X ^ (ks i)) else 1) := by
    intro i
    by_cases hij : i = j
    · subst hij; simp
    · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      by_cases hlt : i.val < j.val
      · have hlt' : i.val < j.val + 1 := Nat.lt_succ_of_lt hlt
        simp [hij, hlt, hlt']
      · have hlt' : ¬ i.val < j.val + 1 := by omega
        simp [hij, hlt, hlt']
  simp_rw [hpoint, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]

private lemma cyclePoly_natDegree_le {R : ℕ} (ks : Fin R → ℕ) (ws : Fin R → ℝ) :
    (cyclePoly ks ws).natDegree ≤ ∑ j : Fin R, ks j := by
  unfold cyclePoly
  refine le_trans (Polynomial.natDegree_prod_le Finset.univ _) ?_
  refine Finset.sum_le_sum fun j _ => ?_
  refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
  simp only [Polynomial.natDegree_one, max_le_iff, Nat.zero_le, true_and]
  exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)

private lemma one_sub_d0_natDegree_le (d0 : Polynomial ℝ) (N : ℕ)
    (hd0_supp : ∀ j : ℕ, j < N + 1 ∨ 2 * N < j → d0.coeff j = 0) :
    (1 - d0).natDegree ≤ 2 * N := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
  rw [Polynomial.coeff_sub, Polynomial.coeff_one]
  have hm0 : m ≠ 0 := by omega
  have hd0m : d0.coeff m = 0 := hd0_supp m (Or.inr hm)
  simp [hm0, hd0m]

/-- Proof of Lemma 4.1 (Zero-subtraction coefficient identities for Lemma 2.5). -/
theorem lemma_4_1_zerosub_proved
    (q : Polynomial ℝ) (N R L : ℕ) (hN : 1 ≤ N)
    (ks : Fin R → ℕ) (ws : Fin R → ℝ)
    (d0 : Polynomial ℝ)
    (hd0_supp : ∀ j : ℕ, j < N + 1 ∨ 2 * N < j → d0.coeff j = 0)
    (Aser : PowerSeries ℝ)
    (_hAser_0 : PowerSeries.coeff 0 Aser = 0)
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
              ((cyclePoly ks ws : PowerSeries ℝ) * Aser))) := by
  dsimp only
  set prefS : ℕ → ℕ := fun r => ∑ j : Fin R, if j.val < r then ks j else 0
  set prefP : ℕ → Polynomial ℝ := fun r =>
    ∏ j : Fin R, if j.val < r then (1 - Polynomial.C (ws j) * Polynomial.X ^ (ks j)) else 1
  set Rser : ℕ → PowerSeries ℝ := fun r =>
    PowerSeries.mk fun m => PowerSeries.coeff (L + prefS r + m) ((prefP r : PowerSeries ℝ) * Aser)
  refine ⟨?_, ?_, ?_⟩
  · -- Part (1): peeling recursion for each j : Fin R
    intro j
    set v_j : Polynomial ℝ :=
      ∑ m ∈ Finset.range (ks j), Polynomial.C (PowerSeries.coeff m (Rser j.val)) * Polynomial.X ^ m
    ext n
    rw [coeff_one_sub_C_mul_X_pow_mul, map_add, Polynomial.coeff_coe,
      PowerSeries.coeff_X_pow_mul']
    have hvj_coeff :
        v_j.coeff n = if n < ks j then PowerSeries.coeff n (Rser j.val) else 0 := by
      simp only [v_j, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      by_cases hlt : n < ks j
      · rw [Finset.sum_eq_single n]
        · simp [hlt]
        · intro b _ hb; simp [hb.symm]
        · intro hmem; exact (hmem (Finset.mem_range.mpr hlt)).elim
      · simp only [hlt, ↓reduceIte]
        refine Finset.sum_eq_zero fun b hb => ?_
        have hbn : b ≠ n := by
          rw [Finset.mem_range] at hb
          omega
        simp [hbn.symm]
    rw [hvj_coeff]
    by_cases hle : ks j ≤ n
    · have hnotlt : ¬ n < ks j := not_lt.mpr hle
      simp only [hle, hnotlt, ↓reduceIte, zero_add]
      -- LHS = coeff n (Rser j) - ws j * coeff (n - ks j) (Rser j)
      -- RHS = coeff (n - ks j) (Rser (j + 1))
      have hidx : L + prefS (j.val + 1) + (n - ks j) = L + prefS j.val + n := by
        dsimp only [prefS]
        rw [prefS_succ]
        omega
      have hsub : L + prefS j.val + n - ks j = L + prefS j.val + (n - ks j) := by omega
      have hle2 : ks j ≤ L + prefS j.val + n := by omega
      have hPsucc : prefP (j.val + 1) =
          (1 - Polynomial.C (ws j) * Polynomial.X ^ (ks j)) * prefP j.val :=
        prefP_succ ks ws j
      simp only [PowerSeries.coeff_mk]
      change PowerSeries.coeff (L + prefS j.val + n) ((prefP j.val : PowerSeries ℝ) * Aser) -
          ws j * PowerSeries.coeff (L + prefS j.val + (n - ks j))
            ((prefP j.val : PowerSeries ℝ) * Aser) =
        PowerSeries.coeff (L + prefS (j.val + 1) + (n - ks j))
          ((prefP (j.val + 1) : PowerSeries ℝ) * Aser)
      rw [hidx, hPsucc, Polynomial.coe_mul, mul_assoc,
        coeff_one_sub_C_mul_X_pow_mul, hsub]
      simp [hle2]
    · have hlt : n < ks j := Nat.lt_of_not_le hle
      simp only [hle, hlt, ↓reduceIte, sub_zero, add_zero]
      rfl
  · -- Part (1b): base case Rser 0
    intro m
    simp
  · -- Part (2): zero-subtraction identity for v0ser
    intro hL
    have h2N_lt : 2 * N < L := lt_of_le_of_lt (le_max_left _ _) hL
    have hq_lt : q.natDegree - prefS R < L := lt_of_le_of_lt (le_max_right _ _) hL
    have hPR : prefP R = cyclePoly ks ws := by
      simp [prefP, cyclePoly]
    have hSR : prefS R = ∑ j : Fin R, ks j := by
      simp [prefS]
    -- Let β n = coeff n (P * Aser)
    set PA : PowerSeries ℝ := (cyclePoly ks ws : PowerSeries ℝ) * Aser
    have hRserR : ∀ m, PowerSeries.coeff m (Rser R) = PowerSeries.coeff (L + prefS R + m) PA := by
      intro m
      simp [Rser, hPR, PA]
    -- Recurrence for β n when n > max (prefS R + 2 * N) q.natDegree
    have hPA_id :
        ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ) * PA =
          ((cyclePoly ks ws * (1 - d0) - q : Polynomial ℝ) : PowerSeries ℝ) := by
      have h1 :
          ((cyclePoly ks ws : PowerSeries ℝ) * ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ)) -
            Aser * (cyclePoly ks ws : PowerSeries ℝ) * ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ) =
            (q : PowerSeries ℝ) := by
        simpa [sub_mul, one_mul] using hAser_eq
      simp only [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_one] at h1 ⊢
      calc
        (1 - (d0 : PowerSeries ℝ)) * PA
            = Aser * (cyclePoly ks ws : PowerSeries ℝ) * (1 - (d0 : PowerSeries ℝ)) := by
              dsimp only [PA]; ring
        _ = (cyclePoly ks ws : PowerSeries ℝ) * (1 - (d0 : PowerSeries ℝ)) -
              (q : PowerSeries ℝ) := by
              linear_combination -h1
    have hdeg_rhs :
        (cyclePoly ks ws * (1 - d0) - q).natDegree ≤ max (prefS R + 2 * N) q.natDegree := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le_max ?_ le_rfl)
      refine le_trans (Polynomial.natDegree_mul_le) ?_
      rw [hSR]
      exact add_le_add (cyclePoly_natDegree_le ks ws) (one_sub_d0_natDegree_le d0 N hd0_supp)
    have hrec : ∀ m : ℕ,
        PowerSeries.coeff (L + prefS R + m) PA =
          ∑ j ∈ Finset.Icc (N + 1) (2 * N),
            d0.coeff j * PowerSeries.coeff (L + prefS R + m - j) PA := by
      intro m
      have hn_gt : (cyclePoly ks ws * (1 - d0) - q).natDegree < L + prefS R + m := by
        refine lt_of_le_of_lt hdeg_rhs ?_
        rw [max_lt_iff]
        constructor <;> omega
      have hzero :
          PowerSeries.coeff (L + prefS R + m) (((1 - d0 : Polynomial ℝ) : PowerSeries ℝ) * PA) = 0 := by
        rw [hPA_id, Polynomial.coeff_coe]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt hn_gt
      rw [coeff_one_sub_d0_mul d0 N hd0_supp] at hzero
      have hmin : min (L + prefS R + m) (2 * N) = 2 * N := min_eq_right (by omega)
      rw [hmin] at hzero
      linarith
    have hv0_coeff : ∀ m : ℕ,
        PowerSeries.coeff m (((1 - d0 : Polynomial ℝ) : PowerSeries ℝ) * Rser R) =
          (∑ j ∈ Finset.Icc (N + 1) (2 * N),
            d0.coeff j * PowerSeries.coeff (L + prefS R + m - j) PA) -
          (∑ j ∈ Finset.Icc (N + 1) (min m (2 * N)),
            d0.coeff j * PowerSeries.coeff (L + prefS R + m - j) PA) := by
      intro m
      rw [coeff_one_sub_d0_mul d0 N hd0_supp, hRserR, hrec m]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      rw [hRserR]
      have hsub : L + prefS R + (m - j) = L + prefS R + m - j := by omega
      rw [hsub]
    refine ⟨?_, ?_⟩
    · -- m ≥ 2 * N
      intro m hm
      rw [hv0_coeff m, min_eq_right hm, sub_self]
    · -- m < 2 * N
      intro m hm
      rw [hv0_coeff m, min_eq_left (le_of_lt hm)]
      have hsub_sets :
          Finset.Icc (N + 1) (2 * N) =
            Finset.Icc (N + 1) m ∪ Finset.Icc (max (m + 1) (N + 1)) (2 * N) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_union]
        omega
      have hdisj :
          Disjoint (Finset.Icc (N + 1) m) (Finset.Icc (max (m + 1) (N + 1)) (2 * N)) := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        rw [Finset.mem_Icc] at h1 h2
        omega
      rw [hsub_sets, Finset.sum_union hdisj, add_sub_cancel_left]

end BoyleHandelman.Proofs
