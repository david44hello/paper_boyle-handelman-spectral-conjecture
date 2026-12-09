/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import BoyleHandelman.Proofs.AdaptivePeeling
public import BoyleHandelman.Proofs.ExamplesSubdiv
public import BoyleHandelman.Proofs.Positivity
public import BoyleHandelman.Proofs.ZeroSub
import all BoyleHandelman.Defs.Basic
import all BoyleHandelman.Defs.Construction
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace BoyleHandelman.Proofs

open BoyleHandelman

/-! ### Part 1: Exact signature of Proposition 2.6 (`SubdivTheorem`) -/

/-- Exact statement signature of `Paper.proposition_2_6_subdiv` so `SizeBoundCore` / `SizeBound`
build independently and wire into Lane A's `proposition_2_6_subdiv` in one line. -/
abbrev SubdivTheorem : Prop :=
  ∀ (R : Subring ℝ) (q : Polynomial ℝ) (r : ℕ) (L : ℕ), max 2 (q.natDegree + 1) ≤ L →
  ∀ (ks : Fin r → ℕ) (ws : Fin r → ℝ) (dStar : ℕ), 2 ≤ dStar →
    (∀ j : Fin r, 1 ≤ ks j) → (∀ j : Fin r, ks j ≤ dStar) →
    (∀ j : Fin r, RPos R (ws j)) →
    ∀ (a : Polynomial ℝ) (vs : Fin r → Polynomial ℝ) (v0 d0 : Polynomial ℝ),
      a.coeff 0 = 0 → (∀ m : ℕ, L ≤ m → a.coeff m = 0) →
      (∀ m : ℕ, RNonneg R (a.coeff m)) →
      (∀ j : Fin r, ∀ m : ℕ, ks j ≤ m → (vs j).coeff m = 0) →
      (∀ j : Fin r, ∀ m : ℕ, RNonneg R ((vs j).coeff m)) →
      (∀ m : ℕ, dStar ≤ m → v0.coeff m = 0) →
      (∀ m : ℕ, RNonneg R (v0.coeff m)) →
      0 < v0.coeff 0 →
      d0.coeff 0 = 0 → (∀ m : ℕ, dStar < m → d0.coeff m = 0) →
      (∀ m : ℕ, RNonneg R (d0.coeff m)) →
      0 < d0.coeff dStar →
      (∀ g : ℕ, (∀ d : ℕ, 0 < d0.coeff d → g ∣ d) → g ∣ 1) →
      ((max (L - 1) dStar = L - 1 ∧ 0 < a.coeff (L - 1)) ∨
       (max (L - 1) dStar = dStar ∧ 0 < v0.coeff (dStar - 1))) →
      (bidiagIB L ks ws a vs v0 d0).det = q →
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
          ∀ hidx : j.val + 1 < D, A ⟨j.val + 1, hidx⟩ ⟨j.val + 1, hidx⟩ = ws j)

private lemma poly_coe_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) :
    ((∑ i ∈ s, f i : Polynomial ℝ) : PowerSeries ℝ) = ∑ i ∈ s, (f i : PowerSeries ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coe_add, ih]

private lemma finset_prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := h1 a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hgs : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi)) (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hgs hfs (le_trans hfa hga)

/-! ### Part 2: Tight `ω`-bracket `e^{1/(2N)} < ω < e^{1/N}` (Section 4.2) -/

private lemma sum_inv_Icc_le_log_two (N : ℕ) (hN : 1 ≤ N) :
    ∑ m ∈ Finset.Icc (N + 1) (2 * N), (1 : ℝ) / (m : ℝ) ≤ Real.log 2 := by
  have hterm : ∀ m ∈ Finset.Icc (N + 1) (2 * N),
      (1 : ℝ) / (m : ℝ) ≤ Real.log (m : ℝ) - Real.log ((m - 1 : ℕ) : ℝ) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hm1_pos hm_pos)
    rw [Real.log_div hm1_pos.ne' hm_pos.ne'] at hlog
    have hsub : ((m - 1 : ℕ) : ℝ) / (m : ℝ) - 1 = -(1 / (m : ℝ)) := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]; field_simp; ring
    linarith
  have htele : ∑ m ∈ Finset.Icc (N + 1) (2 * N),
      (Real.log (m : ℝ) - Real.log ((m - 1 : ℕ) : ℝ)) =
      Real.log ((2 * N : ℕ) : ℝ) - Real.log (N : ℝ) := by
    have hre : ∑ m ∈ Finset.Icc (N + 1) (2 * N),
        (Real.log (m : ℝ) - Real.log ((m - 1 : ℕ) : ℝ)) =
        ∑ i ∈ Finset.range N, (Real.log (((N + (i + 1) : ℕ) : ℝ)) - Real.log (((N + i : ℕ) : ℝ))) := by
      refine Finset.sum_bij (fun m _ => m - (N + 1)) ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega
      · intro a ha b hb h; rw [Finset.mem_Icc] at ha hb; omega
      · intro i hi; rw [Finset.mem_range] at hi
        exact ⟨N + 1 + i, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro m hm; rw [Finset.mem_Icc] at hm
        have h1 : N + ((m - (N + 1)) + 1) = m := by omega
        have h2 : N + (m - (N + 1)) = m - 1 := by omega
        rw [h1, h2]
    rw [hre, Finset.sum_range_sub (fun i => Real.log (((N + i : ℕ) : ℝ))) N]
    simp [two_mul]
  have hlog2 : Real.log ((2 * N : ℕ) : ℝ) - Real.log (N : ℝ) = Real.log 2 := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hNpos.ne']; ring
  calc
    ∑ m ∈ Finset.Icc (N + 1) (2 * N), (1 : ℝ) / (m : ℝ)
        ≤ ∑ m ∈ Finset.Icc (N + 1) (2 * N), (Real.log (m : ℝ) - Real.log ((m - 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum hterm
    _ = Real.log 2 := by rw [htele, hlog2]

/-- Section 4.2 tight `ω`-bracket: any `dTilde` supported on `[N+1, 2N]` with
`0.396 / m < dTilde m < 0.505 / m` has a root `ω ∈ (e^{1/(2N)}, e^{1/N})` of `∑ dTilde m ω^m = 1`. -/
lemma tight_omega_bracket (N : ℕ) (hN : 14 ≤ N) (dTilde : ℕ → ℝ)
    (hd_lo : ∀ m : ℕ, N + 1 ≤ m → m ≤ 2 * N → (0.396 : ℝ) / (m : ℝ) < dTilde m)
    (hd_hi : ∀ m : ℕ, N + 1 ≤ m → m ≤ 2 * N → dTilde m < (0.505 : ℝ) / (m : ℝ)) :
    ∃ ω : ℝ,
      Real.exp (1 / (2 * (N : ℝ))) < ω ∧
      ω < Real.exp (1 / (N : ℝ)) ∧
      ∑ m ∈ Finset.Icc (N + 1) (2 * N), dTilde m * ω ^ m = 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  let f : ℝ → ℝ := fun t => ∑ m ∈ Finset.Icc (N + 1) (2 * N), dTilde m * t ^ m
  have hf_cont : Continuous f := by
    refine continuous_finsetSum _ fun m _ => continuous_const.mul (continuous_pow m)
  have hne : (Finset.Icc (N + 1) (2 * N)).Nonempty := ⟨N + 1, Finset.mem_Icc.mpr (by omega)⟩
  have hf1_lt : f 1 < 0.36 := by
    have hlt : f 1 < ∑ m ∈ Finset.Icc (N + 1) (2 * N), (0.505 : ℝ) / (m : ℝ) := by
      refine Finset.sum_lt_sum_of_nonempty hne fun m hm => ?_
      rw [Finset.mem_Icc] at hm; simpa using hd_hi m hm.1 hm.2
    have hsum : ∑ m ∈ Finset.Icc (N + 1) (2 * N), (0.505 : ℝ) / (m : ℝ) ≤ 0.505 * Real.log 2 := by
      have : (∑ m ∈ Finset.Icc (N + 1) (2 * N), (0.505 : ℝ) / (m : ℝ)) =
          0.505 * ∑ m ∈ Finset.Icc (N + 1) (2 * N), (1 : ℝ) / (m : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (sum_inv_Icc_le_log_two N (by omega)) (by norm_num)
    linarith [Real.log_two_lt_d9]
  have hf_hi_gt : 1 < f (Real.exp (1 / (N : ℝ))) := by
    have hlt : ∑ m ∈ Finset.Icc (N + 1) (2 * N),
        ((0.396 : ℝ) / (m : ℝ)) * (Real.exp (1 / (N : ℝ))) ^ m < f (Real.exp (1 / (N : ℝ))) := by
      refine Finset.sum_lt_sum_of_nonempty hne fun m hm => ?_
      rw [Finset.mem_Icc] at hm
      exact mul_lt_mul_of_pos_right (hd_lo m hm.1 hm.2) (pow_pos (Real.exp_pos _) m)
    have hge : ∀ m ∈ Finset.Icc (N + 1) (2 * N),
        (0.396 : ℝ) * Real.exp 1 / (N : ℝ) ≤ ((0.396 : ℝ) / (m : ℝ)) * (Real.exp (1 / (N : ℝ))) ^ m := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hexp_pow : (Real.exp (1 / (N : ℝ))) ^ m = Real.exp ((m : ℝ) / (N : ℝ)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hexp_pow]
      -- e^x ≥ e * x for all x ∈ ℝ (since e^{x - 1} ≥ x)
      have he_x : Real.exp 1 * ((m : ℝ) / (N : ℝ)) ≤ Real.exp ((m : ℝ) / (N : ℝ)) := by
        have h1 : (m : ℝ) / (N : ℝ) ≤ Real.exp ((m : ℝ) / (N : ℝ) - 1) := by
          linarith [Real.add_one_le_exp ((m : ℝ) / (N : ℝ) - 1)]
        have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos 1).le
        rw [← Real.exp_add] at h2
        simpa [add_sub_cancel] using h2
      have hmul := mul_le_mul_of_nonneg_left he_x (show (0 : ℝ) ≤ 0.396 / (m : ℝ) by positivity)
      have hLHS : (0.396 : ℝ) / (m : ℝ) * (Real.exp 1 * ((m : ℝ) / (N : ℝ))) =
          0.396 * Real.exp 1 / (N : ℝ) := by field_simp
      linarith
    have hcard : (Finset.Icc (N + 1) (2 * N)).card = N := by simp; omega
    have hsum_ge : 0.396 * Real.exp 1 ≤
        ∑ m ∈ Finset.Icc (N + 1) (2 * N), ((0.396 : ℝ) / (m : ℝ)) * (Real.exp (1 / (N : ℝ))) ^ m := by
      calc
        0.396 * Real.exp 1 = (N : ℝ) * (0.396 * Real.exp 1 / (N : ℝ)) := by field_simp
        _ = ∑ _m ∈ Finset.Icc (N + 1) (2 * N), (0.396 * Real.exp 1 / (N : ℝ)) := by
            simp [hcard]
        _ ≤ _ := Finset.sum_le_sum hge
    linarith [Real.exp_one_gt_d9]
  have h1_le_exp : (1 : ℝ) ≤ Real.exp (1 / (N : ℝ)) := by
    linarith [Real.add_one_le_exp (1 / (N : ℝ)), show (0 : ℝ) < 1 / (N : ℝ) by positivity]
  have hmem : (1 : ℝ) ∈ Set.Icc (f 1) (f (Real.exp (1 / (N : ℝ)))) := ⟨by linarith, hf_hi_gt.le⟩
  obtain ⟨ω, ⟨hω_ge1, hω_le_exp⟩, hfω⟩ := intermediate_value_Icc h1_le_exp hf_cont.continuousOn hmem
  have hω_lt_exp : ω < Real.exp (1 / (N : ℝ)) := by
    rcases eq_or_lt_of_le hω_le_exp with rfl | hlt
    · linarith
    · exact hlt
  have hω_gt_lo : Real.exp (1 / (2 * (N : ℝ))) < ω := by
    have hle_top : f ω ≤ ω ^ (2 * N) * f 1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m hm => ?_
      rw [Finset.mem_Icc] at hm
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hdpos : 0 < dTilde m := lt_trans (by positivity) (hd_lo m hm.1 hm.2)
      have hpow : ω ^ m ≤ ω ^ (2 * N) := pow_le_pow_right₀ hω_ge1 hm.2
      rw [one_pow, mul_one]
      nlinarith
    have hpow_gt : Real.exp 1 < ω ^ (2 * N) := by
      have hf1_pos : 0 < f 1 :=
        Finset.sum_pos (fun m hm => by
          rw [Finset.mem_Icc] at hm
          have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
          have := hd_lo m hm.1 hm.2; simp; linarith [show (0 : ℝ) < 0.396 / (m : ℝ) by positivity]) hne
      have : 1 < ω ^ (2 * N) * 0.36 := by nlinarith [pow_pos (by linarith : 0 < ω) (2 * N)]
      linarith [Real.exp_one_lt_d9]
    have hpow_eq : (Real.exp (1 / (2 * (N : ℝ)))) ^ (2 * N) = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp
    by_contra hle
    push Not at hle
    have := pow_le_pow_left₀ (by linarith : 0 ≤ ω) hle (2 * N)
    rw [hpow_eq] at this
    linarith
  exact ⟨ω, hω_gt_lo, hω_lt_exp, hfω⟩

/-! ### Part 3: Renewal convolution identity & `C_main` evaluation identity -/

/-- Unique renewal convolution representation: if `y m = 0` for `m ≤ N` and
`y m = c m + ∑_{j=N+1}^{min(m, 2N)} p j * y (m - j)` for `m ≥ N + 1`, then
`y m = ∑_{j=N+1}^m c j * u (m - j)`. -/
lemma renewal_convolution_eq (N : ℕ) (p c y : ℕ → ℝ)
    (hy_van : ∀ m : ℕ, m ≤ N → y m = 0)
    (hy_rec : ∀ m : ℕ, N + 1 ≤ m →
      y m = c m + ∑ j ∈ Finset.Icc (N + 1) (min m (2 * N)), p j * y (m - j)) :
    ∀ m : ℕ, y m = ∑ j ∈ Finset.Icc (N + 1) m, c j * renewalSeq N p (m - j) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m ≤ N
    · rw [hy_van m hm]
      have hemp : Finset.Icc (N + 1) m = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp, Finset.sum_empty]
    · have hm1 : N + 1 ≤ m := by omega
      rw [hy_rec m hm1]
      -- Split j = m from the RHS sum
      have hsplit : ∑ j ∈ Finset.Icc (N + 1) m, c j * renewalSeq N p (m - j) =
          c m + ∑ j ∈ Finset.Icc (N + 1) (m - 1), c j * renewalSeq N p (m - j) := by
        have hIcc : Finset.Icc (N + 1) m = insert m (Finset.Icc (N + 1) (m - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : m ∉ Finset.Icc (N + 1) (m - 1) := by simp; omega
        rw [hIcc, Finset.sum_insert hnot, Nat.sub_self, renewalSeq_zero, mul_one]
      rw [hsplit]
      congr 1
      -- On the LHS, substitute IH for y (m - i)
      have hLHS : ∑ i ∈ Finset.Icc (N + 1) (min m (2 * N)), p i * y (m - i) =
          ∑ i ∈ Finset.Icc (N + 1) (min m (2 * N)),
            ∑ j ∈ Finset.Icc (N + 1) (m - i), p i * (c j * renewalSeq N p (m - i - j)) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_Icc] at hi
        rw [ih (m - i) (by omega), Finset.mul_sum]
      -- On the RHS, unfold renewalSeq N p (m - j) for j ≤ m - 1 (so m - j ≥ 1!)
      have hRHS : ∑ j ∈ Finset.Icc (N + 1) (m - 1), c j * renewalSeq N p (m - j) =
          ∑ j ∈ Finset.Icc (N + 1) (m - 1),
            ∑ i ∈ Finset.Icc (N + 1) (min (m - j) (2 * N)), c j * (p i * renewalSeq N p (m - j - i)) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_Icc] at hj
        have hpos : 1 ≤ m - j := by omega
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m - j ≠ 0)
        rw [hk, renewalSeq_succ, Finset.mul_sum]
      rw [hLHS, hRHS]
      -- Swap order of summation via Finset.sum_comm on the common box!
      have hL2 : ∑ i ∈ Finset.Icc (N + 1) (min m (2 * N)),
            ∑ j ∈ Finset.Icc (N + 1) (m - i), p i * (c j * renewalSeq N p (m - i - j)) =
          ∑ i ∈ Finset.Icc (N + 1) (min m (2 * N)),
            ∑ j ∈ Finset.Icc (N + 1) (m - 1),
              if j ≤ m - i then p i * (c j * renewalSeq N p (m - i - j)) else 0 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_Icc] at hi
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext j; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
      have hR2 : ∑ j ∈ Finset.Icc (N + 1) (m - 1),
            ∑ i ∈ Finset.Icc (N + 1) (min (m - j) (2 * N)), c j * (p i * renewalSeq N p (m - j - i)) =
          ∑ j ∈ Finset.Icc (N + 1) (m - 1),
            ∑ i ∈ Finset.Icc (N + 1) (min m (2 * N)),
              if i ≤ m - j then c j * (p i * renewalSeq N p (m - j - i)) else 0 := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_Icc] at hj
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext i; simp only [Finset.mem_Icc, Finset.mem_filter, le_min_iff]; omega
      rw [hL2, hR2, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_Icc] at hj hi
      by_cases hcond : j ≤ m - i
      · have hcond' : i ≤ m - j := by omega
        have hsub : m - i - j = m - j - i := by omega
        simp only [hcond, hcond', ↓reduceIte, hsub]; ring
      · have hcond' : ¬ i ≤ m - j := by omega
        simp [hcond, hcond']

/-- Evaluating a finite polynomial times an absolutely summable formal power series at `ω`. -/
lemma tsum_mul_poly_eval (F : PowerSeries ℝ) (P : Polynomial ℝ) (ω : ℝ)
    (hF : Summable (fun n : ℕ => |PowerSeries.coeff n F| * |ω| ^ n)) :
    Summable (fun n : ℕ => PowerSeries.coeff n (F * (P : PowerSeries ℝ)) * ω ^ n) ∧
    (∑' n : ℕ, PowerSeries.coeff n (F * (P : PowerSeries ℝ)) * ω ^ n) =
      (∑' n : ℕ, PowerSeries.coeff n F * ω ^ n) * P.eval ω := by
  have hF_sum : Summable (fun n : ℕ => PowerSeries.coeff n F * ω ^ n) := by
    refine Summable.of_norm ?_
    simpa [Real.norm_eq_abs, abs_mul, abs_pow] using hF
  have hterm : ∀ k : ℕ,
      Summable (fun n : ℕ => PowerSeries.coeff n (F * ((Polynomial.C (P.coeff k) * Polynomial.X ^ k : Polynomial ℝ) : PowerSeries ℝ)) * ω ^ n) ∧
      (∑' n : ℕ, PowerSeries.coeff n (F * ((Polynomial.C (P.coeff k) * Polynomial.X ^ k : Polynomial ℝ) : PowerSeries ℝ)) * ω ^ n) =
        (∑' n : ℕ, PowerSeries.coeff n F * ω ^ n) * (P.coeff k * ω ^ k) := by
    intro k
    have hcoeff : ∀ n : ℕ,
        PowerSeries.coeff n (F * ((Polynomial.C (P.coeff k) * Polynomial.X ^ k : Polynomial ℝ) : PowerSeries ℝ)) * ω ^ n =
          if k ≤ n then (P.coeff k * ω ^ k) * (PowerSeries.coeff (n - k) F * ω ^ (n - k)) else 0 := by
      intro n
      have hmul : ((Polynomial.C (P.coeff k) * Polynomial.X ^ k : Polynomial ℝ) : PowerSeries ℝ) =
          PowerSeries.C (P.coeff k) * PowerSeries.X ^ k := by simp
      rw [hmul, ← mul_assoc, mul_comm F, mul_assoc, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_mul_X_pow']
      by_cases hkn : k ≤ n
      · simp only [hkn, ↓reduceIte]
        have hexp : ω ^ n = ω ^ k * ω ^ (n - k) := by rw [← pow_add, Nat.add_sub_of_le hkn]
        rw [hexp]; ring
      · simp [hkn]
    simp_rw [hcoeff]
    have hshift_sum : Summable (fun n : ℕ =>
        if k ≤ n then (P.coeff k * ω ^ k) * (PowerSeries.coeff (n - k) F * ω ^ (n - k)) else 0) := by
      rw [← summable_nat_add_iff k]
      have heq : (fun n : ℕ => if k ≤ n + k then (P.coeff k * ω ^ k) * (PowerSeries.coeff (n + k - k) F * ω ^ (n + k - k)) else 0) =
          fun n => (P.coeff k * ω ^ k) * (PowerSeries.coeff n F * ω ^ n) := by
        ext n; simp
      rw [heq]; exact hF_sum.mul_left _
    refine ⟨hshift_sum, ?_⟩
    rw [← hshift_sum.sum_add_tsum_nat_add k]
    have hhead : ∑ i ∈ Finset.range k,
        (if k ≤ i then (P.coeff k * ω ^ k) * (PowerSeries.coeff (i - k) F * ω ^ (i - k)) else 0) = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [Finset.mem_range] at hi; simp [show ¬ k ≤ i by omega]
    rw [hhead, zero_add]
    have htail : (fun n : ℕ => if k ≤ n + k then (P.coeff k * ω ^ k) * (PowerSeries.coeff (n + k - k) F * ω ^ (n + k - k)) else 0) =
        fun n => (P.coeff k * ω ^ k) * (PowerSeries.coeff n F * ω ^ n) := by
      ext n; simp
    rw [htail, tsum_mul_left]; ring
  have hP_eq : (P : PowerSeries ℝ) =
      ∑ k ∈ Finset.range (P.natDegree + 1), ((Polynomial.C (P.coeff k) * Polynomial.X ^ k : Polynomial ℝ) : PowerSeries ℝ) := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow P]
    exact poly_coe_sum _ _
  have hfun_eq : (fun n : ℕ => PowerSeries.coeff n (F * (P : PowerSeries ℝ)) * ω ^ n) =
      fun n => ∑ k ∈ Finset.range (P.natDegree + 1),
        PowerSeries.coeff n (F * ((Polynomial.C (P.coeff k) * Polynomial.X ^ k : Polynomial ℝ) : PowerSeries ℝ)) * ω ^ n := by
    ext n; rw [hP_eq, Finset.mul_sum, map_sum, Finset.sum_mul]
  rw [hfun_eq]
  refine ⟨summable_sum fun k _ => (hterm k).1, ?_⟩
  rw [Summable.tsum_finsetSum (fun k _ => (hterm k).1)]
  simp_rw [(hterm _).2]
  rw [← Finset.mul_sum]
  congr 1
  rw [Polynomial.eval_eq_sum_range]

/-- Exact `C_main` evaluation identity:
`EX⁻¹ * ∑'_{j ≥ N+1} (bFull j - dTilde j) ω^j = -(qR.eval μ⁻¹) / ((cyclePoly ks ws).eval μ⁻¹ * EX)`. -/
lemma cmain_eval_identity (N : ℕ) (hN : 1 ≤ N)
    (lam₁ r₀ ω EX : ℝ) (_hlam₁_pos : 0 < lam₁) (_hr₀_pos : 0 < r₀)
    (hω_pos : 0 < ω) (hω_lt : ω < r₀⁻¹) (hEX_pos : 0 < EX)
    (r : ℕ) (ks : Fin r → ℕ) (ws : Fin r → ℝ)
    (qR : Polynomial ℝ) (F₀ H : PowerSeries ℝ)
    (hF₀_mul : F₀ * (cyclePoly ks ws : PowerSeries ℝ) = (qR : PowerSeries ℝ))
    (hF₀_0 : PowerSeries.coeff 0 F₀ = 1)
    (hF₀_van : ∀ n : ℕ, 1 ≤ n → n ≤ N → PowerSeries.coeff n F₀ = 0)
    (hF₀_fac : scaleSeries lam₁⁻¹ F₀ = dickmanPhi N * (1 + H))
    (hDick_sum : Summable (fun m : ℕ => dickmanB N m * ω ^ m))
    (hH_sum : Summable (fun s : ℕ => |PowerSeries.coeff s H| * r₀⁻¹ ^ s))
    (dTilde : ℕ → ℝ)
    (hd_supp : ∀ j : ℕ, j < N + 1 ∨ 2 * N < j → dTilde j = 0)
    (hd_one : ∑ j ∈ Finset.Icc (N + 1) (2 * N), dTilde j * ω ^ j = 1)
    (hP_pos : 0 < (cyclePoly ks ws).eval (ω / lam₁)) :
    let bFull : ℕ → ℝ := fun j => -PowerSeries.coeff j (dickmanPhi N * (1 + H))
    EX⁻¹ * (∑' j : ℕ, if N + 1 ≤ j then (bFull j - dTilde j) * ω ^ j else 0) =
      -(qR.eval (ω / lam₁)) / ((cyclePoly ks ws).eval (ω / lam₁) * EX) := by
  dsimp only
  set Ftilde : PowerSeries ℝ := scaleSeries lam₁⁻¹ F₀
  have hFtilde_abs : Summable (fun n : ℕ => |PowerSeries.coeff n Ftilde| * |ω| ^ n) := by
    rw [abs_of_pos hω_pos, hF₀_fac]
    have hPhi_abs : Summable (fun n : ℕ => |PowerSeries.coeff n (dickmanPhi N)| * ω ^ n) := by
      have hterm : ∀ n : ℕ, |PowerSeries.coeff n (dickmanPhi N)| * ω ^ n =
          (if n = 0 then 1 else dickmanB N n * ω ^ n) := by
        intro n
        rcases n with _ | n
        · simp [dickmanPhi_coeff_zero]
        · by_cases hle : N + 1 ≤ n + 1
          · have hB : PowerSeries.coeff (n + 1) (dickmanPhi N) = -dickmanB N (n + 1) := by
              unfold dickmanB; simp [hle]
            have hnn : 0 ≤ dickmanB N (n + 1) := by
              rw [dickmanB_eq_gamma_div N hN (n + 1) hle]
              exact div_nonneg (dickmanGamma_pos N hN _).le (by positivity)
            simp [hB, abs_of_nonneg hnn]
          · have h0 := (lemma_2_3_dickman_proved N hN).1.2.2.2.1 (n + 1) (by omega) (by omega)
            have hB0 : dickmanB N (n + 1) = 0 := by unfold dickmanB; simp [hle]
            simp [h0, hB0]
      have h0_sum : Summable (fun n : ℕ => if n = 0 then (1 : ℝ) else 0) :=
        summable_of_ne_finset_zero (s := {0}) (fun n hn => by
          have hn0 : n ≠ 0 := fun h => hn (Finset.mem_singleton.mpr h)
          simp [hn0])
      refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (h0_sum.add hDick_sum)
      rw [hterm n]
      split_ifs with h0
      · subst h0; simp [dickmanB]
      · simp
    have hH_ω : Summable (fun s : ℕ => |PowerSeries.coeff s H| * ω ^ s) :=
      Summable.of_nonneg_of_le (fun s => by positivity)
        (fun s => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hω_pos.le hω_lt.le s) (abs_nonneg _)) hH_sum
    have h1H : Summable (fun s : ℕ => |PowerSeries.coeff s (1 + H)| * ω ^ s) := by
      have h1 : Summable (fun s : ℕ => |PowerSeries.coeff s (1 : PowerSeries ℝ)| * ω ^ s) :=
        summable_of_ne_finset_zero (s := {0}) (fun s hs => by
          have hs0 : s ≠ 0 := fun h => hs (Finset.mem_singleton.mpr h)
          simp [hs0])
      exact Summable.of_nonneg_of_le (fun s => by positivity)
        (fun s => by rw [map_add, ← add_mul]; exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity))
        (h1.add hH_ω)
    have hPhi_ω' : Summable (fun s : ℕ => |PowerSeries.coeff s (dickmanPhi N)| * (ω⁻¹)⁻¹ ^ s) := by
      simpa [inv_inv] using hPhi_abs
    have h1H' : Summable (fun s : ℕ => |PowerSeries.coeff s (1 + H)| * (ω⁻¹)⁻¹ ^ s) := by
      simpa [inv_inv] using h1H
    have hmul_sum := weightedL1Norm_mul_le (f := dickmanPhi N) (g := 1 + H) (θ := ω⁻¹)
      (inv_pos.mpr hω_pos) hPhi_ω' h1H'
    simpa [inv_inv] using hmul_sum.1
  -- Evaluate ∑' n, coeff n Ftilde * ω^n via Ftilde * scalePoly P = scalePoly qR
  let Ptilde : Polynomial ℝ := (cyclePoly ks ws).comp (Polynomial.C lam₁⁻¹ * Polynomial.X)
  let qtilde : Polynomial ℝ := qR.comp (Polynomial.C lam₁⁻¹ * Polynomial.X)
  have hmul_tilde : Ftilde * (Ptilde : PowerSeries ℝ) = (qtilde : PowerSeries ℝ) := by
    have hP_c : ∀ n, Ptilde.coeff n = (cyclePoly ks ws).coeff n * lam₁⁻¹ ^ n := by
      intro n
      have h1 : Ptilde = ∑ k ∈ Finset.range ((cyclePoly ks ws).natDegree + 1),
          Polynomial.C ((cyclePoly ks ws).coeff k * lam₁⁻¹ ^ k) * Polynomial.X ^ k := by
        dsimp only [Ptilde]
        conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow (cyclePoly ks ws)]
        rw [Polynomial.sum_comp]
        refine Finset.sum_congr rfl fun k _ => by
          rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
            mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← map_mul]
      rw [h1, Polynomial.finsetSum_coeff]
      by_cases hn : n < (cyclePoly ks ws).natDegree + 1
      · rw [Finset.sum_eq_single n]
        · simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte]
        · intro k _ hkn; simp only [Polynomial.coeff_C_mul_X_pow, hkn.symm, ↓reduceIte]
        · intro h; exact (h (Finset.mem_range.mpr hn)).elim
      · have h0 : (cyclePoly ks ws).coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [h0, zero_mul]
        exact Finset.sum_eq_zero fun k hk => by
          rw [Finset.mem_range] at hk; simp only [Polynomial.coeff_C_mul_X_pow, show n ≠ k by omega, ↓reduceIte]
    have hq_c : ∀ n, qtilde.coeff n = qR.coeff n * lam₁⁻¹ ^ n := by
      intro n
      have h1 : qtilde = ∑ k ∈ Finset.range (qR.natDegree + 1),
          Polynomial.C (qR.coeff k * lam₁⁻¹ ^ k) * Polynomial.X ^ k := by
        dsimp only [qtilde]
        conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow qR]
        rw [Polynomial.sum_comp]
        refine Finset.sum_congr rfl fun k _ => by
          rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
            mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← map_mul]
      rw [h1, Polynomial.finsetSum_coeff]
      by_cases hn : n < qR.natDegree + 1
      · rw [Finset.sum_eq_single n]
        · simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte]
        · intro k _ hkn; simp only [Polynomial.coeff_C_mul_X_pow, hkn.symm, ↓reduceIte]
        · intro h; exact (h (Finset.mem_range.mpr hn)).elim
      · have h0 : qR.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [h0, zero_mul]
        exact Finset.sum_eq_zero fun k hk => by
          rw [Finset.mem_range] at hk; simp only [Polynomial.coeff_C_mul_X_pow, show n ≠ k by omega, ↓reduceIte]
    ext n
    rw [PowerSeries.coeff_mul, Polynomial.coeff_coe, hq_c n]
    have hn := congrArg (fun p => PowerSeries.coeff n p * lam₁⁻¹ ^ n) hF₀_mul
    rw [PowerSeries.coeff_mul, Finset.sum_mul, Polynomial.coeff_coe] at hn
    rw [← hn]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    simp only [Ftilde, scaleSeries, PowerSeries.coeff_mk, Polynomial.coeff_coe, hP_c]
    rw [← hp, pow_add]; ring
  have hprod_eval := (tsum_mul_poly_eval Ftilde Ptilde ω hFtilde_abs).2
  rw [hmul_tilde] at hprod_eval
  have hqtilde_sum : (∑' n : ℕ, PowerSeries.coeff n (qtilde : PowerSeries ℝ) * ω ^ n) = qtilde.eval ω := by
    rw [tsum_eq_sum (s := Finset.range (qtilde.natDegree + 1)) (fun n hn => by
      rw [Finset.mem_range] at hn
      rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul])]
    simp only [Polynomial.coeff_coe]
    exact (Polynomial.eval_eq_sum_range ω).symm
  rw [hqtilde_sum] at hprod_eval
  have hP_eval : Ptilde.eval ω = (cyclePoly ks ws).eval (ω / lam₁) := by
    simp [Ptilde, Polynomial.eval_comp, div_eq_inv_mul]
  have hq_eval : qtilde.eval ω = qR.eval (ω / lam₁) := by
    simp [qtilde, Polynomial.eval_comp, div_eq_inv_mul]
  rw [hP_eval, hq_eval] at hprod_eval
  -- Now relate ∑' j, (if N+1 ≤ j then (bFull j - dTilde j) * ω^j else 0) to -(∑' n, coeff n Ftilde * ω^n)
  have hF_sum : Summable (fun n : ℕ => PowerSeries.coeff n Ftilde * ω ^ n) :=
    Summable.of_norm (by simpa [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hω_pos] using hFtilde_abs)
  have hF_tail : (∑' n : ℕ, PowerSeries.coeff n Ftilde * ω ^ n) =
      1 + ∑' j : ℕ, (if N + 1 ≤ j then PowerSeries.coeff j Ftilde * ω ^ j else 0) := by
    have hsplit : (fun n : ℕ => PowerSeries.coeff n Ftilde * ω ^ n) =
        fun n => (if n = 0 then 1 else 0) + (if N + 1 ≤ n then PowerSeries.coeff n Ftilde * ω ^ n else 0) := by
      ext n
      rcases n with _ | n
      · simp [Ftilde, scaleSeries, hF₀_0]
      · by_cases hn : N + 1 ≤ n + 1
        · simp [hn]
        · simp [hn, Ftilde, scaleSeries, hF₀_van (n + 1) (by omega) (by omega)]
    have h1_sum : Summable (fun n : ℕ => if n = 0 then (1 : ℝ) else 0) :=
      summable_of_ne_finset_zero (s := {0}) (fun n hn => by
        have hn0 : n ≠ 0 := fun h => hn (Finset.mem_singleton.mpr h)
        simp [hn0])
    have h2_sum : Summable (fun n : ℕ => if N + 1 ≤ n then PowerSeries.coeff n Ftilde * ω ^ n else 0) := by
      have : (fun n : ℕ => if N + 1 ≤ n then PowerSeries.coeff n Ftilde * ω ^ n else 0) =
          fun n => PowerSeries.coeff n Ftilde * ω ^ n - (if n = 0 then 1 else 0) := by
        ext n; linarith [congrFun hsplit n]
      rw [this]; exact hF_sum.sub h1_sum
    rw [hsplit, h1_sum.tsum_add h2_sum, tsum_ite_eq]
  have hd_tsum : (∑' j : ℕ, if N + 1 ≤ j then dTilde j * ω ^ j else 0) = 1 := by
    rw [tsum_eq_sum (s := Finset.Icc (N + 1) (2 * N)) (fun j hj => by
      rw [Finset.mem_Icc] at hj
      split_ifs with h1
      · rw [hd_supp j (Or.inr (by omega)), zero_mul]
      · rfl)]
    rw [← hd_one]
    refine Finset.sum_congr rfl fun j hj => by rw [Finset.mem_Icc] at hj; simp [hj.1]
  have hd_sum : Summable (fun j : ℕ => if N + 1 ≤ j then dTilde j * ω ^ j else 0) :=
    summable_of_ne_finset_zero (s := Finset.Icc (N + 1) (2 * N)) (fun j hj => by
      rw [Finset.mem_Icc] at hj
      split_ifs with h1
      · rw [hd_supp j (Or.inr (by omega)), zero_mul]
      · rfl)
  have hb_sum : Summable (fun j : ℕ => if N + 1 ≤ j then (-PowerSeries.coeff j Ftilde) * ω ^ j else 0) := by
    have h2_sum : Summable (fun j : ℕ => if N + 1 ≤ j then PowerSeries.coeff j Ftilde * ω ^ j else 0) := by
      refine Summable.of_norm ?_
      refine Summable.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => ?_)
        (by simpa [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hω_pos] using hFtilde_abs)
      split_ifs
      · simp [Real.norm_eq_abs, abs_of_pos hω_pos]
      · simp; positivity
    have heq : (fun j : ℕ => if N + 1 ≤ j then (-PowerSeries.coeff j Ftilde) * ω ^ j else 0) =
        fun j => -(if N + 1 ≤ j then PowerSeries.coeff j Ftilde * ω ^ j else 0) := by
      ext j; split_ifs <;> ring
    rw [heq]; exact h2_sum.neg
  have hsub_eq : (∑' j : ℕ, if N + 1 ≤ j then (-PowerSeries.coeff j (dickmanPhi N * (1 + H)) - dTilde j) * ω ^ j else 0) =
      -(∑' n : ℕ, PowerSeries.coeff n Ftilde * ω ^ n) := by
    rw [← hF₀_fac]
    have hsp : (fun j : ℕ => if N + 1 ≤ j then (-PowerSeries.coeff j Ftilde - dTilde j) * ω ^ j else 0) =
        fun j => (if N + 1 ≤ j then (-PowerSeries.coeff j Ftilde) * ω ^ j else 0) -
          (if N + 1 ≤ j then dTilde j * ω ^ j else 0) := by
      ext j; split_ifs <;> ring
    rw [hsp, hb_sum.tsum_sub hd_sum, hd_tsum]
    have hneg : (∑' j : ℕ, if N + 1 ≤ j then (-PowerSeries.coeff j Ftilde) * ω ^ j else 0) =
        -(∑' j : ℕ, if N + 1 ≤ j then PowerSeries.coeff j Ftilde * ω ^ j else 0) := by
      rw [← tsum_neg]
      congr 1; ext j; split_ifs <;> ring
    rw [hneg]; linarith [hF_tail]
  rw [hsub_eq]
  have hS_eq : (∑' n : ℕ, PowerSeries.coeff n Ftilde * ω ^ n) =
      qR.eval (ω / lam₁) / (cyclePoly ks ws).eval (ω / lam₁) := by
    rw [eq_div_iff hP_pos.ne']
    exact hprod_eval.symm
  rw [hS_eq]
  field_simp [hP_pos.ne', hEX_pos.ne']

/-! ### Part 4: Determinant identity `(bidiagIB ...).det = qR` from Lemma 4.1 -/

/-- Combines `bidiagIB_det_eq` with Lemma 4.1's zero-subtraction identities to prove
`(bidiagIB L ks ws a vs v0 d0).det = qR`. -/
lemma bidiag_det_from_zerosub (qR : Polynomial ℝ) (N R L : ℕ) (hN : 1 ≤ N)
    (ks : Fin R → ℕ) (ws : Fin R → ℝ)
    (d0 : Polynomial ℝ)
    (hd0_supp : ∀ j : ℕ, j < N + 1 ∨ 2 * N < j → d0.coeff j = 0)
    (Aser : PowerSeries ℝ)
    (hAser_0 : PowerSeries.coeff 0 Aser = 0)
    (hAser_eq : (1 - Aser) * (cyclePoly ks ws : PowerSeries ℝ) *
      ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ) = (qR : PowerSeries ℝ))
    (hL : max (2 * N) (qR.natDegree - ∑ j : Fin R, ks j) < L) :
    let prefS : (r : ℕ) → ℕ := fun r => ∑ j : Fin R, if j.val < r then ks j else 0
    let Rser : ℕ → PowerSeries ℝ := fun r =>
      PowerSeries.mk fun m =>
        PowerSeries.coeff (L + prefS r + m)
          ((∏ j : Fin R, if j.val < r then
              (1 - Polynomial.C (ws j) * Polynomial.X ^ (ks j)) else 1 : Polynomial ℝ) * Aser)
    let a : Polynomial ℝ := ∑ n ∈ Finset.Icc 1 (L - 1),
      Polynomial.C (PowerSeries.coeff n Aser) * Polynomial.X ^ n
    let vs : Fin R → Polynomial ℝ := fun j =>
      ∑ m ∈ Finset.range (ks j), Polynomial.C (PowerSeries.coeff m (Rser j.val)) * Polynomial.X ^ m
    let v0 : Polynomial ℝ :=
      ∑ m ∈ Finset.range (2 * N),
        Polynomial.C (PowerSeries.coeff m (((1 - d0 : Polynomial ℝ) : PowerSeries ℝ) * Rser R)) * Polynomial.X ^ m
    (bidiagIB L ks ws a vs v0 d0).det = qR := by
  dsimp only
  have hL1 : 1 ≤ L := by omega
  obtain ⟨hpeel, hR0, htail⟩ := lemma_4_1_zerosub_proved qR N R L hN ks ws d0 hd0_supp Aser hAser_0 hAser_eq
  have hprefR_init : (fun r => ∑ j : Fin R, if j.val < r then ks j else 0) R = ∑ j : Fin R, ks j :=
    Finset.sum_congr rfl fun j _ => by simp [j.isLt]
  obtain ⟨hv0_van, _⟩ := htail (by rwa [hprefR_init])
  set prefS : ℕ → ℕ := fun r => ∑ j : Fin R, if j.val < r then ks j else 0
  set Rser : ℕ → PowerSeries ℝ := fun r =>
    PowerSeries.mk fun m =>
      PowerSeries.coeff (L + prefS r + m)
        ((∏ j : Fin R, if j.val < r then
            (1 - Polynomial.C (ws j) * Polynomial.X ^ (ks j)) else 1 : Polynomial ℝ) * Aser)
  set a : Polynomial ℝ := ∑ n ∈ Finset.Icc 1 (L - 1),
    Polynomial.C (PowerSeries.coeff n Aser) * Polynomial.X ^ n
  set vs : Fin R → Polynomial ℝ := fun j =>
    ∑ m ∈ Finset.range (ks j), Polynomial.C (PowerSeries.coeff m (Rser j.val)) * Polynomial.X ^ m
  set v0 : Polynomial ℝ :=
    ∑ m ∈ Finset.range (2 * N),
      Polynomial.C (PowerSeries.coeff m (((1 - d0 : Polynomial ℝ) : PowerSeries ℝ) * Rser R)) * Polynomial.X ^ m
  -- 1. Aser = a + X^L * Rser 0
  have hAser_split : Aser = (a : PowerSeries ℝ) + PowerSeries.X ^ L * Rser 0 := by
    ext m
    rw [map_add, Polynomial.coeff_coe, PowerSeries.coeff_X_pow_mul']
    have ha_c : a.coeff m = if 1 ≤ m ∧ m ≤ L - 1 then PowerSeries.coeff m Aser else 0 := by
      simp only [a, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      by_cases hm : m ∈ Finset.Icc 1 (L - 1)
      · rw [Finset.sum_eq_single m]
        · rw [Finset.mem_Icc] at hm; simp [hm]
        · intro n _ hnm; simp [hnm.symm]
        · intro h; exact (h hm).elim
      · rw [Finset.mem_Icc] at hm
        simp only [hm, ↓reduceIte]
        exact Finset.sum_eq_zero fun n hn => by
          rw [Finset.mem_Icc] at hn; simp [show m ≠ n by intro h; subst h; exact hm hn]
    rw [ha_c]
    rcases m with _ | m
    · simp [hAser_0, show ¬ L ≤ 0 by omega]
    · by_cases hLm : L ≤ m + 1
      · have hnot : ¬ (1 ≤ m + 1 ∧ m + 1 ≤ L - 1) := by omega
        simp only [hnot, hLm, ↓reduceIte, zero_add]
        rw [hR0 (m + 1 - L), Nat.add_sub_of_le hLm]
      · have hin : 1 ≤ m + 1 ∧ m + 1 ≤ L - 1 := by omega
        simp [hin, hLm]
  -- 2. (1 - d0) * Rser R = v0 as PowerSeries
  have hv0_eq : ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ) * Rser R = (v0 : PowerSeries ℝ) := by
    ext m
    rw [Polynomial.coeff_coe]
    simp only [v0, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    by_cases hm : m < 2 * N
    · rw [Finset.sum_eq_single m]
      · simp
      · intro n _ hnm; simp [hnm.symm]
      · intro h; exact (h (Finset.mem_range.mpr hm)).elim
    · rw [hv0_van m (by omega)]
      symm
      exact Finset.sum_eq_zero fun n hn => by
        rw [Finset.mem_range] at hn; simp [show m ≠ n by omega]
  -- 3. Telescoping sum for r = 0..R:
  --    (cyclePoly ks ws) * Rser 0 = ∑_{j : Fin R} X^{prefS j} * vs j * P_{>j} + X^{prefS R} * Rser R
  have htele : ∀ r : ℕ, r ≤ R →
      ((∏ i : Fin R, if r ≤ i.val then (1 - Polynomial.C (ws i) * Polynomial.X ^ (ks i)) else 1 : Polynomial ℝ) : PowerSeries ℝ) *
        (PowerSeries.X ^ (prefS r) * Rser r) =
      (∑ j : Fin R, if r ≤ j.val then
          PowerSeries.X ^ (prefS j.val) * (vs j : PowerSeries ℝ) *
            ((∏ i : Fin R, if j.val < i.val then (1 - Polynomial.C (ws i) * Polynomial.X ^ (ks i)) else 1 : Polynomial ℝ) : PowerSeries ℝ)
        else 0) + PowerSeries.X ^ (prefS R) * Rser R := by
    intro r hr
    -- Induction on d = R - r
    suffices ∀ d : ℕ, ∀ r : ℕ, r + d = R →
        ((∏ i : Fin R, if r ≤ i.val then (1 - Polynomial.C (ws i) * Polynomial.X ^ (ks i)) else 1 : Polynomial ℝ) : PowerSeries ℝ) *
          (PowerSeries.X ^ (prefS r) * Rser r) =
        (∑ j : Fin R, if r ≤ j.val then
            PowerSeries.X ^ (prefS j.val) * (vs j : PowerSeries ℝ) *
              ((∏ i : Fin R, if j.val < i.val then (1 - Polynomial.C (ws i) * Polynomial.X ^ (ks i)) else 1 : Polynomial ℝ) : PowerSeries ℝ)
          else 0) + PowerSeries.X ^ (prefS R) * Rser R by
      exact this (R - r) r (Nat.add_sub_of_le hr)
    intro d
    induction d with
    | zero =>
      intro r hrR
      have hr_eq : r = R := by omega
      subst r
      have hP1 : (∏ i : Fin R, if R ≤ i.val then (1 - Polynomial.C (ws i) * Polynomial.X ^ (ks i)) else 1 : Polynomial ℝ) = 1 :=
        Finset.prod_eq_one fun i _ => by simp [show ¬ R ≤ i.val by omega]
      have hS0 : (∑ j : Fin R, if R ≤ j.val then
          PowerSeries.X ^ (prefS j.val) * (vs j : PowerSeries ℝ) *
            ((∏ i : Fin R, if j.val < i.val then (1 - Polynomial.C (ws i) * Polynomial.X ^ (ks i)) else 1 : Polynomial ℝ) : PowerSeries ℝ)
        else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [show ¬ R ≤ j.val by omega]
      rw [hP1, hS0, Polynomial.coe_one, one_mul, zero_add]
    | succ d ih =>
      intro r hrd
      let jr : Fin R := ⟨r, by omega⟩
      have hP_split :
          (∏ i : Fin R, if r ≤ i.val then (1 - Polynomial.C (ws i) * Polynomial.X ^ (ks i)) else 1 : Polynomial ℝ) =
          (1 - Polynomial.C (ws jr) * Polynomial.X ^ (ks jr)) *
            (∏ i : Fin R, if r + 1 ≤ i.val then (1 - Polynomial.C (ws i) * Polynomial.X ^ (ks i)) else 1) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ jr)]
        simp only [jr, le_refl, ↓reduceIte]
        congr 1
        rw [← Finset.mul_prod_erase (s := Finset.univ) (a := jr) (f := fun i : Fin R => if r + 1 ≤ i.val then (1 - Polynomial.C (ws i) * Polynomial.X ^ (ks i)) else 1) (Finset.mem_univ jr)]
        simp only [jr, show ¬ r + 1 ≤ r by omega, ↓reduceIte, one_mul]
        refine Finset.prod_congr rfl fun i hi => ?_
        have hne : i.val ≠ r := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
        by_cases hle : r ≤ i.val
        · simp [hle, show r + 1 ≤ i.val by omega]
        · simp [hle, show ¬ r + 1 ≤ i.val by omega]
      have hpref_succ : prefS (r + 1) = prefS r + ks jr := by
        unfold prefS
        rw [← Finset.add_sum_erase (s := Finset.univ) (a := jr) (f := fun j : Fin R => if j.val < r + 1 then ks j else 0) (Finset.mem_univ jr),
          ← Finset.add_sum_erase (s := Finset.univ) (a := jr) (f := fun j : Fin R => if j.val < r then ks j else 0) (Finset.mem_univ jr)]
        simp only [jr, Nat.lt_succ_self, ↓reduceIte, lt_irrefl, zero_add]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne : j.val ≠ r := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
        by_cases hlt : j.val < r
        · simp [hlt, show j.val < r + 1 by omega]
        · simp [hlt, show ¬ j.val < r + 1 by omega]
      have hS_split :
          (∑ j : Fin R, if r ≤ j.val then
              PowerSeries.X ^ (prefS j.val) * (vs j : PowerSeries ℝ) *
                ((∏ i : Fin R, if j.val < i.val then (1 - Polynomial.C (ws i) * Polynomial.X ^ (ks i)) else 1 : Polynomial ℝ) : PowerSeries ℝ)
            else 0) =
          PowerSeries.X ^ (prefS r) * (vs jr : PowerSeries ℝ) *
            ((∏ i : Fin R, if r + 1 ≤ i.val then (1 - Polynomial.C (ws i) * Polynomial.X ^ (ks i)) else 1 : Polynomial ℝ) : PowerSeries ℝ) +
          (∑ j : Fin R, if r + 1 ≤ j.val then
              PowerSeries.X ^ (prefS j.val) * (vs j : PowerSeries ℝ) *
                ((∏ i : Fin R, if j.val < i.val then (1 - Polynomial.C (ws i) * Polynomial.X ^ (ks i)) else 1 : Polynomial ℝ) : PowerSeries ℝ)
            else 0) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jr)]
        conv_rhs => rw [← Finset.add_sum_erase (s := Finset.univ) (a := jr) _ (Finset.mem_univ jr)]
        simp only [jr, le_refl, show ¬ r + 1 ≤ r by omega, ↓reduceIte, zero_add]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne : j.val ≠ r := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
        by_cases hle : r ≤ j.val
        · simp [hle, show r + 1 ≤ j.val by omega]
        · simp [hle, show ¬ r + 1 ≤ j.val by omega]
      have hstep := hpeel jr
      have hih := ih (r + 1) (by omega)
      rw [hP_split, Polynomial.coe_mul, hS_split]
      set P_gt : PowerSeries ℝ :=
        ((∏ i : Fin R, if r + 1 ≤ i.val then (1 - Polynomial.C (ws i) * Polynomial.X ^ (ks i)) else 1 : Polynomial ℝ) : PowerSeries ℝ)
      calc
        ((1 - Polynomial.C (ws jr) * Polynomial.X ^ (ks jr) : Polynomial ℝ) : PowerSeries ℝ) * P_gt *
            (PowerSeries.X ^ (prefS r) * Rser r)
            = P_gt * PowerSeries.X ^ (prefS r) *
                (((1 - Polynomial.C (ws jr) * Polynomial.X ^ (ks jr) : Polynomial ℝ) : PowerSeries ℝ) * Rser jr.val) := by ring
        _ = P_gt * PowerSeries.X ^ (prefS r) * ((vs jr : PowerSeries ℝ) + PowerSeries.X ^ (ks jr) * Rser (r + 1)) := by
              rw [hstep]
        _ = PowerSeries.X ^ (prefS r) * (vs jr : PowerSeries ℝ) * P_gt +
              P_gt * (PowerSeries.X ^ (prefS (r + 1)) * Rser (r + 1)) := by
              rw [hpref_succ, pow_add]; ring
        _ = _ := by rw [hih]; ring
  -- 4. Combine htele 0, hAser_split, hv0_eq, hAser_eq, and bidiagIB_det_eq!
  have htele0 := htele 0 (Nat.zero_le R)
  have hP0 : (∏ i : Fin R, if 0 ≤ i.val then (1 - Polynomial.C (ws i) * Polynomial.X ^ (ks i)) else 1 : Polynomial ℝ) =
      cyclePoly ks ws := by
    unfold cyclePoly; refine Finset.prod_congr rfl fun i _ => by simp
  have hpref0 : prefS 0 = 0 := Finset.sum_eq_zero fun j _ => by simp
  have hprefR : prefS R = ∑ j : Fin R, ks j := Finset.sum_congr rfl fun j _ => by simp [j.isLt]
  rw [hP0, hpref0, pow_zero, one_mul, hprefR] at htele0
  apply Polynomial.coe_injective
  rw [bidiagIB_det_eq L hL1]
  rw [Polynomial.coe_sub, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_mul,
    Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X, poly_coe_sum]
  simp only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X]
  -- Multiply htele0 by X^L * (1 - d0)
  have hcomb :
      (cyclePoly ks ws : PowerSeries ℝ) * (PowerSeries.X ^ L * Rser 0) * ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ) =
      (∑ j : Fin R,
        PowerSeries.X ^ (L + prefS j.val) * (vs j : PowerSeries ℝ) *
          ((∏ i : Fin R, if j.val < i.val then (1 - Polynomial.C (ws i) * Polynomial.X ^ (ks i)) else 1 : Polynomial ℝ) : PowerSeries ℝ) *
          ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ)) +
      PowerSeries.X ^ (L + ∑ j : Fin R, ks j) * (v0 : PowerSeries ℝ) := by
    have hmul := congrArg (fun p => PowerSeries.X ^ L * p * ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ)) htele0
    rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul] at hmul
    have hsum_eq : (∑ j : Fin R,
        PowerSeries.X ^ L * (if 0 ≤ j.val then
          PowerSeries.X ^ (prefS j.val) * (vs j : PowerSeries ℝ) *
            ((∏ i : Fin R, if j.val < i.val then (1 - Polynomial.C (ws i) * Polynomial.X ^ (ks i)) else 1 : Polynomial ℝ) : PowerSeries ℝ)
        else 0) * ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ)) =
      ∑ j : Fin R,
        PowerSeries.X ^ (L + prefS j.val) * (vs j : PowerSeries ℝ) *
          ((∏ i : Fin R, if j.val < i.val then (1 - Polynomial.C (ws i) * Polynomial.X ^ (ks i)) else 1 : Polynomial ℝ) : PowerSeries ℝ) *
          ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ) := by
      refine Finset.sum_congr rfl fun j _ => by simp only [Nat.zero_le, ↓reduceIte, pow_add]; ring
    have hv0_term : PowerSeries.X ^ L * (PowerSeries.X ^ (∑ j : Fin R, ks j) * Rser R) *
        ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ) =
        PowerSeries.X ^ (L + ∑ j : Fin R, ks j) * (v0 : PowerSeries ℝ) := by
      rw [pow_add, ← hv0_eq]; ring
    calc
      (cyclePoly ks ws : PowerSeries ℝ) * (PowerSeries.X ^ L * Rser 0) * ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ)
          = PowerSeries.X ^ L * ((cyclePoly ks ws : PowerSeries ℝ) * Rser 0) * ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ) := by ring
      _ = _ := by rw [hmul, hsum_eq, hv0_term]
  have h1a : ((1 - a : Polynomial ℝ) : PowerSeries ℝ) = (1 - Aser) + PowerSeries.X ^ L * Rser 0 := by
    rw [Polynomial.coe_sub, Polynomial.coe_one, hAser_split]; ring
  rw [h1a]
  calc
    ((1 - Aser) + PowerSeries.X ^ L * Rser 0) * (cyclePoly ks ws : PowerSeries ℝ) * ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ) -
        (∑ x : Fin R,
          PowerSeries.X ^ (L + prefS x.val) * (vs x : PowerSeries ℝ) *
            ((∏ i : Fin R, if x.val < i.val then (1 - Polynomial.C (ws i) * Polynomial.X ^ (ks i)) else 1 : Polynomial ℝ) : PowerSeries ℝ) *
            ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ)) -
        PowerSeries.X ^ (L + ∑ j : Fin R, ks j) * (v0 : PowerSeries ℝ)
        = (1 - Aser) * (cyclePoly ks ws : PowerSeries ℝ) * ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ) +
          (cyclePoly ks ws : PowerSeries ℝ) * (PowerSeries.X ^ L * Rser 0) * ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ) -
          (∑ x : Fin R,
            PowerSeries.X ^ (L + prefS x.val) * (vs x : PowerSeries ℝ) *
              ((∏ i : Fin R, if x.val < i.val then (1 - Polynomial.C (ws i) * Polynomial.X ^ (ks i)) else 1 : Polynomial ℝ) : PowerSeries ℝ) *
              ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ)) -
          PowerSeries.X ^ (L + ∑ j : Fin R, ks j) * (v0 : PowerSeries ℝ) := by ring
    _ = (qR : PowerSeries ℝ) := by rw [hAser_eq, hcomb]; ring

/-! ### Part 5: Prefix-product bounds & Section 4.3 realization core -/

/-- Upper bound on weighted `ℓ¹` norm of any prefix product `P_r(t) = ∏_{i < r} (1 - w_i t^{k_i})`:
`∑_{s ≤ S_r} |P_r[s]| * μ^{-s} ≤ exp(k (1 + e)) * N^k`. -/
lemma prefix_poly_weighted_sum_le (N k : ℕ) (hN : 1 ≤ N)
    (lam₁ ω : ℝ) (hlam₁_pos : 0 < lam₁) (hω_gt1 : 1 < ω) (hω_lt : ω < Real.exp (1 / (N : ℝ)))
    {r : ℕ} (ks : Fin r → ℕ) (ws : Fin r → ℝ)
    (hks : ∀ j : Fin r, 1 ≤ ks j ∧ ks j ≤ N) (hws_pos : ∀ j : Fin r, 0 < ws j)
    (hdeg_w : ∀ d : ℕ, 1 ≤ d → d ≤ N →
      (∑ j : Fin r, if ks j = d then ws j * lam₁⁻¹ ^ d else 0) ≤ (k : ℝ) / (d : ℝ))
    (m : ℕ) :
    let Pr : Polynomial ℝ := ∏ j : Fin r, if j.val < m then (1 - Polynomial.C (ws j) * Polynomial.X ^ (ks j)) else 1
    let μ : ℝ := lam₁ / ω
    ∑ s ∈ Finset.range (Pr.natDegree + 1), |Pr.coeff s| * μ⁻¹ ^ s ≤
      Real.exp ((k : ℝ) * (1 + Real.exp 1)) * (N : ℝ) ^ k := by
  dsimp only
  set μ : ℝ := lam₁ / ω
  have hω_pos : 0 < ω := by linarith
  have hμ_pos : 0 < μ := div_pos hlam₁_pos hω_pos
  have hμ_inv : μ⁻¹ = ω * lam₁⁻¹ := by dsimp only [μ]; field_simp
  -- Step 1: By induction on any Finset S, ∑ |P_S[s]| μ^{-s} ≤ ∏_{j ∈ S} (1 + ws j * μ^{-ks j})
  have hpoly_sub : ∀ (p q : Polynomial ℝ),
      ∑ s ∈ Finset.range ((p * q).natDegree + 1), |(p * q).coeff s| * μ⁻¹ ^ s ≤
        (∑ a ∈ Finset.range (p.natDegree + 1), |p.coeff a| * μ⁻¹ ^ a) *
        (∑ b ∈ Finset.range (q.natDegree + 1), |q.coeff b| * μ⁻¹ ^ b) := by
    intro p q
    have hterm : ∀ s : ℕ, |(p * q).coeff s| * μ⁻¹ ^ s ≤
        ∑ x ∈ Finset.antidiagonal s, (|p.coeff x.1| * μ⁻¹ ^ x.1) * (|q.coeff x.2| * μ⁻¹ ^ x.2) := by
      intro s
      rw [Polynomial.coeff_mul]
      calc
        |∑ x ∈ Finset.antidiagonal s, p.coeff x.1 * q.coeff x.2| * μ⁻¹ ^ s
            ≤ (∑ x ∈ Finset.antidiagonal s, |p.coeff x.1 * q.coeff x.2|) * μ⁻¹ ^ s :=
              mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ = ∑ x ∈ Finset.antidiagonal s, (|p.coeff x.1| * μ⁻¹ ^ x.1) * (|q.coeff x.2| * μ⁻¹ ^ x.2) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun x hx => ?_
              rw [Finset.mem_antidiagonal] at hx
              rw [abs_mul, ← hx, pow_add]; ring
    have hsum_le : ∑ s ∈ Finset.range ((p * q).natDegree + 1), |(p * q).coeff s| * μ⁻¹ ^ s ≤
        ∑ s ∈ Finset.range ((p * q).natDegree + 1),
          ∑ x ∈ Finset.antidiagonal s, (|p.coeff x.1| * μ⁻¹ ^ x.1) * (|q.coeff x.2| * μ⁻¹ ^ x.2) :=
      Finset.sum_le_sum fun s _ => hterm s
    -- Every nonzero term has x.1 ≤ p.natDegree and x.2 ≤ q.natDegree
    have hprod_eq : (∑ a ∈ Finset.range (p.natDegree + 1), |p.coeff a| * μ⁻¹ ^ a) *
        (∑ b ∈ Finset.range (q.natDegree + 1), |q.coeff b| * μ⁻¹ ^ b) =
        ∑ ab ∈ Finset.range (p.natDegree + 1) ×ˢ Finset.range (q.natDegree + 1),
          (|p.coeff ab.1| * μ⁻¹ ^ ab.1) * (|q.coeff ab.2| * μ⁻¹ ^ ab.2) := by
      rw [Finset.sum_mul_sum, Finset.sum_product]
    rw [hprod_eq]
    refine le_trans hsum_le ?_
    -- Map (s, (a, b)) ↦ (a, b) injectively into range(deg p + 1) × range(deg q + 1) (dropping 0 terms)
    have hsub : ∀ s : ℕ, ∑ x ∈ Finset.antidiagonal s, (|p.coeff x.1| * μ⁻¹ ^ x.1) * (|q.coeff x.2| * μ⁻¹ ^ x.2) =
        ∑ x ∈ (Finset.range (p.natDegree + 1) ×ˢ Finset.range (q.natDegree + 1)).filter (fun x => x.1 + x.2 = s),
          (|p.coeff x.1| * μ⁻¹ ^ x.1) * (|q.coeff x.2| * μ⁻¹ ^ x.2) := by
      intro s
      symm
      refine Finset.sum_subset_zero_on_sdiff ?_ ?_ (fun _ _ => rfl)
      · intro x hx
        rw [Finset.mem_filter] at hx
        exact Finset.mem_antidiagonal.mpr hx.2
      · intro x hx
        rw [Finset.mem_sdiff, Finset.mem_antidiagonal, Finset.mem_filter, Finset.mem_product,
          Finset.mem_range, Finset.mem_range] at hx
        have hnot : ¬ (x.1 < p.natDegree + 1 ∧ x.2 < q.natDegree + 1) := fun h => hx.2 ⟨h, hx.1⟩
        rcases not_and_or.mp hnot with h1 | h2
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := p) (by omega)]; simp
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := q) (by omega)]; simp
    simp_rw [hsub]
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro x hx
      rw [Finset.mem_biUnion] at hx
      rcases hx with ⟨_, _, hx⟩
      exact (Finset.mem_filter.mp hx).1
    · intro s₁ _ s₂ _ hne
      refine Finset.disjoint_left.mpr fun x h1 h2 => hne ?_
      rw [Finset.mem_filter] at h1 h2; omega
  have hind : ∀ S : Finset (Fin r),
      let PS : Polynomial ℝ := ∏ j ∈ S, if j.val < m then (1 - Polynomial.C (ws j) * Polynomial.X ^ (ks j)) else 1
      ∑ s ∈ Finset.range (PS.natDegree + 1), |PS.coeff s| * μ⁻¹ ^ s ≤
        ∏ j ∈ S, (1 + ws j * μ⁻¹ ^ (ks j)) := by
    classical
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ihS =>
      dsimp only at ihS ⊢
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      set fa : Polynomial ℝ := if a.val < m then (1 - Polynomial.C (ws a) * Polynomial.X ^ (ks a)) else 1
      set PS : Polynomial ℝ := ∏ j ∈ S, if j.val < m then (1 - Polynomial.C (ws j) * Polynomial.X ^ (ks j)) else 1
      have hfa_le : ∑ s ∈ Finset.range (fa.natDegree + 1), |fa.coeff s| * μ⁻¹ ^ s ≤ 1 + ws a * μ⁻¹ ^ (ks a) := by
        by_cases ham : a.val < m
        · simp only [fa, ham, ↓reduceIte]
          have hka : 1 ≤ ks a := (hks a).1
          have hdeg : (1 - Polynomial.C (ws a) * Polynomial.X ^ (ks a)).natDegree ≤ ks a := by
            refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) ?_)
            exact Polynomial.natDegree_C_mul_X_pow_le (ws a) (ks a)
          have hsum_eq : ∑ s ∈ Finset.range ((1 - Polynomial.C (ws a) * Polynomial.X ^ (ks a)).natDegree + 1),
              |(1 - Polynomial.C (ws a) * Polynomial.X ^ (ks a)).coeff s| * μ⁻¹ ^ s ≤
              ∑ s ∈ Finset.range (ks a + 1),
                |(1 - Polynomial.C (ws a) * Polynomial.X ^ (ks a)).coeff s| * μ⁻¹ ^ s :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => by positivity)
          refine le_trans hsum_eq ?_
          rw [Finset.sum_range_succ]
          have hmid : ∑ i ∈ Finset.range (ks a - 1),
              |(1 - Polynomial.C (ws a) * Polynomial.X ^ (ks a)).coeff (i + 1)| * μ⁻¹ ^ (i + 1) = 0 :=
            Finset.sum_eq_zero fun i hi => by
              rw [Finset.mem_range] at hi
              simp [Polynomial.coeff_one, show i + 1 ≠ ks a by omega]
          have h0 : |(1 - Polynomial.C (ws a) * Polynomial.X ^ (ks a)).coeff 0| * μ⁻¹ ^ 0 = 1 := by
            simp [show (0 : ℕ) ≠ ks a by omega]
          have hk : |(1 - Polynomial.C (ws a) * Polynomial.X ^ (ks a)).coeff (ks a)| * μ⁻¹ ^ (ks a) =
              ws a * μ⁻¹ ^ (ks a) := by
            simp [Polynomial.coeff_one, show ks a ≠ 0 by omega, abs_of_pos (hws_pos a)]
          have hsplit' : ∑ i ∈ Finset.range (ks a),
              |(1 - Polynomial.C (ws a) * Polynomial.X ^ (ks a)).coeff i| * μ⁻¹ ^ i =
              |(1 - Polynomial.C (ws a) * Polynomial.X ^ (ks a)).coeff 0| * μ⁻¹ ^ 0 +
              ∑ i ∈ Finset.range (ks a - 1),
                |(1 - Polynomial.C (ws a) * Polynomial.X ^ (ks a)).coeff (i + 1)| * μ⁻¹ ^ (i + 1) := by
            obtain ⟨t, ht⟩ : ∃ t, ks a = t + 1 := ⟨ks a - 1, by omega⟩
            rw [ht, Nat.add_sub_cancel, Finset.sum_range_succ', add_comm]
          rw [hsplit', hmid, add_zero, h0, hk]
        · simp only [fa, ham, ↓reduceIte, Polynomial.natDegree_one, Nat.zero_add,
            Finset.sum_range_one, Polynomial.coeff_one_zero, abs_one, pow_zero, mul_one]
          linarith [mul_pos (hws_pos a) (pow_pos (inv_pos.mpr hμ_pos) (ks a))]
      exact le_trans (hpoly_sub fa PS) (mul_le_mul hfa_le ihS
        (Finset.sum_nonneg fun _ _ => by positivity) (by have := hws_pos a; positivity))
  -- Step 2: ∏_j (1 + ws j * μ^{-ks j}) ≤ exp(∑_j ws j * lam₁^{-ks j} * ω^{ks j}) ≤ exp(k * H_N(ω))
  have h1 := hind Finset.univ
  have h2 : ∏ j : Fin r, (1 + ws j * μ⁻¹ ^ (ks j)) ≤ Real.exp (∑ j : Fin r, ws j * μ⁻¹ ^ (ks j)) := by
    rw [Real.exp_sum]
    refine finset_prod_le_prod_nonneg Finset.univ _ _ (fun j _ => ?_) (fun j _ => ?_)
    · have := hws_pos j; positivity
    · linarith [Real.add_one_le_exp (ws j * μ⁻¹ ^ (ks j))]
  have h3 : ∑ j : Fin r, ws j * μ⁻¹ ^ (ks j) ≤ (k : ℝ) * (harmonicPoly N).eval ω := by
    have hgroup : ∑ j : Fin r, ws j * μ⁻¹ ^ (ks j) =
        ∑ d ∈ Finset.Icc 1 N, (∑ j : Fin r, if ks j = d then ws j * lam₁⁻¹ ^ d else 0) * ω ^ d := by
      have hswap : ∑ d ∈ Finset.Icc 1 N, (∑ j : Fin r, if ks j = d then ws j * lam₁⁻¹ ^ d else 0) * ω ^ d =
          ∑ j : Fin r, ∑ d ∈ Finset.Icc 1 N, if ks j = d then ws j * lam₁⁻¹ ^ d * ω ^ d else 0 := by
        calc
          ∑ d ∈ Finset.Icc 1 N, (∑ j : Fin r, if ks j = d then ws j * lam₁⁻¹ ^ d else 0) * ω ^ d
              = ∑ d ∈ Finset.Icc 1 N, ∑ j : Fin r, if ks j = d then ws j * lam₁⁻¹ ^ d * ω ^ d else 0 :=
                Finset.sum_congr rfl fun d _ => by
                  rw [Finset.sum_mul]
                  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
          _ = ∑ j : Fin r, ∑ d ∈ Finset.Icc 1 N, if ks j = d then ws j * lam₁⁻¹ ^ d * ω ^ d else 0 :=
                Finset.sum_comm
      rw [hswap]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single (ks j)]
      · simp only [↓reduceIte, hμ_inv, mul_pow]; ring
      · intro d _ hne; simp [hne.symm]
      · intro hnot; exact (hnot (Finset.mem_Icc.mpr (hks j))).elim
    rw [hgroup]
    unfold harmonicPoly
    rw [Polynomial.eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    rw [Finset.mem_Icc] at hd
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    calc
      (∑ j : Fin r, if ks j = d then ws j * lam₁⁻¹ ^ d else 0) * ω ^ d
          ≤ ((k : ℝ) / (d : ℝ)) * ω ^ d := mul_le_mul_of_nonneg_right (hdeg_w d hd.1 hd.2) (by positivity)
      _ = (k : ℝ) * ((1 / (d : ℝ)) * ω ^ d) := by ring
  have hH_le : (harmonicPoly N).eval ω ≤ 1 + Real.log (N : ℝ) + Real.exp 1 := by
    have hdiff : (harmonicPoly N).eval ω - harmonicNum N ≤ Real.exp 1 := by
      unfold harmonicPoly harmonicNum
      rw [Polynomial.eval_finsetSum, ← Finset.sum_sub_distrib]
      have hterm : ∀ d ∈ Finset.Icc 1 N,
          (1 / (d : ℝ)) * ω ^ d - 1 / (d : ℝ) ≤ Real.exp 1 / (N : ℝ) := by
        intro d hd
        rw [Finset.mem_Icc] at hd
        have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
        have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
        have hd_le_N : (d : ℝ) ≤ (N : ℝ) := by exact_mod_cast hd.2
        have hpow_le : ω ^ d ≤ Real.exp ((d : ℝ) / (N : ℝ)) := by
          calc
            ω ^ d ≤ (Real.exp (1 / (N : ℝ))) ^ d := pow_le_pow_left₀ hω_pos.le hω_lt.le d
            _ = Real.exp ((d : ℝ) / (N : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
        have hexp_mvt : Real.exp ((d : ℝ) / (N : ℝ)) - 1 ≤ Real.exp 1 * ((d : ℝ) / (N : ℝ)) :=
          exp_sub_one_le_mul_exp (by positivity) ((div_le_one hN_pos).mpr hd_le_N)
        have hsub : (1 / (d : ℝ)) * ω ^ d - 1 / (d : ℝ) = (ω ^ d - 1) / (d : ℝ) := by ring
        rw [hsub, div_le_iff₀ hd_pos]
        have hR : Real.exp 1 / (N : ℝ) * (d : ℝ) = Real.exp 1 * ((d : ℝ) / (N : ℝ)) := by ring
        linarith
      calc
        ∑ d ∈ Finset.Icc 1 N, ((Polynomial.C (1 / (d : ℝ)) * Polynomial.X ^ d).eval ω - 1 / (d : ℝ))
            = ∑ d ∈ Finset.Icc 1 N, ((1 / (d : ℝ)) * ω ^ d - 1 / (d : ℝ)) :=
              Finset.sum_congr rfl fun d _ => by simp
        _ ≤ ∑ _d ∈ Finset.Icc 1 N, (Real.exp 1 / (N : ℝ)) := Finset.sum_le_sum hterm
        _ = Real.exp 1 := by
              have hcard : (Finset.Icc 1 N).card = N := by simp
              simp only [Finset.sum_const, hcard, nsmul_eq_mul]
              have hNne : (N : ℝ) ≠ 0 := by positivity
              field_simp
    linarith [harmonicNum_le_one_add_log N hN]
  have h4 : Real.exp (∑ j : Fin r, ws j * μ⁻¹ ^ (ks j)) ≤
      Real.exp ((k : ℝ) * (1 + Real.exp 1)) * (N : ℝ) ^ k := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hNk : (N : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log (N : ℝ)) := by
      rw [Real.exp_nat_mul, Real.exp_log hNpos]
    rw [hNk, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h5 := mul_le_mul_of_nonneg_left hH_le (Nat.cast_nonneg k)
    linarith
  exact le_trans h1 (le_trans h2 h4)

private lemma harmonicPoly_eval_le_one_add_log_add_exp (N : ℕ) (hN : 1 ≤ N) (ω : ℝ)
    (hω_pos : 0 < ω) (hω_hi : ω < Real.exp (1 / (N : ℝ))) :
    (harmonicPoly N).eval ω ≤ 1 + Real.log (N : ℝ) + Real.exp 1 := by
  have hdiff : (harmonicPoly N).eval ω - harmonicNum N ≤ Real.exp 1 := by
    unfold harmonicPoly harmonicNum
    rw [Polynomial.eval_finsetSum, ← Finset.sum_sub_distrib]
    have hterm : ∀ d ∈ Finset.Icc 1 N,
        (1 / (d : ℝ)) * ω ^ d - 1 / (d : ℝ) ≤ Real.exp 1 / (N : ℝ) := by
      intro d hd
      rw [Finset.mem_Icc] at hd
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hd_le_N : (d : ℝ) ≤ (N : ℝ) := by exact_mod_cast hd.2
      have hpow_le : ω ^ d ≤ Real.exp ((d : ℝ) / (N : ℝ)) := by
        calc ω ^ d ≤ (Real.exp (1 / (N : ℝ))) ^ d := pow_le_pow_left₀ hω_pos.le hω_hi.le d
          _ = Real.exp ((d : ℝ) / (N : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      have hexp_mvt : Real.exp ((d : ℝ) / (N : ℝ)) - 1 ≤ Real.exp 1 * ((d : ℝ) / (N : ℝ)) :=
        exp_sub_one_le_mul_exp (by positivity) ((div_le_one hN_pos).mpr hd_le_N)
      have hsub : (1 / (d : ℝ)) * ω ^ d - 1 / (d : ℝ) = (ω ^ d - 1) / (d : ℝ) := by ring
      rw [hsub, div_le_iff₀ hd_pos]
      have hR : Real.exp 1 / (N : ℝ) * (d : ℝ) = Real.exp 1 * ((d : ℝ) / (N : ℝ)) := by ring
      linarith
    calc
      ∑ d ∈ Finset.Icc 1 N, ((Polynomial.C (1 / (d : ℝ)) * Polynomial.X ^ d).eval ω - 1 / (d : ℝ))
          = ∑ d ∈ Finset.Icc 1 N, ((1 / (d : ℝ)) * ω ^ d - 1 / (d : ℝ)) :=
            Finset.sum_congr rfl fun d _ => by simp
      _ ≤ ∑ _d ∈ Finset.Icc 1 N, (Real.exp 1 / (N : ℝ)) := Finset.sum_le_sum hterm
      _ = Real.exp 1 := by
            have hcard : (Finset.Icc 1 N).card = N := by simp
            simp only [Finset.sum_const, hcard, nsmul_eq_mul]
            have hNne : (N : ℝ) ≠ 0 := by positivity
            field_simp
  linarith [harmonicNum_le_one_add_log N hN]

/-- Steps 1–4 of Section 4.2/4.3: adaptive peeling, error factorization, choice of `d0`,
tight `ω`-bracket, convex-combination positivity (`Aser[n] ∈ R_+`), and raw `SR` bound. -/
private lemma size_bound_step1_to_4
    (R : Subring ℝ) (hR : R ≠ ⊥)
    {k : ℕ} (Λ : Fin k → ℂ) (hk : 2 ≤ k) (hBH : SatisfiesBH R Λ)
    (N : ℕ) (hN : 14 ≤ N) (r₀ : ℝ)
    (hr₀_pos : 0 < r₀) (hr₀_lt1 : r₀ < 1)
    (hτ_lt_r0 : secondaryRadius Λ / perronRoot Λ < r₀)
    (hr₀_br : Real.exp (1.5 / (N : ℝ)) < r₀⁻¹)
    (hτ_cond :
      let C1p : ℝ := 2 + Real.exp (2 + Real.exp 1)
      let ratio : ℝ := (secondaryRadius Λ / perronRoot Λ) / r₀
      ratio ^ (N + 1) / (((N + 1 : ℕ) : ℝ) * (1 - ratio)) ≤ 1 / (144 * C1p * (k : ℝ) * (N : ℝ))) :
    let C1p : ℝ := 2 + Real.exp (2 + Real.exp 1)
    ∃ (qR : Polynomial ℝ) (lam₁ : ℝ) (r : ℕ) (ks : Fin r → ℕ) (ws : Fin r → ℝ)
      (F₀ H : PowerSeries ℝ) (d0c : ℕ → ℝ) (d0 : Polynomial ℝ) (ω : ℝ) (Gtilde Aser : PowerSeries ℝ),
      (qR.map Complex.ofRealHom = qPoly Λ ∧ qR.natDegree ≤ k) ∧
      (0 < lam₁ ∧ perronRoot Λ = lam₁) ∧
      (∀ j : Fin r, 1 ≤ ks j ∧ ks j ≤ N) ∧
      (∀ j : Fin r, RPos R (ws j)) ∧
      (∀ j : Fin r, ws j * lam₁⁻¹ ^ (ks j) ≤ r₀ ^ (2 * ks j) / (288 * C1p * (k : ℝ) * (N : ℝ) * harmonicNum N)) ∧
      (∀ d : ℕ, 1 ≤ d → d ≤ N → (∑ j : Fin r, if ks j = d then ws j * lam₁⁻¹ ^ d else 0) ≤ (k : ℝ) / (d : ℝ)) ∧
      (F₀ * (cyclePoly ks ws : PowerSeries ℝ) = (qR : PowerSeries ℝ) ∧ PowerSeries.coeff 0 F₀ = 1 ∧
        (∀ n, 1 ≤ n → n ≤ N → PowerSeries.coeff n F₀ = 0) ∧ scaleSeries lam₁⁻¹ F₀ = dickmanPhi N * (1 + H)) ∧
      ((∀ s ≤ N, PowerSeries.coeff s H = 0) ∧ Summable (fun s : ℕ => |PowerSeries.coeff s H| * r₀⁻¹ ^ s) ∧
        weightedL1Norm H r₀ ≤ 1 / (24 * C1p * (N : ℝ))) ∧
      ((∀ m, d0.coeff m = d0c m) ∧ (∀ m, m < N + 1 ∨ 2 * N < m → d0c m = 0) ∧
        (∀ m, N + 1 ≤ m → m ≤ 2 * N → RPos R (d0c m))) ∧
      (Real.exp (1 / (2 * (N : ℝ))) < ω ∧ ω < Real.exp (1 / (N : ℝ)) ∧
        ∑ m ∈ Finset.Icc (N + 1) (2 * N), (d0c m * lam₁⁻¹ ^ m) * ω ^ m = 1 ∧
        (∀ m, N + 1 ≤ m → m ≤ 2 * N → (0.396 : ℝ) / (m : ℝ) < d0c m * lam₁⁻¹ ^ m ∧
          d0c m * lam₁⁻¹ ^ m < (0.505 : ℝ) / (m : ℝ))) ∧
      (Gtilde * ((1 - ∑ m ∈ Finset.Icc (N + 1) (2 * N), Polynomial.C (d0c m * lam₁⁻¹ ^ m) * Polynomial.X ^ m : Polynomial ℝ) : PowerSeries ℝ) =
          dickmanPhi N * (1 + H) ∧
        PowerSeries.coeff 0 Gtilde = 1 ∧ Aser = 1 - scaleSeries lam₁ Gtilde ∧
        (1 - Aser) * (cyclePoly ks ws : PowerSeries ℝ) * ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ) = (qR : PowerSeries ℝ) ∧
        PowerSeries.coeff 0 Aser = 0 ∧ (∀ n, 1 ≤ n → n ≤ N → PowerSeries.coeff n Aser = 0) ∧
        (∀ n, N + 1 ≤ n → RPos R (PowerSeries.coeff n Aser))) ∧
      (((∑ j : Fin r, ks j : ℕ) : ℝ) ≤ 2 * (N : ℝ) ^ 2 + 4 * (k : ℝ) ^ 2 * (N : ℝ) ^ 2 / traceFloor Λ +
        576 * C1p * (k : ℝ) ^ 2 * (N : ℝ) * harmonicNum N * (∑ d ∈ Finset.Icc 1 N, r₀⁻¹ ^ (2 * d))) := by
  dsimp only
  set C1p : ℝ := 2 + Real.exp (2 + Real.exp 1)
  have hC1_gt100 : 100 < C1p := C1prime_gt_100
  have hC1_pos : 0 < C1p := by linarith
  have hMplus_pos : 0 < traceFloor Λ := (section_1_trace_floor_pos_proved R Λ hk hBH).2.2
  have hBH_orig := hBH
  obtain ⟨h_nz, ⟨i₀, lam₁, hlam₁_pos, hΛi₀, hdom⟩, hCoeffs, _⟩ := hBH
  have hpr : perronRoot Λ = lam₁ := perronRoot_eq_of_perron hlam₁_pos hΛi₀ hdom
  have hHN_ge1 : 1 ≤ harmonicNum N := by
    unfold harmonicNum
    have h1 : (1 : ℕ) ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr (by omega)
    simpa using Finset.single_le_sum (fun j _ => by positivity : ∀ j ∈ Finset.Icc 1 N, (0 : ℝ) ≤ 1 / (j : ℝ)) h1
  -- Step 1: Real polynomial qR + degree-adaptive cycle peeling
  obtain ⟨qR, hq_map, hq0, hqR, hq_deg⟩ := qR_of_satisfiesCoeffs R Λ hCoeffs
  let ε_ceil : ℕ → ℝ := fun d =>
    min (traceFloor Λ / (2 * (k : ℝ) * (N : ℝ)))
        (r₀ ^ (2 * d) / (288 * C1p * (k : ℝ) * (N : ℝ) * harmonicNum N))
  have hε_pos : ∀ d : ℕ, 1 ≤ d → d ≤ N → 0 < ε_ceil d := by
    intro d _ _; dsimp only [ε_ceil]; exact lt_min (by positivity) (by positivity)
  have hε_le1 : ∀ d : ℕ, 1 ≤ d → d ≤ N → ε_ceil d ≤ 1 := by
    intro d _ _
    refine le_trans (min_le_right _ _) ?_
    have hpow : r₀ ^ (2 * d) ≤ 1 := pow_le_one₀ hr₀_pos.le hr₀_lt1.le
    have hden : (1 : ℝ) ≤ 288 * C1p * (k : ℝ) * (N : ℝ) * harmonicNum N := by
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hN14 : (14 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      calc (1 : ℝ) ≤ 288 * 100 * 2 * 14 * 1 := by norm_num
        _ ≤ 288 * C1p * (k : ℝ) * (N : ℝ) * harmonicNum N := by gcongr
    exact (div_le_one (by positivity)).mpr (le_trans hpow hden)
  have hε_M : ∀ d : ℕ, 1 ≤ d → d ≤ N → (k : ℝ) * ε_ceil d ≤ traceFloor Λ / (2 * (N : ℝ)) := by
    intro d _ _
    have hle := min_le_left (traceFloor Λ / (2 * (k : ℝ) * (N : ℝ)))
      (r₀ ^ (2 * d) / (288 * C1p * (k : ℝ) * (N : ℝ) * harmonicNum N))
    calc
      (k : ℝ) * ε_ceil d ≤ (k : ℝ) * (traceFloor Λ / (2 * (k : ℝ) * (N : ℝ))) :=
        mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg k)
      _ = traceFloor Λ / (2 * (N : ℝ)) := by
        have hk_ne : (k : ℝ) ≠ 0 := by positivity
        field_simp
  obtain ⟨r, ks, ws, F₀, hks, hws, hF₀_mul, hF₀_0, hF₀_van, hF₀_R, hws_sum, hSR_raw, hdeg_w⟩ :=
    adaptive_peeling R hR Λ hk hBH_orig qR hq_map hq0 hqR N (by omega) ε_ceil hε_pos hε_le1 hε_M
  rw [hpr] at hws hws_sum hdeg_w
  -- Step 2: Error factorization scaleSeries lam₁⁻¹ F₀ = dickmanPhi N * (1 + H)
  have hws_ceil : ∀ j : Fin r, ws j * (perronRoot Λ)⁻¹ ^ (ks j) ≤
      r₀ ^ (2 * ks j) / (288 * C1p * (k : ℝ) * (N : ℝ) * harmonicNum N) := by
    intro j; rw [hpr]; exact le_trans (hws j).2.le (min_le_right _ _)
  obtain ⟨H, hH_van, hF₀_fac, hH_summ, hH_norm⟩ :=
    adaptive_error_factorization N hN R Λ hk hBH_orig qR hq_map r₀ hr₀_pos hr₀_lt1
      hτ_lt_r0 hτ_cond r ks ws F₀ (fun j => ⟨(hks j).1, (hks j).2.1⟩) (fun j => (hws j).1.2)
      hws_ceil (by rw [hpr]; exact hws_sum) hF₀_mul hF₀_0 hF₀_van
  rw [hpr] at hF₀_fac
  -- Step 3: Choose d0c ∈ R_+ ∩ (2/5 b_m, 1/2 b_m) and tight ω-bracket!
  set bFull : ℕ → ℝ := fun j => -PowerSeries.coeff j (dickmanPhi N * (1 + H))
  have hbFull_bounds : ∀ m : ℕ, N + 1 ≤ m → m ≤ 2 * N →
      (0.99 : ℝ) / (m : ℝ) ≤ bFull m ∧ bFull m ≤ (1.01 : ℝ) / (m : ℝ) := by
    intro m hm1 hm2
    have hconv : PowerSeries.coeff m (dickmanPhi N * (1 + H)) =
        PowerSeries.coeff m (dickmanPhi N) + PowerSeries.coeff m H := by
      rw [mul_add, mul_one, map_add]
      congr 1
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => PowerSeries.coeff a (dickmanPhi N) * PowerSeries.coeff b H),
        Finset.sum_range_succ']
      have hrest : ∑ i ∈ Finset.range m,
          PowerSeries.coeff (i + 1) (dickmanPhi N) * PowerSeries.coeff (m - (i + 1)) H = 0 :=
        Finset.sum_eq_zero fun i hi => by
          rw [Finset.mem_range] at hi
          by_cases h1 : i + 1 ≤ N
          · rw [(lemma_2_3_dickman_proved N (by omega)).1.2.2.2.1 (i + 1) (by omega) h1, zero_mul]
          · rw [hH_van (m - (i + 1)) (by omega), mul_zero]
      rw [hrest, zero_add, Nat.sub_zero, dickmanPhi_coeff_zero, one_mul]
    have hPhi_m : PowerSeries.coeff m (dickmanPhi N) = -((1 : ℝ) / (m : ℝ)) := by
      have hB : PowerSeries.coeff m (dickmanPhi N) = -dickmanB N m := by unfold dickmanB; simp [hm1]
      rw [hB, dickmanB_eq_gamma_div N (by omega) m hm1]
      have hgam : dickmanGamma N (m - 1 - N) = 1 :=
        (lemma_2_3_dickman_proved N (by omega)).1.1 (m - 1 - N) (by omega)
      rw [hgam]
    have hH_le : |PowerSeries.coeff m H| ≤ 0.01 / (m : ℝ) := by
      have hpow_ge1 : (1 : ℝ) ≤ r₀⁻¹ ^ m := one_le_pow₀ ((one_le_inv₀ hr₀_pos).mpr hr₀_lt1.le)
      have hterm : |PowerSeries.coeff m H| ≤ weightedL1Norm H r₀ := by
        calc
          |PowerSeries.coeff m H| = |PowerSeries.coeff m H| * 1 := (mul_one _).symm
          _ ≤ |PowerSeries.coeff m H| * r₀⁻¹ ^ m :=
              mul_le_mul_of_nonneg_left hpow_ge1 (abs_nonneg _)
          _ ≤ ∑' s : ℕ, |PowerSeries.coeff s H| * r₀⁻¹ ^ s :=
              hH_summ.le_tsum m (fun s _ => by positivity)
      have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hm_le : (m : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hm2
      have h1 : 1 / (24 * C1p * (N : ℝ)) ≤ 0.01 / (m : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hmpos]
        nlinarith
      exact le_trans (le_trans hterm hH_norm) h1
    have hb_eq : bFull m = 1 / (m : ℝ) - PowerSeries.coeff m H := by
      dsimp only [bFull]; rw [hconv, hPhi_m]; ring
    have habs := abs_le.mp hH_le
    constructor <;> linarith [show (0.99 : ℝ) / (m : ℝ) = 1 / (m : ℝ) - 0.01 / (m : ℝ) by ring,
      show (1.01 : ℝ) / (m : ℝ) = 1 / (m : ℝ) + 0.01 / (m : ℝ) by ring]
  have hpick : ∀ m : ℕ, ∃ c : ℝ,
      (m < N + 1 ∨ 2 * N < m → c = 0) ∧
      (N + 1 ≤ m → m ≤ 2 * N → RPos R c ∧ (2 / 5 : ℝ) * (-PowerSeries.coeff m F₀) < c ∧
        c < (1 / 2 : ℝ) * (-PowerSeries.coeff m F₀)) := by
    intro m
    by_cases hm : N + 1 ≤ m ∧ m ≤ 2 * N
    · have hbm_eq : -PowerSeries.coeff m F₀ = bFull m * lam₁ ^ m := by
        have hc := congrArg (PowerSeries.coeff m) hF₀_fac
        simp only [scaleSeries, PowerSeries.coeff_mk] at hc
        dsimp only [bFull]
        have h1 : lam₁⁻¹ ^ m * lam₁ ^ m = 1 := by rw [← mul_pow, inv_mul_cancel₀ hlam₁_pos.ne', one_pow]
        calc
          -PowerSeries.coeff m F₀ = -(PowerSeries.coeff m F₀ * (lam₁⁻¹ ^ m * lam₁ ^ m)) := by rw [h1, mul_one]
          _ = -(PowerSeries.coeff m F₀ * lam₁⁻¹ ^ m) * lam₁ ^ m := by ring
          _ = -PowerSeries.coeff m (dickmanPhi N * (1 + H)) * lam₁ ^ m := by rw [hc]
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hbm_pos : 0 < -PowerSeries.coeff m F₀ := by
        rw [hbm_eq]
        exact mul_pos (lt_of_lt_of_le (by positivity) (hbFull_bounds m hm.1 hm.2).1) (pow_pos hlam₁_pos m)
      obtain ⟨c, hcR, hclo, hchi⟩ := rpos_dense_local R hR
        ((2 / 5 : ℝ) * (-PowerSeries.coeff m F₀)) ((1 / 2 : ℝ) * (-PowerSeries.coeff m F₀))
        (by positivity) (by linarith)
      exact ⟨c, fun h => by omega, fun _ _ => ⟨hcR, hclo, hchi⟩⟩
    · exact ⟨0, fun _ => rfl, fun h1 h2 => (hm ⟨h1, h2⟩).elim⟩
  choose d0c hd0c_supp hd0c_in using hpick
  let dTilde : ℕ → ℝ := fun m => d0c m * lam₁⁻¹ ^ m
  have hdT_supp : ∀ m : ℕ, m < N + 1 ∨ 2 * N < m → dTilde m = 0 := fun m hm => by
    simp [dTilde, hd0c_supp m hm]
  have hdT_bounds : ∀ m : ℕ, N + 1 ≤ m → m ≤ 2 * N →
      (0.396 : ℝ) / (m : ℝ) < dTilde m ∧ dTilde m < (0.505 : ℝ) / (m : ℝ) ∧
      dTilde m < (1 / 2 : ℝ) * bFull m := by
    intro m hm1 hm2
    obtain ⟨_, hlo, hhi⟩ := hd0c_in m hm1 hm2
    have hbm_eq : (-PowerSeries.coeff m F₀) * lam₁⁻¹ ^ m = bFull m := by
      have hc := congrArg (PowerSeries.coeff m) hF₀_fac
      simp only [scaleSeries, PowerSeries.coeff_mk] at hc
      dsimp only [bFull]; linarith
    have hpow_pos : 0 < lam₁⁻¹ ^ m := pow_pos (inv_pos.mpr hlam₁_pos) m
    have hlo' : (2 / 5 : ℝ) * bFull m < dTilde m := by
      dsimp only [dTilde]
      have := mul_lt_mul_of_pos_right hlo hpow_pos
      linarith [show (2 / 5 : ℝ) * -PowerSeries.coeff m F₀ * lam₁⁻¹ ^ m = (2 / 5 : ℝ) * bFull m by rw [mul_assoc, hbm_eq]]
    have hhi' : dTilde m < (1 / 2 : ℝ) * bFull m := by
      dsimp only [dTilde]
      have := mul_lt_mul_of_pos_right hhi hpow_pos
      linarith [show (1 / 2 : ℝ) * -PowerSeries.coeff m F₀ * lam₁⁻¹ ^ m = (1 / 2 : ℝ) * bFull m by rw [mul_assoc, hbm_eq]]
    obtain ⟨hblo, hbhi⟩ := hbFull_bounds m hm1 hm2
    refine ⟨?_, ?_, hhi'⟩
    · linarith [show (2 / 5 : ℝ) * (0.99 / (m : ℝ)) = 0.396 / (m : ℝ) by ring]
    · linarith [show (1 / 2 : ℝ) * (1.01 / (m : ℝ)) = 0.505 / (m : ℝ) by ring]
  obtain ⟨ω, hω_lo, hω_hi, hd_one⟩ := tight_omega_bracket N hN dTilde
    (fun m h1 h2 => (hdT_bounds m h1 h2).1) (fun m h1 h2 => (hdT_bounds m h1 h2).2.1)
  have hω_gt1 : 1 < ω := by
    have h1 : (1 : ℝ) < Real.exp (1 / (2 * (N : ℝ))) := by
      linarith [Real.add_one_le_exp (1 / (2 * (N : ℝ))), show (0 : ℝ) < 1 / (2 * (N : ℝ)) by positivity]
    linarith
  have hω_pos : 0 < ω := by linarith
  have hω_lt_inv : ω < r₀⁻¹ := by
    have h1 : Real.exp (1 / (N : ℝ)) < Real.exp (1.5 / (N : ℝ)) :=
      Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (by norm_num) (by positivity))
    linarith
  -- Step 4: Convex-combination positivity core -> Gser = 1 - Aser with Aser[n] ∈ R_+ for n ≥ N+1
  obtain ⟨hDick_sum, hDick_eq, _⟩ := dickmanB_sum_eq_and_bound N (by omega) (c := 1) (by norm_num) hω_gt1 hω_hi
  set C_b : ℝ := 2 + (ω - 1) * Real.exp ((harmonicPoly N).eval ω)
  have hCb_lt_C1p : C_b < C1p := by
    have hH_le : (harmonicPoly N).eval ω ≤ 1 + Real.log (N : ℝ) + Real.exp 1 :=
      harmonicPoly_eval_le_one_add_log_add_exp N (by omega) ω hω_pos hω_hi
    have hω_sub : ω - 1 < Real.exp (1 / (N : ℝ)) * (1 / (N : ℝ)) :=
      lt_of_lt_of_le (sub_lt_sub_right hω_hi 1) (exp_sub_one_le_mul_exp (by positivity) le_rfl)
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hExpH : Real.exp ((harmonicPoly N).eval ω) ≤ (N : ℝ) * Real.exp (1 + Real.exp 1) := by
      have h1 : (N : ℝ) * Real.exp (1 + Real.exp 1) = Real.exp (1 + Real.log (N : ℝ) + Real.exp 1) := by
        rw [show 1 + Real.log (N : ℝ) + Real.exp 1 = Real.log (N : ℝ) + (1 + Real.exp 1) by ring,
          Real.exp_add (Real.log (N : ℝ)), Real.exp_log hNpos]
      rw [h1]; exact Real.exp_le_exp.mpr hH_le
    have hprod_lt : (ω - 1) * Real.exp ((harmonicPoly N).eval ω) < Real.exp (2 + Real.exp 1) := by
      calc
        (ω - 1) * Real.exp ((harmonicPoly N).eval ω)
            < (Real.exp (1 / (N : ℝ)) * (1 / (N : ℝ))) * ((N : ℝ) * Real.exp (1 + Real.exp 1)) := by
              have h1 := mul_lt_mul_of_pos_right hω_sub (Real.exp_pos ((harmonicPoly N).eval ω))
              have h2 := mul_le_mul_of_nonneg_left hExpH (by positivity : 0 ≤ Real.exp (1 / (N : ℝ)) * (1 / (N : ℝ)))
              linarith
        _ = Real.exp (1 / (N : ℝ) + 1 + Real.exp 1) := by
              have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
              rw [show Real.exp (1 / (N : ℝ)) * (1 / (N : ℝ)) * ((N : ℝ) * Real.exp (1 + Real.exp 1)) =
                Real.exp (1 / (N : ℝ)) * Real.exp (1 + Real.exp 1) by field_simp, ← Real.exp_add]
              congr 1; ring
        _ < Real.exp (2 + Real.exp 1) := by
              refine Real.exp_lt_exp.mpr ?_
              have : 1 / (N : ℝ) < 1 := (div_lt_one hNpos).mpr (by exact_mod_cast (by omega : 1 < N))
              linarith
    dsimp only [C_b, C1p]; linarith
  have hCb_pos : 0 < C_b := by
    dsimp only [C_b]; have := Real.exp_pos ((harmonicPoly N).eval ω); nlinarith
  have hH_small1 : weightedL1Norm H r₀ ≤ 1 / (200 * (N : ℝ)) := by
    refine le_trans hH_norm (one_div_le_one_div_of_le (by positivity) ?_)
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    calc (200 : ℝ) * (N : ℝ) ≤ (24 * 100) * (N : ℝ) := by linarith
      _ ≤ (24 * C1p) * (N : ℝ) := by gcongr
      _ = 24 * C1p * (N : ℝ) := by ring
  have hH_small2 : C_b * weightedL1Norm H r₀ < 1 / (24 * (N : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hH_norm hCb_pos.le
    have h2 : C_b * (1 / (24 * C1p * (N : ℝ))) < 1 / (24 * (N : ℝ)) := by
      have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
      rw [show C_b * (1 / (24 * C1p * (N : ℝ))) = (C_b / C1p) * (1 / (24 * (N : ℝ))) by field_simp]
      have hfrac : C_b / C1p < 1 := (div_lt_one hC1_pos).mpr hCb_lt_C1p
      nlinarith [show (0 : ℝ) < 1 / (24 * (N : ℝ)) by positivity]
    linarith
  obtain ⟨Gtilde, hGtilde_mul, hGtilde_0, hGtilde_van, hGtilde_pos⟩ :=
    convex_positivity_core N (by omega) r₀ ω C_b hr₀_pos hr₀_lt1 hω_gt1 hω_lt_inv hCb_pos
      hDick_sum hDick_eq.le H hH_van hH_summ hH_small1 hH_small2 dTilde hdT_supp
      (fun m h1 h2 => by
        have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        exact lt_trans (by positivity) (hdT_bounds m h1 h2).1)
      (fun m h1 h2 => (hdT_bounds m h1 h2).2.2) hd_one
  -- Unscale Gtilde back to Gser = scaleSeries lam₁ Gtilde, and put Aser = 1 - Gser!
  let d0 : Polynomial ℝ := ∑ m ∈ Finset.Icc (N + 1) (2 * N), Polynomial.C (d0c m) * Polynomial.X ^ m
  have hd0_coeff : ∀ m : ℕ, d0.coeff m = d0c m := by
    intro m
    simp only [d0, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    by_cases hm : m ∈ Finset.Icc (N + 1) (2 * N)
    · rw [Finset.sum_eq_single m]
      · simp
      · intro n _ hnm; simp [hnm.symm]
      · intro h; exact (h hm).elim
    · rw [Finset.mem_Icc] at hm
      rw [hd0c_supp m (by omega)]
      exact Finset.sum_eq_zero fun n hn => by
        rw [Finset.mem_Icc] at hn; simp [show m ≠ n by intro h; subst h; exact hm hn]
  set Gser : PowerSeries ℝ := scaleSeries lam₁ Gtilde
  set Aser : PowerSeries ℝ := 1 - Gser
  have hGser_mul_d0 : Gser * ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ) = F₀ := by
    have h1 := congrArg (scaleSeries lam₁) hGtilde_mul
    rw [scaleSeries_mul, ← hF₀_fac] at h1
    have hsc_inv : scaleSeries lam₁ (scaleSeries lam₁⁻¹ F₀) = F₀ := by
      ext m
      simp only [scaleSeries, PowerSeries.coeff_mk]
      rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hlam₁_pos.ne', one_pow, mul_one]
    rw [hsc_inv] at h1
    have hd_sc : scaleSeries lam₁ ((1 - ∑ m ∈ Finset.Icc (N + 1) (2 * N),
        Polynomial.C (dTilde m) * Polynomial.X ^ m : Polynomial ℝ) : PowerSeries ℝ) =
        ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ) := by
      ext m
      simp only [scaleSeries, PowerSeries.coeff_mk, Polynomial.coeff_coe, Polynomial.coeff_sub,
        Polynomial.coeff_one, hd0_coeff, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      by_cases hm0 : m = 0
      · subst hm0
        have hsum0 : ∑ x ∈ Finset.Icc (N + 1) (2 * N), (if (0 : ℕ) = x then dTilde x else 0) = 0 :=
          Finset.sum_eq_zero fun x hx => by rw [Finset.mem_Icc] at hx; simp [show 0 ≠ x by omega]
        simp [hsum0, hd0c_supp 0 (Or.inl (by omega))]
      · simp only [hm0, ↓reduceIte, zero_sub]
        by_cases hm : m ∈ Finset.Icc (N + 1) (2 * N)
        · rw [Finset.sum_eq_single m]
          · simp only [↓reduceIte, dTilde]
            have hc : lam₁⁻¹ ^ m * lam₁ ^ m = 1 := by rw [← mul_pow, inv_mul_cancel₀ hlam₁_pos.ne', one_pow]
            calc -(d0c m * lam₁⁻¹ ^ m) * lam₁ ^ m = -(d0c m * (lam₁⁻¹ ^ m * lam₁ ^ m)) := by ring
              _ = -d0c m := by rw [hc, mul_one]
          · intro n _ hnm; simp [hnm.symm]
          · intro h; exact (h hm).elim
        · rw [Finset.mem_Icc] at hm
          have hsum0 : ∑ x ∈ Finset.Icc (N + 1) (2 * N), (if m = x then dTilde x else 0) = 0 :=
            Finset.sum_eq_zero fun x hx => by
              rw [Finset.mem_Icc] at hx; simp [show m ≠ x by intro h; subst h; exact hm hx]
          rw [hsum0, neg_zero, zero_mul, hd0c_supp m (by omega), neg_zero]
    rw [hd_sc] at h1
    exact h1
  have hAser_eq : (1 - Aser) * (cyclePoly ks ws : PowerSeries ℝ) *
      ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ) = (qR : PowerSeries ℝ) := by
    have h1A : 1 - Aser = Gser := by dsimp only [Aser]; ring
    rw [h1A, mul_right_comm, hGser_mul_d0, hF₀_mul]
  have hAser_0 : PowerSeries.coeff 0 Aser = 0 := by
    simp [Aser, Gser, scaleSeries, hGtilde_0]
  have hAser_van : ∀ n : ℕ, 1 ≤ n → n ≤ N → PowerSeries.coeff n Aser = 0 := by
    intro n h1 h2; simp [Aser, Gser, scaleSeries, show n ≠ 0 by omega, hGtilde_van n h1 h2]
  have hAser_RPos : ∀ n : ℕ, N + 1 ≤ n → RPos R (PowerSeries.coeff n Aser) := by
    have hG_R : ∀ n : ℕ, PowerSeries.coeff n Gser ∈ R := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ihn =>
        have hc := congrArg (PowerSeries.coeff n) hGser_mul_d0
        rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => PowerSeries.coeff i Gser * PowerSeries.coeff j ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ)),
          Finset.sum_range_succ] at hc
        have hd0_0 : (1 - d0).coeff 0 = 1 := by simp [hd0_coeff, hd0c_supp 0 (Or.inl (by omega))]
        simp only [Nat.sub_self, Polynomial.coeff_coe, hd0_0, mul_one] at hc
        have hsum_R : ∑ i ∈ Finset.range n, PowerSeries.coeff i Gser * (1 - d0).coeff (n - i) ∈ R := by
          refine R.sum_mem fun i hi => R.mul_mem (ihn i (Finset.mem_range.mp hi)) ?_
          rw [Polynomial.coeff_sub, Polynomial.coeff_one, hd0_coeff]
          refine R.sub_mem (by split_ifs; exact R.one_mem; exact R.zero_mem) ?_
          by_cases hni : N + 1 ≤ n - i ∧ n - i ≤ 2 * N
          · exact (hd0c_in (n - i) hni.1 hni.2).1.1
          · rw [hd0c_supp (n - i) (by omega)]; exact R.zero_mem
        have heq : PowerSeries.coeff n Gser = PowerSeries.coeff n F₀ -
            ∑ i ∈ Finset.range n, PowerSeries.coeff i Gser * (1 - d0).coeff (n - i) := by linarith
        rw [heq]; exact R.sub_mem (hF₀_R n) hsum_R
    intro n hn
    have hmem : PowerSeries.coeff n Aser ∈ R := by
      simp only [Aser, map_sub, PowerSeries.coeff_one, show n ≠ 0 by omega, ↓reduceIte, zero_sub]
      exact R.neg_mem (hG_R n)
    have hpos : 0 < PowerSeries.coeff n Aser := by
      have h1 := hGtilde_pos n hn
      have h2 : 0 < -PowerSeries.coeff n Gtilde := by
        have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
        have : 0 < (-PowerSeries.coeff n Gtilde) * ω ^ n := lt_trans (by positivity) h1
        exact pos_of_mul_pos_left this (pow_nonneg hω_pos.le n)
      have hA_eq : PowerSeries.coeff n Aser = (-PowerSeries.coeff n Gtilde) * lam₁ ^ n := by
        simp [Aser, Gser, scaleSeries, show n ≠ 0 by omega]
      rw [hA_eq]; exact mul_pos h2 (pow_pos hlam₁_pos n)
    exact ⟨hmem, hpos⟩
  have hSR_bound : ((∑ j : Fin r, ks j : ℕ) : ℝ) ≤ 2 * (N : ℝ) ^ 2 + 4 * (k : ℝ) ^ 2 * (N : ℝ) ^ 2 / traceFloor Λ +
      576 * C1p * (k : ℝ) ^ 2 * (N : ℝ) * harmonicNum N * (∑ d ∈ Finset.Icc 1 N, r₀⁻¹ ^ (2 * d)) := by
    have hinv_min : ∀ d ∈ Finset.Icc 1 N,
        2 * (k : ℝ) / ε_ceil d ≤
          4 * (k : ℝ) ^ 2 * (N : ℝ) / traceFloor Λ +
          576 * C1p * (k : ℝ) ^ 2 * (N : ℝ) * harmonicNum N * r₀⁻¹ ^ (2 * d) := by
      intro d _
      dsimp only [ε_ceil]
      rcases le_total (traceFloor Λ / (2 * (k : ℝ) * (N : ℝ)))
          (r₀ ^ (2 * d) / (288 * C1p * (k : ℝ) * (N : ℝ) * harmonicNum N)) with hle | hge
      · rw [min_eq_left hle]
        have h1 : 2 * (k : ℝ) / (traceFloor Λ / (2 * (k : ℝ) * (N : ℝ))) =
            4 * (k : ℝ) ^ 2 * (N : ℝ) / traceFloor Λ := by field_simp; ring
        rw [h1]; linarith [show (0 : ℝ) ≤ 576 * C1p * (k : ℝ) ^ 2 * (N : ℝ) * harmonicNum N * r₀⁻¹ ^ (2 * d) by positivity]
      · rw [min_eq_right hge]
        have h1 : 2 * (k : ℝ) / (r₀ ^ (2 * d) / (288 * C1p * (k : ℝ) * (N : ℝ) * harmonicNum N)) =
            576 * C1p * (k : ℝ) ^ 2 * (N : ℝ) * harmonicNum N * r₀⁻¹ ^ (2 * d) := by
          rw [inv_pow]; field_simp [hr₀_pos.ne']; ring
        rw [h1]; linarith [show (0 : ℝ) ≤ 4 * (k : ℝ) ^ 2 * (N : ℝ) / traceFloor Λ by positivity]
    have hsum_3d : ∑ d ∈ Finset.Icc 1 N, 3 * (d : ℝ) ≤ 2 * (N : ℝ) ^ 2 := by
      have h1 : ∑ d ∈ Finset.Icc 1 N, (d : ℝ) ≤ (N : ℝ) * ((N : ℝ) + 1) / 2 := by
        have hnat : 2 * (∑ d ∈ Finset.Icc 1 N, d) = N * (N + 1) := by
          have hIcc : ∑ d ∈ Finset.Icc 1 N, d = ∑ d ∈ Finset.range (N + 1), d := by
            rw [Finset.sum_range_succ']
            simp only [add_zero]
            refine Finset.sum_bij (fun d _ => d - 1) ?_ ?_ ?_ ?_
            · intro d hd; rw [Finset.mem_Icc] at hd; rw [Finset.mem_range]; omega
            · intro a ha b hb h; rw [Finset.mem_Icc] at ha hb; omega
            · intro i hi; rw [Finset.mem_range] at hi; exact ⟨i + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
            · intro d hd; rw [Finset.mem_Icc] at hd; omega
          rw [hIcc, mul_comm 2, Finset.sum_range_id_mul_two]; simp [mul_comm]
        have hR' : (2 : ℝ) * ∑ d ∈ Finset.Icc 1 N, (d : ℝ) = (N : ℝ) * ((N : ℝ) + 1) := by
          have h := congrArg (Nat.cast (R := ℝ)) hnat
          push_cast at h
          exact h
        linarith
      rw [← Finset.mul_sum]
      have hN14 : (14 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hN0 : (0 : ℝ) ≤ (N : ℝ) := by linarith
      calc
        3 * ∑ d ∈ Finset.Icc 1 N, (d : ℝ) ≤ 3 * ((N : ℝ) * ((N : ℝ) + 1) / 2) := by linarith
        _ = (N : ℝ) * (3 * (N : ℝ) + 3) / 2 := by ring
        _ ≤ (N : ℝ) * (4 * (N : ℝ)) / 2 := by
            refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hN0) (by norm_num)
        _ = 2 * (N : ℝ) ^ 2 := by ring
    have hcard : (Finset.Icc 1 N).card = N := by simp
    calc
      ((∑ j : Fin r, ks j : ℕ) : ℝ) ≤ ∑ d ∈ Finset.Icc 1 N, (3 * (d : ℝ) + 2 * (k : ℝ) / ε_ceil d) := hSR_raw
      _ = (∑ d ∈ Finset.Icc 1 N, 3 * (d : ℝ)) + ∑ d ∈ Finset.Icc 1 N, (2 * (k : ℝ) / ε_ceil d) :=
          Finset.sum_add_distrib
      _ ≤ 2 * (N : ℝ) ^ 2 + ∑ d ∈ Finset.Icc 1 N,
            (4 * (k : ℝ) ^ 2 * (N : ℝ) / traceFloor Λ +
             576 * C1p * (k : ℝ) ^ 2 * (N : ℝ) * harmonicNum N * r₀⁻¹ ^ (2 * d)) :=
          add_le_add hsum_3d (Finset.sum_le_sum hinv_min)
      _ = 2 * (N : ℝ) ^ 2 + 4 * (k : ℝ) ^ 2 * (N : ℝ) ^ 2 / traceFloor Λ +
            576 * C1p * (k : ℝ) ^ 2 * (N : ℝ) * harmonicNum N * (∑ d ∈ Finset.Icc 1 N, r₀⁻¹ ^ (2 * d)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, hcard, nsmul_eq_mul, ← Finset.mul_sum]
          ring
  exact ⟨qR, lam₁, r, ks, ws, F₀, H, d0c, d0, ω, Gtilde, Aser,
    ⟨hq_map, hq_deg⟩, ⟨hlam₁_pos, hpr⟩, fun j => ⟨(hks j).1, (hks j).2.1⟩,
    fun j => (hws j).1, fun j => by rw [← hpr]; exact hws_ceil j, hdeg_w,
    ⟨hF₀_mul, hF₀_0, hF₀_van, hF₀_fac⟩, ⟨hH_van, hH_summ, hH_norm⟩,
    ⟨hd0_coeff, hd0c_supp, fun m h1 h2 => (hd0c_in m h1 h2).1⟩,
    ⟨hω_lo, hω_hi, hd_one, fun m h1 h2 => ⟨(hdT_bounds m h1 h2).1, (hdT_bounds m h1 h2).2.1⟩⟩,
    ⟨hGtilde_mul, hGtilde_0, rfl, hAser_eq, hAser_0, hAser_van, hAser_RPos⟩, hSR_bound⟩

private lemma mstar_rate_lt (N k : ℕ) (hN : 14 ≤ N) (hk : 2 ≤ k) (δ : ℝ) (hδ_pos : 0 < δ) :
    let η0 : ℝ := 1 / 373248
    let Mstar : ℕ := max (32 * N)
      ⌈(30 * (N : ℝ) / η0) *
        (12 + 4 * (k : ℝ) + ((k : ℝ) + 2) * Real.log (N : ℝ) + ((k : ℝ) - 1) * Real.log (1 / δ))⌉₊
    35000 * Real.exp (-(η0 * (Mstar : ℝ)) / (30 * (N : ℝ))) *
      (Real.exp ((k : ℝ) * (1 + Real.exp 1)) * (N : ℝ) ^ k) <
      δ ^ (k - 1) / (4 * (N : ℝ) ^ 2) := by
  dsimp only
  set η0 : ℝ := 1 / 373248
  set Mstar : ℕ := max (32 * N)
    ⌈(30 * (N : ℝ) / η0) *
      (12 + 4 * (k : ℝ) + ((k : ℝ) + 2) * Real.log (N : ℝ) + ((k : ℝ) - 1) * Real.log (1 / δ))⌉₊
  have hM_ge : (30 * (N : ℝ) / η0) *
      (12 + 4 * (k : ℝ) + ((k : ℝ) + 2) * Real.log (N : ℝ) + ((k : ℝ) - 1) * Real.log (1 / δ)) ≤ (Mstar : ℝ) := by
    refine le_trans (Nat.le_ceil _) ?_
    exact Nat.cast_le.mpr (le_max_right (32 * N) _)
  have hηM : 12 + 4 * (k : ℝ) + ((k : ℝ) + 2) * Real.log (N : ℝ) + ((k : ℝ) - 1) * Real.log (1 / δ) ≤
      η0 * (Mstar : ℝ) / (30 * (N : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hM_ge (show 0 ≤ η0 by dsimp only [η0]; positivity)
    have hη_ne : η0 ≠ 0 := by dsimp only [η0]; norm_num
    have h1 : η0 * (30 * (N : ℝ) / η0 *
        (12 + 4 * (k : ℝ) + ((k : ℝ) + 2) * Real.log (N : ℝ) + ((k : ℝ) - 1) * Real.log (1 / δ))) =
        (12 + 4 * (k : ℝ) + ((k : ℝ) + 2) * Real.log (N : ℝ) + ((k : ℝ) - 1) * Real.log (1 / δ)) * (30 * (N : ℝ)) := by
      field_simp
    linarith
  have h140k : (140000 : ℝ) < Real.exp 12 := by
    have he3 : (20 : ℝ) < Real.exp 3 := by
      have h1 : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      have hpow : (2.718 : ℝ) ^ 3 < (Real.exp 1) ^ 3 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
      rw [h3]; linarith [show (20 : ℝ) < (2.718 : ℝ) ^ 3 by norm_num]
    have h12 : Real.exp 12 = (Real.exp 3) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    have hpow : (20 : ℝ) ^ 4 < (Real.exp 3) ^ 4 := pow_lt_pow_left₀ he3 (by norm_num) (by norm_num)
    rw [h12]; linarith [show (140000 : ℝ) < (20 : ℝ) ^ 4 by norm_num]
  have h1e4 : (1 : ℝ) + Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  rw [lt_div_iff₀ (by positivity)]
  have hLHS_lt : 35000 * Real.exp (-(η0 * (Mstar : ℝ)) / (30 * (N : ℝ))) *
      (Real.exp ((k : ℝ) * (1 + Real.exp 1)) * (N : ℝ) ^ k) * (4 * (N : ℝ) ^ 2) <
      Real.exp 12 * Real.exp (-(η0 * (Mstar : ℝ)) / (30 * (N : ℝ))) *
      Real.exp (4 * (k : ℝ)) * (N : ℝ) ^ (k + 2) := by
    have h1 : (N : ℝ) ^ (k + 2) = (N : ℝ) ^ k * (N : ℝ) ^ 2 := pow_add _ k 2
    rw [h1]
    have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
    have hke : Real.exp ((k : ℝ) * (1 + Real.exp 1)) < Real.exp (4 * (k : ℝ)) :=
      Real.exp_lt_exp.mpr (by rw [mul_comm 4]; exact mul_lt_mul_of_pos_left h1e4 hkpos)
    have ha : 140000 * Real.exp ((k : ℝ) * (1 + Real.exp 1)) < Real.exp 12 * Real.exp (4 * (k : ℝ)) :=
      mul_lt_mul h140k hke.le (Real.exp_pos _) (Real.exp_pos _).le
    have hpos1 : 0 < Real.exp (-(η0 * (Mstar : ℝ)) / (30 * (N : ℝ))) * ((N : ℝ) ^ k * (N : ℝ) ^ 2) := by positivity
    calc
      35000 * Real.exp (-(η0 * (Mstar : ℝ)) / (30 * (N : ℝ))) *
          (Real.exp ((k : ℝ) * (1 + Real.exp 1)) * (N : ℝ) ^ k) * (4 * (N : ℝ) ^ 2)
          = (140000 * Real.exp ((k : ℝ) * (1 + Real.exp 1))) *
            (Real.exp (-(η0 * (Mstar : ℝ)) / (30 * (N : ℝ))) * ((N : ℝ) ^ k * (N : ℝ) ^ 2)) := by ring
      _ < (Real.exp 12 * Real.exp (4 * (k : ℝ))) *
            (Real.exp (-(η0 * (Mstar : ℝ)) / (30 * (N : ℝ))) * ((N : ℝ) ^ k * (N : ℝ) ^ 2)) :=
            mul_lt_mul_of_pos_right ha hpos1
      _ = Real.exp 12 * Real.exp (-(η0 * (Mstar : ℝ)) / (30 * (N : ℝ))) *
            Real.exp (4 * (k : ℝ)) * ((N : ℝ) ^ k * (N : ℝ) ^ 2) := by ring
  have hRHS_eq : Real.exp 12 * Real.exp (-(η0 * (Mstar : ℝ)) / (30 * (N : ℝ))) *
      Real.exp (4 * (k : ℝ)) * (N : ℝ) ^ (k + 2) ≤ δ ^ (k - 1) := by
    have hNk2 : (N : ℝ) ^ (k + 2) = Real.exp (((k : ℝ) + 2) * Real.log (N : ℝ)) := by
      rw [show ((k : ℝ) + 2) * Real.log (N : ℝ) = ((k + 2 : ℕ) : ℝ) * Real.log (N : ℝ) by push_cast; ring,
        Real.exp_nat_mul, Real.exp_log hNpos]
    have hδk : δ ^ (k - 1) = Real.exp (-(((k : ℝ) - 1) * Real.log (1 / δ))) := by
      rw [Real.log_div (by norm_num) hδ_pos.ne', Real.log_one, zero_sub, mul_neg, neg_neg,
        show ((k : ℝ) - 1) * Real.log δ = ((k - 1 : ℕ) : ℝ) * Real.log δ by
          rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one],
        Real.exp_nat_mul, Real.exp_log hδ_pos]
    rw [hNk2, hδk, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    rw [neg_div]
    linarith
  linarith

/-- Steps 5–6 of Section 4.2/4.3: renewal convolution identity, Lemma A.3 rate, `C_main` lower bound,
and strict positivity of `[t^n](P_m(t) A(t))` for all `n ≥ S_R + Mstar`. -/
private lemma size_bound_step5_6
    (R : Subring ℝ) {k : ℕ} (Λ : Fin k → ℂ) (hk : 2 ≤ k) (hBH : SatisfiesBH R Λ)
    (N : ℕ) (hN : 14 ≤ N) (r₀ δ : ℝ)
    (hr₀_pos : 0 < r₀) (hr₀_lt1 : r₀ < 1)
    (hτ_lt_r0 : secondaryRadius Λ / perronRoot Λ < r₀)
    (hr₀_br : Real.exp (1.5 / (N : ℝ)) < r₀⁻¹)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 - (secondaryRadius Λ / perronRoot Λ) / r₀)
    (qR : Polynomial ℝ) (hq_map : qR.map Complex.ofRealHom = qPoly Λ)
    (lam₁ : ℝ) (hlam₁_pos : 0 < lam₁) (hpr : perronRoot Λ = lam₁)
    (r : ℕ) (ks : Fin r → ℕ) (ws : Fin r → ℝ)
    (hks : ∀ j : Fin r, 1 ≤ ks j ∧ ks j ≤ N)
    (hws_pos : ∀ j : Fin r, 0 < ws j)
    (hws_ceil : ∀ j : Fin r, ws j * lam₁⁻¹ ^ (ks j) ≤
      r₀ ^ (2 * ks j) / (288 * (2 + Real.exp (2 + Real.exp 1)) * (k : ℝ) * (N : ℝ) * harmonicNum N))
    (hdeg_w : ∀ d : ℕ, 1 ≤ d → d ≤ N →
      (∑ j : Fin r, if ks j = d then ws j * lam₁⁻¹ ^ d else 0) ≤ (k : ℝ) / (d : ℝ))
    (F₀ H : PowerSeries ℝ)
    (hF₀_mul : F₀ * (cyclePoly ks ws : PowerSeries ℝ) = (qR : PowerSeries ℝ))
    (hF₀_0 : PowerSeries.coeff 0 F₀ = 1)
    (hF₀_van : ∀ n, 1 ≤ n → n ≤ N → PowerSeries.coeff n F₀ = 0)
    (hF₀_fac : scaleSeries lam₁⁻¹ F₀ = dickmanPhi N * (1 + H))
    (hH_van : ∀ s ≤ N, PowerSeries.coeff s H = 0)
    (hH_summ : Summable (fun s : ℕ => |PowerSeries.coeff s H| * r₀⁻¹ ^ s))
    (hH_norm : weightedL1Norm H r₀ ≤ 1 / (24 * (2 + Real.exp (2 + Real.exp 1)) * (N : ℝ)))
    (d0c : ℕ → ℝ) (hd0c_supp : ∀ m, m < N + 1 ∨ 2 * N < m → d0c m = 0)
    (ω : ℝ) (hω_lo : Real.exp (1 / (2 * (N : ℝ))) < ω) (hω_hi : ω < Real.exp (1 / (N : ℝ)))
    (hd_one : ∑ m ∈ Finset.Icc (N + 1) (2 * N), (d0c m * lam₁⁻¹ ^ m) * ω ^ m = 1)
    (hdT_bounds : ∀ m, N + 1 ≤ m → m ≤ 2 * N →
      (0.396 : ℝ) / (m : ℝ) < d0c m * lam₁⁻¹ ^ m ∧ d0c m * lam₁⁻¹ ^ m < (0.505 : ℝ) / (m : ℝ))
    (Gtilde Aser : PowerSeries ℝ)
    (hGtilde_mul : Gtilde * ((1 - ∑ m ∈ Finset.Icc (N + 1) (2 * N),
      Polynomial.C (d0c m * lam₁⁻¹ ^ m) * Polynomial.X ^ m : Polynomial ℝ) : PowerSeries ℝ) = dickmanPhi N * (1 + H))
    (hGtilde_0 : PowerSeries.coeff 0 Gtilde = 1)
    (hAser_def : Aser = 1 - scaleSeries lam₁ Gtilde)
    (hAser_0 : PowerSeries.coeff 0 Aser = 0)
    (hAser_van : ∀ n, 1 ≤ n → n ≤ N → PowerSeries.coeff n Aser = 0) :
    let η0 : ℝ := 1 / 373248
    let Mstar : ℕ := max (32 * N)
      ⌈(30 * (N : ℝ) / η0) *
        (12 + 4 * (k : ℝ) + ((k : ℝ) + 2) * Real.log (N : ℝ) + ((k : ℝ) - 1) * Real.log (1 / δ))⌉₊
    ∀ (m n : ℕ), (∑ j : Fin r, ks j) + Mstar ≤ n →
      let Pr : Polynomial ℝ := ∏ j : Fin r, if j.val < m then (1 - Polynomial.C (ws j) * Polynomial.X ^ (ks j)) else 1
      0 < PowerSeries.coeff n ((Pr : PowerSeries ℝ) * Aser) := by
  dsimp only
  set C1p : ℝ := 2 + Real.exp (2 + Real.exp 1)
  set η0 : ℝ := 1 / 373248
  set Mstar : ℕ := max (32 * N)
    ⌈(30 * (N : ℝ) / η0) *
      (12 + 4 * (k : ℝ) + ((k : ℝ) + 2) * Real.log (N : ℝ) + ((k : ℝ) - 1) * Real.log (1 / δ))⌉₊
  have hC1_gt100 : 100 < C1p := C1prime_gt_100
  obtain ⟨h_nz, ⟨i₀, lam₁', hlam₁'_pos, hΛi₀', hdom'⟩, _, _⟩ := hBH
  have hlam_eq : lam₁' = lam₁ := by rw [← hpr, perronRoot_eq_of_perron hlam₁'_pos hΛi₀' hdom']
  subst lam₁'
  obtain ⟨hρ_pos, _, hρ_le, _⟩ := secondaryRadius_spec hk h_nz hlam₁_pos hΛi₀' hdom'
  set ρ : ℝ := secondaryRadius Λ
  set τ : ℝ := ρ / lam₁
  have hτ_pos : 0 < τ := div_pos hρ_pos hlam₁_pos
  have hHN_ge1 : 1 ≤ harmonicNum N := by
    unfold harmonicNum
    have h1 : (1 : ℕ) ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr (by omega)
    simpa using Finset.single_le_sum (fun j _ => by positivity : ∀ j ∈ Finset.Icc 1 N, (0 : ℝ) ≤ 1 / (j : ℝ)) h1
  have hω_gt1 : 1 < ω := by
    have h1 : (1 : ℝ) < Real.exp (1 / (2 * (N : ℝ))) := by
      linarith [Real.add_one_le_exp (1 / (2 * (N : ℝ))), show (0 : ℝ) < 1 / (2 * (N : ℝ)) by positivity]
    linarith
  have hω_pos : 0 < ω := by linarith
  have hω_lt_inv : ω < r₀⁻¹ := by
    have h1 : Real.exp (1 / (N : ℝ)) < Real.exp (1.5 / (N : ℝ)) :=
      Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (by norm_num) (by positivity))
    linarith
  set μ : ℝ := lam₁ / ω
  have hμ_pos : 0 < μ := div_pos hlam₁_pos hω_pos
  have hμ_inv : μ⁻¹ = ω / lam₁ := by dsimp only [μ]; field_simp
  have hμ_gt_r0 : r₀ * lam₁ < μ := by
    dsimp only [μ]
    rw [lt_div_iff₀ hω_pos]
    have h1 : r₀ * ω < 1 := by
      calc r₀ * ω < r₀ * r₀⁻¹ := mul_lt_mul_of_pos_left hω_lt_inv hr₀_pos
        _ = 1 := mul_inv_cancel₀ hr₀_pos.ne'
    calc r₀ * lam₁ * ω = (r₀ * ω) * lam₁ := by ring
      _ < 1 * lam₁ := mul_lt_mul_of_pos_right h1 hlam₁_pos
      _ = lam₁ := one_mul _
  have hμ_gt_ρ : ρ < μ := by
    have hρ_lt_r0 : ρ < r₀ * lam₁ := by
      rw [hpr] at hτ_lt_r0; exact (div_lt_iff₀ hlam₁_pos).mp hτ_lt_r0
    linarith
  have hμ_lt_lam₁ : μ < lam₁ := by dsimp only [μ]; exact (div_lt_iff₀ hω_pos).mpr (by nlinarith)
  obtain ⟨hDick_sum, _, _⟩ := dickmanB_sum_eq_and_bound N (by omega) (c := 1) (by norm_num) hω_gt1 hω_hi
  set bFull : ℕ → ℝ := fun j => -PowerSeries.coeff j (dickmanPhi N * (1 + H))
  let dTilde : ℕ → ℝ := fun m => d0c m * lam₁⁻¹ ^ m
  have hdT_supp : ∀ m : ℕ, m < N + 1 ∨ 2 * N < m → dTilde m = 0 := fun m hm => by
    simp [dTilde, hd0c_supp m hm]
  set Gser : PowerSeries ℝ := scaleSeries lam₁ Gtilde
  let p : ℕ → ℝ := fun j => dTilde j * ω ^ j
  let y : ℕ → ℝ := fun m => μ⁻¹ ^ m * PowerSeries.coeff m Aser
  have hy_conv : ∀ m : ℕ,
      y m = ∑ j ∈ Finset.Icc (N + 1) m, (bFull j - dTilde j) * ω ^ j * renewalSeq N p (m - j) := by
    refine renewal_convolution_eq N p (fun j => (bFull j - dTilde j) * ω ^ j) y ?_ ?_
    · intro m hm
      rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hpos
      · simp [y, hAser_0]
      · simp [y, hAser_van m (by omega) hm]
    · intro m hm
      have hc := congrArg (PowerSeries.coeff m) hGtilde_mul
      set dPoly : Polynomial ℝ := ∑ j ∈ Finset.Icc (N + 1) (2 * N), Polynomial.C (dTilde j) * Polynomial.X ^ j
      have hdPoly_c : ∀ j, dPoly.coeff j = dTilde j := by
        intro j
        simp only [dPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
        by_cases hj : j ∈ Finset.Icc (N + 1) (2 * N)
        · rw [Finset.sum_eq_single j]
          · simp
          · intro x _ hxj; simp [hxj.symm]
          · intro h; exact (h hj).elim
        · rw [Finset.mem_Icc] at hj
          rw [hdT_supp j (by omega)]
          exact Finset.sum_eq_zero fun x hx => by
            rw [Finset.mem_Icc] at hx; simp [show j ≠ x by intro h; subst h; exact hj hx]
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => PowerSeries.coeff a Gtilde * PowerSeries.coeff b ((1 - dPoly : Polynomial ℝ) : PowerSeries ℝ))] at hc
      have hsum_d : ∑ a ∈ Finset.range (m + 1),
          PowerSeries.coeff a Gtilde * (1 - dPoly).coeff (m - a) =
          PowerSeries.coeff m Gtilde - dTilde m -
          ∑ j ∈ Finset.Icc (N + 1) (min m (2 * N)), dTilde j * (if m - j = 0 then 0 else PowerSeries.coeff (m - j) Gtilde) := by
        rw [Finset.sum_range_succ]
        have hsum_eq : ∑ i ∈ Finset.range m,
            PowerSeries.coeff i Gtilde * (1 - dPoly).coeff (m - i) =
            PowerSeries.coeff 0 Gtilde * (1 - dPoly).coeff m +
            ∑ i ∈ Finset.range (m - 1),
              PowerSeries.coeff (i + 1) Gtilde * (1 - dPoly).coeff (m - (i + 1)) := by
          obtain ⟨t, ht⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
          rw [ht, Finset.sum_range_succ', Nat.add_sub_cancel, add_comm]
          simp
        rw [hsum_eq]
        have h0c : (1 - dPoly).coeff 0 = 1 := by simp [hdPoly_c, hdT_supp 0 (Or.inl (by omega))]
        have hmc : (1 - dPoly).coeff m = -dTilde m := by
          rw [Polynomial.coeff_sub, Polynomial.coeff_one, hdPoly_c]; simp [show m ≠ 0 by omega]
        simp only [Nat.sub_self, h0c, mul_one, hGtilde_0, one_mul, hmc]
        have hmid : ∑ i ∈ Finset.range (m - 1),
            PowerSeries.coeff (i + 1) Gtilde * (1 - dPoly).coeff (m - (i + 1)) =
            -(∑ j ∈ Finset.Icc (N + 1) (min m (2 * N)), dTilde j * (if m - j = 0 then 0 else PowerSeries.coeff (m - j) Gtilde)) := by
          have h1 : ∑ i ∈ Finset.range (m - 1),
              PowerSeries.coeff (i + 1) Gtilde * (1 - dPoly).coeff (m - (i + 1)) =
              ∑ j ∈ Finset.Icc 1 (m - 1), PowerSeries.coeff (m - j) Gtilde * (-dTilde j) := by
            refine Finset.sum_bij (fun i _ => m - (i + 1)) ?_ ?_ ?_ ?_
            · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
            · intro a ha b hb h; rw [Finset.mem_range] at ha hb; omega
            · intro j hj; rw [Finset.mem_Icc] at hj
              exact ⟨m - j - 1, Finset.mem_range.mpr (by omega), by omega⟩
            · intro i hi; rw [Finset.mem_range] at hi
              have hsub : m - (m - (i + 1)) = i + 1 := by omega
              have hjne : m - (i + 1) ≠ 0 := by omega
              rw [hsub, Polynomial.coeff_sub, Polynomial.coeff_one, hdPoly_c]
              simp [hjne]
          have h2 : ∑ j ∈ Finset.Icc (N + 1) (min m (2 * N)),
              dTilde j * (if m - j = 0 then 0 else PowerSeries.coeff (m - j) Gtilde) =
              ∑ j ∈ Finset.Icc (N + 1) (min (m - 1) (2 * N)),
                dTilde j * PowerSeries.coeff (m - j) Gtilde := by
            symm
            refine Finset.sum_subset_zero_on_sdiff (Finset.Icc_subset_Icc_right (min_le_min_right _ (Nat.sub_le m 1))) ?_ ?_
            · intro j hj
              rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hj
              have hjm : j = m := by omega
              simp [hjm]
            · intro j hj
              rw [Finset.mem_Icc] at hj
              have hlt : j ≤ m - 1 := le_trans hj.2 (min_le_left _ _)
              simp [show m - j ≠ 0 by omega]
          rw [h1, h2, ← Finset.sum_neg_distrib]
          symm
          refine Finset.sum_subset_zero_on_sdiff
            (Finset.Icc_subset_Icc (by omega) (min_le_left _ _)) ?_ ?_
          · intro j hj
            rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hj
            have hsupp : j < N + 1 ∨ 2 * N < j := by omega
            simp [hdT_supp j hsupp]
          · intro j _; ring
        linarith [hmid]
      simp only [Polynomial.coeff_coe] at hc
      rw [hsum_d] at hc
      have hy_eq : ∀ s : ℕ, y s = if s = 0 then 0 else (-PowerSeries.coeff s Gtilde) * ω ^ s := by
        intro s
        rcases s with _ | s
        · simp [y, hAser_0]
        · simp only [Nat.succ_ne_zero, ↓reduceIte, y, hμ_inv, div_eq_mul_inv, mul_pow, hAser_def,
            Gser, scaleSeries, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_mk, zero_sub]
          have hinv : lam₁⁻¹ ^ (s + 1) * lam₁ ^ (s + 1) = 1 := by rw [← mul_pow, inv_mul_cancel₀ hlam₁_pos.ne', one_pow]
          calc
            ω ^ (s + 1) * lam₁⁻¹ ^ (s + 1) * -(PowerSeries.coeff (s + 1) Gtilde * lam₁ ^ (s + 1))
                = -(PowerSeries.coeff (s + 1) Gtilde) * ω ^ (s + 1) * (lam₁⁻¹ ^ (s + 1) * lam₁ ^ (s + 1)) := by ring
            _ = -PowerSeries.coeff (s + 1) Gtilde * ω ^ (s + 1) := by rw [hinv, mul_one]
      rw [hy_eq m]
      simp only [show m ≠ 0 by omega, ↓reduceIte]
      have hconv_sum : ∑ j ∈ Finset.Icc (N + 1) (min m (2 * N)), p j * y (m - j) =
          -(∑ j ∈ Finset.Icc (N + 1) (min m (2 * N)),
              dTilde j * (if m - j = 0 then 0 else PowerSeries.coeff (m - j) Gtilde)) * ω ^ m := by
        rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_Icc] at hj
        rw [hy_eq (m - j)]
        dsimp only [p]
        have hexp : ω ^ m = ω ^ j * ω ^ (m - j) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
        rw [hexp]
        split_ifs <;> ring
      rw [hconv_sum]
      dsimp only [bFull]
      have hmc_eq : -PowerSeries.coeff m Gtilde =
          (-PowerSeries.coeff m (dickmanPhi N * (1 + H)) - dTilde m) -
          ∑ j ∈ Finset.Icc (N + 1) (min m (2 * N)),
            dTilde j * (if m - j = 0 then 0 else PowerSeries.coeff (m - j) Gtilde) := by linarith
      rw [hmc_eq]; ring
  have hym_rate := lemma_A_3_ym_rate_proved N hN r₀ ω hr₀_pos hr₀_lt1 hω_lo hω_hi hr₀_br
    dTilde hdT_supp (fun j h1 h2 => (hdT_bounds j h1 h2).1) (fun j h1 h2 => (hdT_bounds j h1 h2).2)
    hd_one H hH_van hH_summ hH_norm y hy_conv
  dsimp only at hym_rate
  set EX : ℝ := ∑ j ∈ Finset.Icc (N + 1) (2 * N), (j : ℝ) * p j
  set Cmain : ℝ := EX⁻¹ * ∑' j : ℕ, if N + 1 ≤ j then (bFull j - dTilde j) * ω ^ j else 0
  have hEX_bounds : (N + 1 : ℝ) ≤ EX ∧ EX ≤ 2 * (N : ℝ) := by
    constructor
    · calc
        (N + 1 : ℝ) = (N + 1 : ℝ) * ∑ j ∈ Finset.Icc (N + 1) (2 * N), p j := by rw [hd_one, mul_one]
        _ = ∑ j ∈ Finset.Icc (N + 1) (2 * N), (N + 1 : ℝ) * p j := Finset.mul_sum ..
        _ ≤ EX := Finset.sum_le_sum fun j hj => by
            rw [Finset.mem_Icc] at hj
            have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
            have hp_nn : 0 ≤ p j := mul_nonneg (lt_trans (by positivity) (hdT_bounds j hj.1 hj.2).1).le (by positivity)
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj.1) hp_nn
    · calc
        EX ≤ ∑ j ∈ Finset.Icc (N + 1) (2 * N), (2 * (N : ℝ)) * p j := Finset.sum_le_sum fun j hj => by
            rw [Finset.mem_Icc] at hj
            have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
            have hp_nn : 0 ≤ p j := mul_nonneg (lt_trans (by positivity) (hdT_bounds j hj.1 hj.2).1).le (by positivity)
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj.2) hp_nn
        _ = 2 * (N : ℝ) * ∑ j ∈ Finset.Icc (N + 1) (2 * N), p j := (Finset.mul_sum ..).symm
        _ = 2 * (N : ℝ) := by rw [hd_one, mul_one]
  have hEX_pos : 0 < EX := by linarith [show (0 : ℝ) < (N + 1 : ℝ) by positivity]
  have hws_lt_μ : ∀ j : Fin r, ws j * μ⁻¹ ^ (ks j) < 1 := by
    intro j
    have h1 := hws_ceil j
    have h2 : ws j * lam₁⁻¹ ^ (ks j) < r₀ ^ (ks j) := by
      have hden : (1 : ℝ) < 288 * C1p * (k : ℝ) * (N : ℝ) * harmonicNum N := by
        have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hN14 : (14 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        calc (1 : ℝ) < 288 * 100 * 2 * 14 * 1 := by norm_num
          _ ≤ 288 * C1p * (k : ℝ) * (N : ℝ) * harmonicNum N := by gcongr
      have hpow : r₀ ^ (2 * ks j) ≤ r₀ ^ (ks j) :=
        pow_le_pow_of_le_one hr₀_pos.le hr₀_lt1.le (by omega)
      calc
        ws j * lam₁⁻¹ ^ (ks j) ≤ r₀ ^ (2 * ks j) / (288 * C1p * (k : ℝ) * (N : ℝ) * harmonicNum N) := h1
        _ < r₀ ^ (2 * ks j) / 1 := div_lt_div_of_pos_left (pow_pos hr₀_pos _) (by norm_num) hden
        _ ≤ r₀ ^ (ks j) := by simpa using hpow
    calc
      ws j * μ⁻¹ ^ (ks j) = (ws j * lam₁⁻¹ ^ (ks j)) * ω ^ (ks j) := by rw [hμ_inv, div_eq_inv_mul, mul_pow]; ring
      _ < r₀ ^ (ks j) * (r₀⁻¹) ^ (ks j) :=
          mul_lt_mul h2 (pow_lt_pow_left₀ hω_lt_inv hω_pos.le (by have := (hks j).1; omega)).le
            (pow_pos hω_pos _) (pow_pos hr₀_pos _).le
      _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ hr₀_pos.ne', one_pow]
  have hP_pos : 0 < (cyclePoly ks ws).eval (ω / lam₁) := by
    unfold cyclePoly
    rw [Polynomial.eval_prod]
    refine Finset.prod_pos fun j _ => ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, ← hμ_inv]
    linarith [hws_lt_μ j]
  have hCmain_eq : Cmain = -(qR.eval μ⁻¹) / ((cyclePoly ks ws).eval μ⁻¹ * EX) := by
    rw [hμ_inv]
    exact cmain_eval_identity N (by omega) lam₁ r₀ ω EX hlam₁_pos hr₀_pos hω_pos hω_lt_inv hEX_pos
      r ks ws qR F₀ H hF₀_mul hF₀_0 hF₀_van hF₀_fac hDick_sum hH_summ dTilde hdT_supp hd_one hP_pos
  have hqR_neg : qR.eval μ⁻¹ < 0 :=
    qR_eval_neg_of_between hlam₁_pos hΛi₀' hρ_pos hρ_le hμ_gt_ρ hμ_lt_lam₁ qR hq_map
  have hqR_lb : δ ^ (k - 1) / (2 * (N : ℝ)) < -qR.eval μ⁻¹ := by
    have hnorm_eq : -qR.eval μ⁻¹ = ‖((qR.eval μ⁻¹ : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg hqR_neg]
    have hevalC : ((qR.eval μ⁻¹ : ℝ) : ℂ) = (qPoly Λ).eval ((μ⁻¹ : ℝ) : ℂ) := by
      rw [← hq_map, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range,
        Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => by simp
    rw [hnorm_eq, hevalC]
    unfold qPoly
    rw [Polynomial.eval_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀), norm_mul, norm_prod]
    have hfac0 : ‖(1 - Polynomial.C (Λ i₀) * Polynomial.X).eval ((μ⁻¹ : ℝ) : ℂ)‖ = ω - 1 := by
      simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, hΛi₀']
      have hprod : (lam₁ : ℂ) * ((μ⁻¹ : ℝ) : ℂ) = (ω : ℂ) := by
        rw [← Complex.ofReal_mul, hμ_inv]; congr 1; field_simp [hlam₁_pos.ne']
      rw [hprod, show (1 : ℂ) - (ω : ℂ) = ((1 - ω : ℝ) : ℂ) by simp, Complex.norm_real,
        Real.norm_eq_abs, abs_of_neg (by linarith)]
      ring
    have hω_m1 : 1 / (2 * (N : ℝ)) < ω - 1 := by
      linarith [Real.add_one_le_exp (1 / (2 * (N : ℝ)))]
    have hfac_rest : ∀ j ∈ Finset.univ.erase i₀,
        δ < ‖(1 - Polynomial.C (Λ j) * Polynomial.X).eval ((μ⁻¹ : ℝ) : ℂ)‖ := by
      intro j hj
      simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      have h1 : 1 - ‖Λ j * ((μ⁻¹ : ℝ) : ℂ)‖ ≤ ‖(1 : ℂ) - Λ j * ((μ⁻¹ : ℝ) : ℂ)‖ := by
        have := norm_sub_norm_le (1 : ℂ) (Λ j * ((μ⁻¹ : ℝ) : ℂ)); simpa using this
      have h2 : ‖Λ j * ((μ⁻¹ : ℝ) : ℂ)‖ < τ / r₀ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hμ_pos.le), hμ_inv,
          div_eq_mul_inv]
        calc
          ‖Λ j‖ * (ω * lam₁⁻¹) = (‖Λ j‖ / lam₁) * ω := by ring
          _ ≤ τ * ω := mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (hρ_le j (Finset.ne_of_mem_erase hj)) hlam₁_pos.le) hω_pos.le
          _ < τ * r₀⁻¹ := mul_lt_mul_of_pos_left hω_lt_inv hτ_pos
          _ = τ / r₀ := (div_eq_mul_inv τ r₀).symm
      rw [hpr] at hδ_le
      linarith
    have hprod_ge : δ ^ (k - 1) ≤ ∏ j ∈ Finset.univ.erase i₀,
        ‖(1 - Polynomial.C (Λ j) * Polynomial.X).eval ((μ⁻¹ : ℝ) : ℂ)‖ := by
      have hcard : (Finset.univ.erase i₀).card = k - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
      calc
        δ ^ (k - 1) = ∏ _j ∈ Finset.univ.erase i₀, δ := by simp [hcard]
        _ ≤ _ := finset_prod_le_prod_nonneg _ _ _ (fun _ _ => hδ_pos.le) (fun j hj => (hfac_rest j hj).le)
    rw [hfac0]
    have h1 : δ ^ (k - 1) / (2 * (N : ℝ)) < (ω - 1) * δ ^ (k - 1) := by
      have hrew : δ ^ (k - 1) / (2 * (N : ℝ)) = (1 / (2 * (N : ℝ))) * δ ^ (k - 1) := by ring
      rw [hrew]
      exact mul_lt_mul_of_pos_right hω_m1 (pow_pos hδ_pos _)
    exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left hprod_ge (by linarith))
  have hMain_lb : ∀ m : ℕ,
      let Pr : Polynomial ℝ := ∏ j : Fin r, if j.val < m then (1 - Polynomial.C (ws j) * Polynomial.X ^ (ks j)) else 1
      δ ^ (k - 1) / (4 * (N : ℝ) ^ 2) < Pr.eval μ⁻¹ * Cmain := by
    intro m
    dsimp only
    set Pr : Polynomial ℝ := ∏ j : Fin r, if j.val < m then (1 - Polynomial.C (ws j) * Polynomial.X ^ (ks j)) else 1
    have hPr_ge : (cyclePoly ks ws).eval μ⁻¹ ≤ Pr.eval μ⁻¹ := by
      unfold cyclePoly
      rw [Polynomial.eval_prod, Polynomial.eval_prod]
      refine finset_prod_le_prod_nonneg Finset.univ _ _ (fun j _ => ?_) (fun j _ => ?_)
      · simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        linarith [hws_lt_μ j]
      · split_ifs
        · exact le_rfl
        · simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X]
          linarith [mul_pos (hws_pos j) (pow_pos (inv_pos.mpr hμ_pos) (ks j))]
    have hCmain_pos : 0 < Cmain := by
      rw [hCmain_eq]
      exact div_pos (by linarith) (mul_pos (hμ_inv ▸ hP_pos) hEX_pos)
    have hP_Cmain : (cyclePoly ks ws).eval μ⁻¹ * Cmain = (-qR.eval μ⁻¹) / EX := by
      rw [hCmain_eq]
      have hPne : (cyclePoly ks ws).eval μ⁻¹ ≠ 0 := (hμ_inv ▸ hP_pos).ne'
      rw [div_eq_mul_inv, mul_inv]
      calc
        (cyclePoly ks ws).eval μ⁻¹ * (-qR.eval μ⁻¹ * (((cyclePoly ks ws).eval μ⁻¹)⁻¹ * EX⁻¹))
            = ((cyclePoly ks ws).eval μ⁻¹ * ((cyclePoly ks ws).eval μ⁻¹)⁻¹) * (-qR.eval μ⁻¹ * EX⁻¹) := by ring
        _ = 1 * (-qR.eval μ⁻¹ * EX⁻¹) := by rw [mul_inv_cancel₀ hPne]
        _ = (-qR.eval μ⁻¹) / EX := by rw [one_mul, ← div_eq_mul_inv]
    calc
      δ ^ (k - 1) / (4 * (N : ℝ) ^ 2) = (δ ^ (k - 1) / (2 * (N : ℝ))) / (2 * (N : ℝ)) := by ring
      _ < (-qR.eval μ⁻¹) / (2 * (N : ℝ)) := div_lt_div_of_pos_right hqR_lb (by positivity)
      _ ≤ (-qR.eval μ⁻¹) / EX := div_le_div_of_nonneg_left (by linarith) hEX_pos hEX_bounds.2
      _ = (cyclePoly ks ws).eval μ⁻¹ * Cmain := hP_Cmain.symm
      _ ≤ Pr.eval μ⁻¹ * Cmain := mul_le_mul_of_nonneg_right hPr_ge hCmain_pos.le
  set SR : ℕ := ∑ j : Fin r, ks j
  intro m n hn
  set Pr : Polynomial ℝ := ∏ j : Fin r, if j.val < m then (1 - Polynomial.C (ws j) * Polynomial.X ^ (ks j)) else 1
  have hdeg_Pr : Pr.natDegree ≤ SR := by
    refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs
    · exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) (Polynomial.natDegree_C_mul_X_pow_le (ws j) (ks j)))
    · simp
  have hcoeff_id : μ⁻¹ ^ n * PowerSeries.coeff n ((Pr : PowerSeries ℝ) * Aser) =
      Pr.eval μ⁻¹ * Cmain +
      ∑ s ∈ Finset.range (Pr.natDegree + 1), Pr.coeff s * μ⁻¹ ^ s * (y (n - s) - Cmain) := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => PowerSeries.coeff a (Pr : PowerSeries ℝ) * PowerSeries.coeff b Aser)]
    have htrunc : ∑ a ∈ Finset.range (n + 1), Pr.coeff a * PowerSeries.coeff (n - a) Aser =
        ∑ s ∈ Finset.range (Pr.natDegree + 1), Pr.coeff s * PowerSeries.coeff (n - s) Aser := by
      symm
      refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono (by omega)) ?_ (fun _ _ => rfl)
      intro a ha
      rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at ha
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    simp only [Polynomial.coeff_coe]
    rw [htrunc, Finset.mul_sum, Polynomial.eval_eq_sum_range μ⁻¹, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.mem_range] at hs
    have hexp : μ⁻¹ ^ n = μ⁻¹ ^ s * μ⁻¹ ^ (n - s) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
    dsimp only [y]
    rw [hexp]; ring
  have herr_lt : |∑ s ∈ Finset.range (Pr.natDegree + 1), Pr.coeff s * μ⁻¹ ^ s * (y (n - s) - Cmain)| <
      δ ^ (k - 1) / (4 * (N : ℝ) ^ 2) := by
    have hM_32N : 32 * N ≤ Mstar := le_max_left _ _
    have hrate_M : 35000 * Real.exp (-(η0 * (Mstar : ℝ)) / (30 * (N : ℝ))) *
        (Real.exp ((k : ℝ) * (1 + Real.exp 1)) * (N : ℝ) ^ k) <
        δ ^ (k - 1) / (4 * (N : ℝ) ^ 2) :=
      mstar_rate_lt N k hN hk δ hδ_pos
    calc
      |∑ s ∈ Finset.range (Pr.natDegree + 1), Pr.coeff s * μ⁻¹ ^ s * (y (n - s) - Cmain)|
          ≤ ∑ s ∈ Finset.range (Pr.natDegree + 1), |Pr.coeff s * μ⁻¹ ^ s * (y (n - s) - Cmain)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s ∈ Finset.range (Pr.natDegree + 1),
            (|Pr.coeff s| * μ⁻¹ ^ s) * (35000 * Real.exp (-(η0 * (Mstar : ℝ)) / (30 * (N : ℝ)))) := by
            refine Finset.sum_le_sum fun s hs => ?_
            rw [Finset.mem_range] at hs
            rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hμ_pos.le) s)]
            have hns : 32 * N ≤ n - s := by omega
            have hns_M : Mstar ≤ n - s := by omega
            have h1 := hym_rate (n - s) hns
            have h2 : Real.exp (-(η0 * ((n - s : ℕ) : ℝ)) / (30 * (N : ℝ))) ≤
                Real.exp (-(η0 * (Mstar : ℝ)) / (30 * (N : ℝ))) := by
              refine Real.exp_le_exp.mpr ?_
              have hcast : (Mstar : ℝ) ≤ ((n - s : ℕ) : ℝ) := by exact_mod_cast hns_M
              refine div_le_div_of_nonneg_right ?_ (by positivity)
              dsimp only [η0]; linarith
            exact mul_le_mul_of_nonneg_left (le_trans h1 (mul_le_mul_of_nonneg_left h2 (by norm_num))) (by positivity)
      _ = 35000 * Real.exp (-(η0 * (Mstar : ℝ)) / (30 * (N : ℝ))) *
            ∑ s ∈ Finset.range (Pr.natDegree + 1), |Pr.coeff s| * μ⁻¹ ^ s := by
            rw [← Finset.sum_mul, mul_comm]
      _ ≤ 35000 * Real.exp (-(η0 * (Mstar : ℝ)) / (30 * (N : ℝ))) *
            (Real.exp ((k : ℝ) * (1 + Real.exp 1)) * (N : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left
              (prefix_poly_weighted_sum_le N k (by omega) lam₁ ω hlam₁_pos hω_gt1 hω_hi ks ws
                hks hws_pos hdeg_w m) (by positivity)
      _ < δ ^ (k - 1) / (4 * (N : ℝ) ^ 2) := hrate_M
  have hpos_scaled : 0 < μ⁻¹ ^ n * PowerSeries.coeff n ((Pr : PowerSeries ℝ) * Aser) := by
    rw [hcoeff_id]
    have := (abs_lt.mp herr_lt).1
    linarith [hMain_lb m]
  exact pos_of_mul_pos_right hpos_scaled (pow_nonneg (inv_nonneg.mpr hμ_pos.le) n)

/-- Main Section 4.2/4.3 realization core: parameterized on any valid `(r₀, N, δ)` and
`hsubdiv : SubdivTheorem`, constructs a primitive matrix `A` realizing `Λ` with exact
explicit bounds on `D = 3 S_R + 2 M_* + 6 N + 2 k - 3`. -/
theorem size_bound_realization_core (hsubdiv : SubdivTheorem)
    (R : Subring ℝ) (hR : R ≠ ⊥)
    {k : ℕ} (Λ : Fin k → ℂ) (hk : 2 ≤ k) (hBH : SatisfiesBH R Λ)
    (N : ℕ) (hN : 14 ≤ N) (r₀ δ : ℝ)
    (hr₀_pos : 0 < r₀) (hr₀_lt1 : r₀ < 1)
    (hτ_lt_r0 : secondaryRadius Λ / perronRoot Λ < r₀)
    (hr₀_br : Real.exp (1.5 / (N : ℝ)) < r₀⁻¹)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 - (secondaryRadius Λ / perronRoot Λ) / r₀)
    (hτ_cond :
      let C1p : ℝ := 2 + Real.exp (2 + Real.exp 1)
      let ratio : ℝ := (secondaryRadius Λ / perronRoot Λ) / r₀
      ratio ^ (N + 1) / (((N + 1 : ℕ) : ℝ) * (1 - ratio)) ≤ 1 / (144 * C1p * (k : ℝ) * (N : ℝ))) :
    let C1p : ℝ := 2 + Real.exp (2 + Real.exp 1)
    let η0 : ℝ := 1 / 373248
    let Mstar : ℕ := max (32 * N)
      ⌈(30 * (N : ℝ) / η0) *
        (12 + 4 * (k : ℝ) + ((k : ℝ) + 2) * Real.log (N : ℝ) + ((k : ℝ) - 1) * Real.log (1 / δ))⌉₊
    ∃ (D SR : ℕ) (A : Matrix (Fin D) (Fin D) ℝ),
      MatrixOverRNonneg R A ∧ IsPrimitive A ∧ HasNonzeroSpectrum A Λ ∧
      D = 3 * SR + 2 * Mstar + 6 * N + 2 * k - 3 ∧
      (SR : ℝ) ≤ 2 * (N : ℝ) ^ 2 + 4 * (k : ℝ) ^ 2 * (N : ℝ) ^ 2 / traceFloor Λ +
        576 * C1p * (k : ℝ) ^ 2 * (N : ℝ) * harmonicNum N * (∑ d ∈ Finset.Icc 1 N, r₀⁻¹ ^ (2 * d)) := by
  dsimp only
  set η0 : ℝ := 1 / 373248
  set Mstar : ℕ := max (32 * N)
    ⌈(30 * (N : ℝ) / η0) *
      (12 + 4 * (k : ℝ) + ((k : ℝ) + 2) * Real.log (N : ℝ) + ((k : ℝ) - 1) * Real.log (1 / δ))⌉₊
  have h_nz : ∀ j : Fin k, Λ j ≠ 0 := hBH.1
  obtain ⟨qR, lam₁, r, ks, ws, F₀, H, d0c, d0, ω, Gtilde, Aser,
    ⟨hq_map, hq_deg⟩, ⟨hlam₁_pos, hpr⟩, hks, hws, hws_ceil, hdeg_w,
    ⟨hF₀_mul, hF₀_0, hF₀_van, hF₀_fac⟩, ⟨hH_van, hH_summ, hH_norm⟩,
    ⟨hd0_coeff, hd0c_supp, hd0c_in⟩, ⟨hω_lo, hω_hi, hd_one, hdT_bounds⟩,
    ⟨hGtilde_mul, hGtilde_0, hAser_def, hAser_eq, hAser_0, hAser_van, hAser_RPos⟩, hSR_bound⟩ :=
    size_bound_step1_to_4 R hR Λ hk hBH N hN r₀ hr₀_pos hr₀_lt1 hτ_lt_r0 hr₀_br hτ_cond
  set SR : ℕ := ∑ j : Fin r, ks j
  have hPr_Aser_pos : ∀ (m n : ℕ), SR + Mstar ≤ n →
      let Pr : Polynomial ℝ := ∏ j : Fin r, if j.val < m then (1 - Polynomial.C (ws j) * Polynomial.X ^ (ks j)) else 1
      0 < PowerSeries.coeff n ((Pr : PowerSeries ℝ) * Aser) :=
    size_bound_step5_6 R Λ hk hBH N hN r₀ δ hr₀_pos hr₀_lt1 hτ_lt_r0 hr₀_br hδ_pos hδ_le
      qR hq_map lam₁ hlam₁_pos hpr r ks ws hks (fun j => (hws j).2) hws_ceil hdeg_w
      F₀ H hF₀_mul hF₀_0 hF₀_van hF₀_fac hH_van hH_summ hH_norm d0c hd0c_supp
      ω hω_lo hω_hi hd_one hdT_bounds Gtilde Aser hGtilde_mul hGtilde_0 hAser_def hAser_0 hAser_van
  -- Step 7: Set L = SR + 2N + Mstar + k, apply Lemma 4.1 + bidiag_det_from_zerosub + hsubdiv!
  set L : ℕ := SR + 2 * N + Mstar + k
  have hL_zerosub : max (2 * N) (qR.natDegree - SR) < L := by
    have : 1 ≤ Mstar := by have := le_max_left (32 * N) ⌈(30 * (N : ℝ) / η0) *
      (12 + 4 * (k : ℝ) + ((k : ℝ) + 2) * Real.log (N : ℝ) + ((k : ℝ) - 1) * Real.log (1 / δ))⌉₊; omega
    omega
  have hL_subdiv : max 2 (qR.natDegree + 1) ≤ L := by omega
  obtain ⟨_, _, hzs_tail⟩ := lemma_4_1_zerosub_proved qR N r L (by omega) ks ws d0
    (fun j hj => by rw [hd0_coeff]; exact hd0c_supp j hj) Aser hAser_0 hAser_eq
  have hprefR_eq : (fun m => ∑ j : Fin r, if j.val < m then ks j else 0) r = SR :=
    Finset.sum_congr rfl fun j _ => by simp [j.isLt]
  obtain ⟨hv0_van, hv0_formula⟩ := hzs_tail (by rwa [hprefR_eq])
  let prefS : ℕ → ℕ := fun m => ∑ j : Fin r, if j.val < m then ks j else 0
  let Rser : ℕ → PowerSeries ℝ := fun m =>
    PowerSeries.mk fun s =>
      PowerSeries.coeff (L + prefS m + s)
        ((∏ j : Fin r, if j.val < m then
            (1 - Polynomial.C (ws j) * Polynomial.X ^ (ks j)) else 1 : Polynomial ℝ) * Aser)
  let a : Polynomial ℝ := ∑ n ∈ Finset.Icc 1 (L - 1),
    Polynomial.C (PowerSeries.coeff n Aser) * Polynomial.X ^ n
  let vs : Fin r → Polynomial ℝ := fun j =>
    ∑ m ∈ Finset.range (ks j), Polynomial.C (PowerSeries.coeff m (Rser j.val)) * Polynomial.X ^ m
  let v0 : Polynomial ℝ :=
    ∑ m ∈ Finset.range (2 * N),
      Polynomial.C (PowerSeries.coeff m (((1 - d0 : Polynomial ℝ) : PowerSeries ℝ) * Rser r)) * Polynomial.X ^ m
  have hdet_eq : (bidiagIB L ks ws a vs v0 d0).det = qR :=
    bidiag_det_from_zerosub qR N r L (by omega) ks ws d0
      (fun j hj => by rw [hd0_coeff]; exact hd0c_supp j hj) Aser hAser_0 hAser_eq hL_zerosub
  have ha_coeff : ∀ m : ℕ, a.coeff m = if 1 ≤ m ∧ m ≤ L - 1 then PowerSeries.coeff m Aser else 0 := by
    intro m
    simp only [a, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    by_cases hm : m ∈ Finset.Icc 1 (L - 1)
    · rw [Finset.sum_eq_single m]
      · rw [Finset.mem_Icc] at hm; simp [hm]
      · intro n _ hnm; simp [hnm.symm]
      · intro h; exact (h hm).elim
    · rw [Finset.mem_Icc] at hm; simp only [hm, ↓reduceIte]
      exact Finset.sum_eq_zero fun n hn => by
        rw [Finset.mem_Icc] at hn; simp [show m ≠ n by intro h; subst h; exact hm hn]
  have ha_0 : a.coeff 0 = 0 := by simp [ha_coeff]
  have ha_deg : ∀ m, L ≤ m → a.coeff m = 0 := fun m hm => by simp [ha_coeff, show ¬ (1 ≤ m ∧ m ≤ L - 1) by omega]
  have ha_R : ∀ m, RNonneg R (a.coeff m) := by
    intro m; rw [ha_coeff]
    split_ifs with hm
    · by_cases hmN : m ≤ N
      · rw [hAser_van m hm.1 hmN]; exact ⟨R.zero_mem, le_rfl⟩
      · have h := hAser_RPos m (by omega); exact ⟨h.1, h.2.le⟩
    · exact ⟨R.zero_mem, le_rfl⟩
  have hPr_R : ∀ (m s : ℕ), PowerSeries.coeff s
      (((∏ j : Fin r, if j.val < m then (1 - Polynomial.C (ws j) * Polynomial.X ^ (ks j)) else 1 : Polynomial ℝ) : PowerSeries ℝ) * Aser) ∈ R := by
    intro m s
    have hP_in_R : ∀ (S : Finset (Fin r)) (n : ℕ),
        (∏ j ∈ S, if j.val < m then (1 - Polynomial.C (ws j) * Polynomial.X ^ (ks j)) else 1 : Polynomial ℝ).coeff n ∈ R := by
      classical
      intro S
      induction S using Finset.induction_on with
      | empty => intro n; rcases n with _ | n <;> simp [Polynomial.coeff_one, R.one_mem, R.zero_mem]
      | insert j S hj ihS =>
        intro n; rw [Finset.prod_insert hj, Polynomial.coeff_mul]
        refine R.sum_mem fun p _ => R.mul_mem ?_ (ihS p.2)
        split_ifs
        · rw [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_C_mul_X_pow]
          exact R.sub_mem (by split_ifs; exact R.one_mem; exact R.zero_mem)
            (by split_ifs; exact (hws j).1; exact R.zero_mem)
        · rcases p.1 with _ | n' <;> simp [Polynomial.coeff_one, R.one_mem, R.zero_mem]
    rw [PowerSeries.coeff_mul]
    refine R.sum_mem fun p _ => R.mul_mem (by simpa using hP_in_R Finset.univ p.1) ?_
    by_cases hp0 : p.2 = 0
    · rw [hp0, hAser_0]; exact R.zero_mem
    · by_cases hpN : p.2 ≤ N
      · rw [hAser_van p.2 (by omega) hpN]; exact R.zero_mem
      · exact (hAser_RPos p.2 (by omega)).1
  have hvs_deg : ∀ j m, ks j ≤ m → (vs j).coeff m = 0 := by
    intro j m hm
    simp only [vs, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    exact Finset.sum_eq_zero fun n hn => by rw [Finset.mem_range] at hn; simp [show m ≠ n by omega]
  have hvs_R : ∀ j m, RNonneg R ((vs j).coeff m) := by
    intro j m
    simp only [vs, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    by_cases hm : m < ks j
    · rw [Finset.sum_eq_single m]
      · simp only [↓reduceIte, Rser, PowerSeries.coeff_mk]
        exact ⟨hPr_R j.val _, (hPr_Aser_pos j.val (L + prefS j.val + m) (by omega)).le⟩
      · intro n _ hnm; simp [hnm.symm]
      · intro h; exact (h (Finset.mem_range.mpr hm)).elim
    · rw [Finset.sum_eq_zero fun n hn => by rw [Finset.mem_range] at hn; simp [show m ≠ n by omega]]
      exact ⟨R.zero_mem, le_rfl⟩
  have hv0_coeff : ∀ m : ℕ, v0.coeff m =
      if m < 2 * N then PowerSeries.coeff m (((1 - d0 : Polynomial ℝ) : PowerSeries ℝ) * Rser r) else 0 := by
    intro m
    simp only [v0, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    by_cases hm : m < 2 * N
    · rw [Finset.sum_eq_single m]
      · simp [hm]
      · intro n _ hnm; simp [hnm.symm]
      · intro h; exact (h (Finset.mem_range.mpr hm)).elim
    · simp only [hm, ↓reduceIte]
      exact Finset.sum_eq_zero fun n hn => by rw [Finset.mem_range] at hn; simp [show m ≠ n by omega]
  have hv0_pos_all : ∀ m : ℕ, m < 2 * N → RPos R (v0.coeff m) := by
    intro m hm
    rw [hv0_coeff]; simp only [hm, ↓reduceIte]; rw [hv0_formula m hm]
    have hne_s : (Finset.Icc (max (m + 1) (N + 1)) (2 * N)).Nonempty :=
      ⟨2 * N, Finset.mem_Icc.mpr (by omega)⟩
    have hP_r_eq : (∏ j : Fin r, if j.val < r then (1 - Polynomial.C (ws j) * Polynomial.X ^ (ks j)) else 1 : Polynomial ℝ) =
        cyclePoly ks ws := by
      unfold cyclePoly; refine Finset.prod_congr rfl fun j _ => by simp [j.isLt]
    have hpref_r : prefS r = SR := Finset.sum_congr rfl fun j _ => by simp [j.isLt]
    refine ⟨R.sum_mem fun j hj => ?_, Finset.sum_pos (fun j hj => ?_) hne_s⟩
    · rw [Finset.mem_Icc] at hj
      rw [hd0_coeff]
      refine R.mul_mem (hd0c_in j (by omega) hj.2).1 ?_
      rw [← hP_r_eq]; exact hPr_R r _
    · rw [Finset.mem_Icc] at hj
      rw [hd0_coeff]
      refine mul_pos (hd0c_in j (by omega) hj.2).2 ?_
      rw [← hP_r_eq]
      exact hPr_Aser_pos r (L + prefS r + m - j) (by omega)
  have hv0_deg : ∀ m, 2 * N ≤ m → v0.coeff m = 0 := fun m hm => by simp [hv0_coeff, show ¬ m < 2 * N by omega]
  have hv0_R : ∀ m, RNonneg R (v0.coeff m) := fun m => by
    by_cases hm : m < 2 * N
    · have h := hv0_pos_all m hm; exact ⟨h.1, h.2.le⟩
    · rw [hv0_deg m (by omega)]; exact ⟨R.zero_mem, le_rfl⟩
  have hv0_0 : 0 < v0.coeff 0 := (hv0_pos_all 0 (by omega)).2
  have hd0_0 : d0.coeff 0 = 0 := by rw [hd0_coeff]; exact hd0c_supp 0 (Or.inl (by omega))
  have hd0_deg : ∀ m, 2 * N < m → d0.coeff m = 0 := fun m hm => by rw [hd0_coeff]; exact hd0c_supp m (Or.inr hm)
  have hd0_R : ∀ m, RNonneg R (d0.coeff m) := fun m => by
    rw [hd0_coeff]
    by_cases hm : N + 1 ≤ m ∧ m ≤ 2 * N
    · have h := hd0c_in m hm.1 hm.2; exact ⟨h.1, h.2.le⟩
    · rw [hd0c_supp m (by omega)]; exact ⟨R.zero_mem, le_rfl⟩
  have hd0_top : 0 < d0.coeff (2 * N) := by rw [hd0_coeff]; exact (hd0c_in (2 * N) (by omega) le_rfl).2
  have hd0_prim : ∀ g : ℕ, (∀ d : ℕ, 0 < d0.coeff d → g ∣ d) → g ∣ 1 := by
    intro g hg
    have h1 : g ∣ (N + 1) := hg (N + 1) (by rw [hd0_coeff]; exact (hd0c_in (N + 1) le_rfl (by omega)).2)
    have h2 : g ∣ (N + 2) := hg (N + 2) (by rw [hd0_coeff]; exact (hd0c_in (N + 2) (by omega) (by omega)).2)
    have hsub := Nat.dvd_sub h2 h1
    simpa [show N + 2 - (N + 1) = 1 by omega] using hsub
  have hmax_edge : (max (L - 1) (2 * N) = L - 1 ∧ 0 < a.coeff (L - 1)) ∨
      (max (L - 1) (2 * N) = 2 * N ∧ 0 < v0.coeff (2 * N - 1)) := by
    left
    refine ⟨max_eq_left (by omega), ?_⟩
    rw [ha_coeff]; simp only [show 1 ≤ L - 1 ∧ L - 1 ≤ L - 1 by omega]
    exact (hAser_RPos (L - 1) (by omega)).2
  set D : ℕ := SR + L + max (L - 1) (2 * N) + 2 * N - 2
  obtain ⟨A, hA_R, hA_prim, hA_det, _, _⟩ :=
    hsubdiv R qR r L hL_subdiv ks ws (2 * N) (by omega)
      (fun j => (hks j).1) (fun j => by have := (hks j).2; omega)
      hws a vs v0 d0
      ha_0 ha_deg ha_R hvs_deg hvs_R hv0_deg hv0_R hv0_0 hd0_0 hd0_deg hd0_R hd0_top hd0_prim
      hmax_edge hdet_eq
  have hD_eq : D = 3 * SR + 2 * Mstar + 6 * N + 2 * k - 3 := by
    have hmax : max (L - 1) (2 * N) = L - 1 := max_eq_left (by omega)
    dsimp only [D, L] at hmax ⊢
    rw [hmax]; omega
  exact ⟨D, SR, A, hA_R, hA_prim, hasNonzeroSpectrum_of_charMatRecip_det A Λ h_nz qR hq_map hA_det,
    hD_eq, hSR_bound⟩

end BoyleHandelman.Proofs
