/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import BoyleHandelman.Proofs.Dickman
public import BoyleHandelman.Proofs.JLL
public import BoyleHandelman.Proofs.RenewalRate
import all BoyleHandelman.Defs.Basic
import all BoyleHandelman.Defs.Construction
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

public section

namespace BoyleHandelman.Proofs

open BoyleHandelman

/-! ### Part 1: Real reciprocal polynomial `qR` from `SatisfiesCoeffs R Λ` -/

private lemma prod_one_sub_coeff_eq {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ∀ m : ℕ,
      (∏ j ∈ s, (1 - Polynomial.C (f j) * Polynomial.X)).coeff m =
        if m ≤ s.card then (∏ j ∈ s, (Polynomial.X - Polynomial.C (f j))).coeff (s.card - m) else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro m
    rcases m with _ | m
    · simp
    · simp [Polynomial.coeff_one]
  | insert a s ha ih =>
    intro m
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    set Q := ∏ j ∈ s, (1 - Polynomial.C (f j) * Polynomial.X)
    set P := ∏ j ∈ s, (Polynomial.X - Polynomial.C (f j))
    have hLHS : ((1 - Polynomial.C (f a) * Polynomial.X) * Q).coeff m =
        Q.coeff m - if 1 ≤ m then f a * Q.coeff (m - 1) else 0 := by
      rw [sub_mul, one_mul, Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul]
      rcases m with _ | m
      · simp
      · simp [Polynomial.coeff_X_mul]
    have hRHS_coeff : ∀ r : ℕ, ((Polynomial.X - Polynomial.C (f a)) * P).coeff r =
        (if 1 ≤ r then P.coeff (r - 1) else 0) - f a * P.coeff r := by
      intro r
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      rcases r with _ | r
      · simp
      · simp [Polynomial.coeff_X_mul]
    rw [hLHS]
    by_cases hm : m ≤ s.card + 1
    · simp only [hm, ↓reduceIte, hRHS_coeff]
      by_cases hm0 : m = 0
      · subst hm0
        simp only [Nat.sub_zero, show ¬ 1 ≤ 0 by omega, ↓reduceIte, sub_zero, ih 0, Nat.zero_le]
        have hP_gt : P.coeff (s.card + 1) = 0 := by
          refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
          have hdeg : P.natDegree ≤ s.card := by
            refine le_trans (Polynomial.natDegree_prod_le s _) ?_
            have hle_sum : ∑ j ∈ s, (Polynomial.X - Polynomial.C (f j)).natDegree ≤ ∑ _j ∈ s, 1 :=
              Finset.sum_le_sum fun j _ => by simp
            simpa only [Finset.sum_const, smul_eq_mul, mul_one] using hle_sum
          omega
        simp [hP_gt, show 1 ≤ s.card + 1 by omega]
      · by_cases hms : m ≤ s.card
        · have h1 : 1 ≤ m := by omega
          have h2 : 1 ≤ s.card + 1 - m := by omega
          have hsub1 : s.card + 1 - m - 1 = s.card - m := by omega
          have hsub2 : s.card - (m - 1) = s.card + 1 - m := by omega
          simp only [h1, h2, ↓reduceIte, ih m, hms, ih (m - 1), show m - 1 ≤ s.card by omega,
            hsub1, hsub2]
        · have hmeq : m = s.card + 1 := by omega
          subst hmeq
          have h1 : 1 ≤ s.card + 1 := by omega
          have hnot : ¬ s.card + 1 ≤ s.card := by omega
          simp only [h1, hnot, ↓reduceIte, Nat.sub_self, show ¬ 1 ≤ 0 by omega, ih (s.card + 1),
            ih s.card, le_rfl, Nat.add_sub_cancel, zero_sub]
    · simp only [hm, ↓reduceIte]
      have h1 : ¬ m ≤ s.card := by omega
      have h2 : ¬ m - 1 ≤ s.card := by omega
      have h3 : 1 ≤ m := by omega
      simp [h1, h2, h3, ih m, ih (m - 1)]

lemma qR_of_satisfiesCoeffs (R : Subring ℝ) {k : ℕ} (Λ : Fin k → ℂ)
    (hCoeffs : SatisfiesCoeffs R Λ) :
    ∃ qR : Polynomial ℝ,
      qR.map Complex.ofRealHom = qPoly Λ ∧
      qR.coeff 0 = 1 ∧
      (∀ m : ℕ, qR.coeff m ∈ R) ∧
      qR.natDegree ≤ k := by
  have hq_mem : ∀ m : ℕ, ∃ c : ℝ, c ∈ R ∧ (qPoly Λ).coeff m = (c : ℂ) := by
    intro m
    unfold qPoly
    rw [prod_one_sub_coeff_eq Finset.univ Λ m]
    simp only [Finset.card_univ, Fintype.card_fin]
    by_cases hm : m ≤ k
    · simp only [hm, ↓reduceIte]
      exact hCoeffs (k - m)
    · simp only [hm, ↓reduceIte]
      exact ⟨0, R.zero_mem, by simp⟩
  choose c hcR hc_eq using hq_mem
  let qR : Polynomial ℝ := ∑ m ∈ Finset.range (k + 1), Polynomial.C (c m) * Polynomial.X ^ m
  have hqR_coeff : ∀ m : ℕ, qR.coeff m = if m ≤ k then c m else 0 := by
    intro m
    simp only [qR, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    by_cases hm : m ≤ k
    · simp only [hm, ↓reduceIte]
      rw [Finset.sum_eq_single m]
      · simp
      · intro b _ hb; simp [hb.symm]
      · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
    · simp only [hm, ↓reduceIte]
      refine Finset.sum_eq_zero fun b hb => ?_
      rw [Finset.mem_range] at hb; simp [show m ≠ b by omega]
  have hmap : qR.map Complex.ofRealHom = qPoly Λ := by
    ext m
    rw [Polynomial.coeff_map, hqR_coeff m]
    by_cases hm : m ≤ k
    · simp only [hm, ↓reduceIte, Complex.ofRealHom_eq_coe, hc_eq m]
    · simp only [hm, ↓reduceIte, map_zero]
      unfold qPoly
      rw [prod_one_sub_coeff_eq Finset.univ Λ m]
      simp [show ¬ m ≤ k by omega]
  have hq0 : qR.coeff 0 = 1 := by
    have h1 : ((qR.coeff 0 : ℝ) : ℂ) = (qPoly Λ).coeff 0 := by
      rw [← hmap, Polynomial.coeff_map]; rfl
    have h2 : (qPoly Λ).coeff 0 = 1 := by
      unfold qPoly
      rw [← Polynomial.constantCoeff_apply, map_prod]
      refine Finset.prod_eq_one fun j _ => by simp
    exact Complex.ofReal_injective (by rw [h1, h2, Complex.ofReal_one])
  refine ⟨qR, hmap, hq0, fun m => ?_, ?_⟩
  · rw [hqR_coeff m]; split_ifs; exact hcR m; exact R.zero_mem
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
    rw [hqR_coeff m]; simp [show ¬ m ≤ k by omega]

/-! ### Part 2: Exact `R_+`-splitting lemma -/

lemma split_RPos_bounded (R : Subring ℝ) (hR : R ≠ ⊥)
    {a ε : ℝ} (ha : RPos R a) (hε : 0 < ε) :
    let M : ℕ := max 2 (Nat.ceil (2 * a / ε))
    ∃ ws : Fin M → ℝ,
      (∀ i : Fin M, RPos R (ws i) ∧ ws i < ε) ∧
      ∑ i : Fin M, ws i = a := by
  dsimp only
  set M : ℕ := max 2 (Nat.ceil (2 * a / ε))
  have hM2 : 2 ≤ M := le_max_left 2 _
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have h2a_le : 2 * a / ε ≤ (M : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 2 _)
  have h2a_div_le : 2 * a / (M : ℝ) ≤ ε := by
    rw [div_le_iff₀ hM_pos]
    have h := (div_le_iff₀ hε).mp h2a_le
    linarith
  set δ : ℝ := a / (2 * (M : ℝ) ^ 2)
  have hδ_pos : 0 < δ := by have := ha.2; positivity
  have hlo_pos : 0 < a / (M : ℝ) - δ := by
    have h1 : δ < a / (2 * (M : ℝ)) := by
      dsimp only [δ]
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hM1 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 1 < M)
      have hMlt : 2 * (M : ℝ) < 2 * (M : ℝ) ^ 2 := by nlinarith
      exact mul_lt_mul_of_pos_left hMlt ha.2
    linarith [show a / (M : ℝ) - a / (2 * (M : ℝ)) = a / (2 * (M : ℝ)) by ring,
      show (0 : ℝ) < a / (2 * (M : ℝ)) by have := ha.2; positivity]
  have h_pick : ∀ i : Fin (M - 1), ∃ w : ℝ, RPos R w ∧ a / (M : ℝ) - δ < w ∧ w < a / (M : ℝ) + δ :=
    fun _ => rpos_dense_local R hR (a / (M : ℝ) - δ) (a / (M : ℝ) + δ) hlo_pos (by linarith)
  choose w_init hw_R hw_lo hw_hi using h_pick
  let ws : Fin M → ℝ := fun i =>
    if h : i.val < M - 1 then w_init ⟨i.val, h⟩
    else a - ∑ j : Fin (M - 1), w_init j
  have hsum : ∑ i : Fin M, ws i = a := by
    have hlast : (⟨M - 1, by omega⟩ : Fin M) ∈ Finset.univ := Finset.mem_univ _
    rw [← Finset.add_sum_erase _ _ hlast]
    have hlast_val : ws ⟨M - 1, by omega⟩ = a - ∑ j : Fin (M - 1), w_init j := by
      simp [ws]
    have hrest : ∑ i ∈ Finset.univ.erase (⟨M - 1, by omega⟩ : Fin M), ws i = ∑ j : Fin (M - 1), w_init j := by
      refine Finset.sum_bij (fun i hi => ⟨i.val, by
        rw [Finset.mem_erase] at hi
        have hne : i.val ≠ M - 1 := fun h => hi.1 (Fin.ext h)
        omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ _ i₂ _ h
        have hv : i₁.val = i₂.val := @congrArg (Fin (M - 1)) ℕ _ _ Fin.val h
        exact Fin.ext hv
      · intro j _
        refine ⟨⟨j.val, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, by ext; rfl⟩
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      · intro i hi
        rw [Finset.mem_erase] at hi
        have hlt : i.val < M - 1 := by
          have hne : i.val ≠ M - 1 := fun h => hi.1 (Fin.ext h)
          omega
        simp [ws, hlt]
    rw [hlast_val, hrest]; ring
  refine ⟨ws, ?_, hsum⟩
  intro i
  by_cases hi : i.val < M - 1
  · simp only [ws, hi, ↓reduceDIte]
    refine ⟨hw_R ⟨i.val, hi⟩, ?_⟩
    have hδ_lt : δ < a / (M : ℝ) := by
      dsimp only [δ]
      rw [div_lt_div_iff₀ (by positivity) hM_pos]
      have hM1 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 1 < M)
      have hMlt : (M : ℝ) < 2 * (M : ℝ) ^ 2 := by nlinarith
      exact mul_lt_mul_of_pos_left hMlt ha.2
    have h2a : 2 * a / (M : ℝ) = a / (M : ℝ) + a / (M : ℝ) := by ring
    have hlt : a / (M : ℝ) + δ < 2 * a / (M : ℝ) := by linarith
    linarith [hw_hi ⟨i.val, hi⟩]
  · simp only [ws, hi, ↓reduceDIte]
    have hmem : a - ∑ j : Fin (M - 1), w_init j ∈ R :=
      R.sub_mem ha.1 (R.sum_mem fun j _ => (hw_R j).1)
    have hsum_lo : ((M - 1 : ℕ) : ℝ) * (a / (M : ℝ) - δ) < ∑ j : Fin (M - 1), w_init j := by
      have hne : (Finset.univ : Finset (Fin (M - 1))).Nonempty :=
        Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
      calc
        ((M - 1 : ℕ) : ℝ) * (a / (M : ℝ) - δ)
            = ∑ _j : Fin (M - 1), (a / (M : ℝ) - δ) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ < ∑ j : Fin (M - 1), w_init j := Finset.sum_lt_sum_of_nonempty hne fun j _ => hw_lo j
    have hsum_hi : ∑ j : Fin (M - 1), w_init j < ((M - 1 : ℕ) : ℝ) * (a / (M : ℝ) + δ) := by
      have hne : (Finset.univ : Finset (Fin (M - 1))).Nonempty :=
        Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
      calc
        ∑ j : Fin (M - 1), w_init j
            < ∑ _j : Fin (M - 1), (a / (M : ℝ) + δ) := Finset.sum_lt_sum_of_nonempty hne fun j _ => hw_hi j
        _ = ((M - 1 : ℕ) : ℝ) * (a / (M : ℝ) + δ) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hM1_cast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hM1_δ : ((M - 1 : ℕ) : ℝ) * δ < a / (2 * (M : ℝ)) := by
      rw [hM1_cast]
      dsimp only [δ]
      have h1 : ((M : ℝ) - 1) * (a / (2 * (M : ℝ) ^ 2)) = (((M : ℝ) - 1) / (M : ℝ)) * (a / (2 * (M : ℝ))) := by
        field_simp
      rw [h1]
      have hfrac : ((M : ℝ) - 1) / (M : ℝ) < 1 := (div_lt_one hM_pos).mpr (by linarith)
      have ha2 : 0 < a / (2 * (M : ℝ)) := by have := ha.2; positivity
      nlinarith
    have ha_split : a - ((M - 1 : ℕ) : ℝ) * (a / (M : ℝ)) = a / (M : ℝ) := by
      rw [hM1_cast]; field_simp; ring
    have hpos : 0 < a - ∑ j : Fin (M - 1), w_init j := by
      have h1 : a - ((M - 1 : ℕ) : ℝ) * (a / (M : ℝ) + δ) = a / (M : ℝ) - ((M - 1 : ℕ) : ℝ) * δ := by
        linarith [ha_split]
      have ha2 : 0 < a / (2 * (M : ℝ)) := by have := ha.2; positivity
      linarith [show a / (M : ℝ) = 2 * (a / (2 * (M : ℝ))) by ring]
    have hlt_ε : a - ∑ j : Fin (M - 1), w_init j < ε := by
      have h1 : a - ((M - 1 : ℕ) : ℝ) * (a / (M : ℝ) - δ) = a / (M : ℝ) + ((M - 1 : ℕ) : ℝ) * δ := by
        linarith [ha_split]
      have hlt2 : a / (M : ℝ) + a / (2 * (M : ℝ)) < 2 * a / (M : ℝ) := by
        have ha2 : 0 < a / (2 * (M : ℝ)) := by have := ha.2; positivity
        linarith [show 2 * a / (M : ℝ) = a / (M : ℝ) + 2 * (a / (2 * (M : ℝ))) by ring]
      linarith
    exact ⟨⟨hmem, hpos⟩, hlt_ε⟩

/-! ### Part 3: Degree-adaptive cycle peeling induction (Section 4.2) -/

/-- Exact degree-adaptive cycle peeling up to order `N` with arbitrary per-degree scaled ceiling
`ε_ceil : ℕ → ℝ` satisfying `k * ε_ceil d ≤ M_+ / (2 N)` for `1 ≤ d ≤ N`. -/
theorem adaptive_peeling (R : Subring ℝ) (hR : R ≠ ⊥)
    {k : ℕ} (Λ : Fin k → ℂ) (hk : 2 ≤ k) (hBH : SatisfiesBH R Λ)
    (qR : Polynomial ℝ) (hq : qR.map Complex.ofRealHom = qPoly Λ)
    (hq0 : qR.coeff 0 = 1) (hqR : ∀ m : ℕ, qR.coeff m ∈ R)
    (N : ℕ) (hN : 1 ≤ N)
    (ε_ceil : ℕ → ℝ)
    (hε_pos : ∀ d : ℕ, 1 ≤ d → d ≤ N → 0 < ε_ceil d)
    (hε_le1 : ∀ d : ℕ, 1 ≤ d → d ≤ N → ε_ceil d ≤ 1)
    (hε_M : ∀ d : ℕ, 1 ≤ d → d ≤ N → (k : ℝ) * ε_ceil d ≤ traceFloor Λ / (2 * (N : ℝ))) :
    let lam₁ := perronRoot Λ
    ∃ (r : ℕ) (ks : Fin r → ℕ) (ws : Fin r → ℝ) (F₀ : PowerSeries ℝ),
      (∀ j : Fin r, 1 ≤ ks j ∧ ks j ≤ N ∧ 0 < (powerTrace Λ (ks j)).re) ∧
      (∀ j : Fin r, RPos R (ws j) ∧ ws j * lam₁⁻¹ ^ (ks j) < ε_ceil (ks j)) ∧
      F₀ * (cyclePoly ks ws : PowerSeries ℝ) = (qR : PowerSeries ℝ) ∧
      PowerSeries.coeff 0 F₀ = 1 ∧
      (∀ n : ℕ, 1 ≤ n → n ≤ N → PowerSeries.coeff n F₀ = 0) ∧
      (∀ n : ℕ, PowerSeries.coeff n F₀ ∈ R) ∧
      (∑ j : Fin r, ws j * lam₁⁻¹ ^ (ks j) ≤ (k : ℝ) * harmonicNum N) ∧
      (((∑ j : Fin r, ks j : ℕ) : ℝ) ≤ ∑ d ∈ Finset.Icc 1 N, (3 * (d : ℝ) + 2 * (k : ℝ) / ε_ceil d)) ∧
      (∀ d : ℕ, 1 ≤ d → d ≤ N →
        (∑ j : Fin r, if ks j = d then ws j * lam₁⁻¹ ^ d else 0) ≤ (k : ℝ) / (d : ℝ)) := by
  dsimp only
  have hBH_orig := hBH
  obtain ⟨h_nz, ⟨i₀, lam₁, hlam₁_pos, hΛi₀, hdom⟩, _, hTr⟩ := hBH
  have hpr : perronRoot Λ = lam₁ := perronRoot_eq_of_perron hlam₁_pos hΛi₀ hdom
  rw [hpr]
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  -- Helper: (powerTrace Λ m).re ≤ k * lam₁^m for all m ≥ 1
  have hsn_le_k : ∀ m : ℕ, 1 ≤ m → (powerTrace Λ m).re ≤ (k : ℝ) * lam₁ ^ m := by
    intro m _
    calc
      (powerTrace Λ m).re ≤ ‖powerTrace Λ m‖ := Complex.re_le_norm _
      _ ≤ ∑ j : Fin k, ‖(Λ j) ^ m‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin k, lam₁ ^ m := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [norm_pow]
            have hnorm_le : ‖Λ j‖ ≤ lam₁ := by
              by_cases hj : j = i₀
              · rw [hj, hΛi₀, Complex.norm_real, Real.norm_of_nonneg hlam₁_pos.le]
              · exact (hdom j hj).le
            exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le m
      _ = (k : ℝ) * lam₁ ^ m := by simp
  -- Induction invariant up to step n ≤ N
  suffices hind : ∀ n : ℕ, n ≤ N →
      ∃ (r : ℕ) (ks : Fin r → ℕ) (ws : Fin r → ℝ) (F₀ : PowerSeries ℝ),
        (∀ j : Fin r, 1 ≤ ks j ∧ ks j ≤ n ∧ 0 < (powerTrace Λ (ks j)).re) ∧
        (∀ j : Fin r, RPos R (ws j) ∧ ws j * lam₁⁻¹ ^ (ks j) < ε_ceil (ks j)) ∧
        F₀ * (cyclePoly ks ws : PowerSeries ℝ) = (qR : PowerSeries ℝ) ∧
        PowerSeries.coeff 0 F₀ = 1 ∧
        (∀ m : ℕ, 1 ≤ m → m ≤ n → PowerSeries.coeff m F₀ = 0) ∧
        (∀ m : ℕ, PowerSeries.coeff m F₀ ∈ R) ∧
        (∀ m : ℕ, 1 ≤ m → (powerTrace Λ m).re = 0 → cyclePowerTrace ks ws m = 0) ∧
        (∀ m : ℕ, n < m → m ≤ N → 0 < (powerTrace Λ m).re →
          cyclePowerTrace ks ws m ≤ ((n : ℝ) / (2 * (N : ℝ))) * (powerTrace Λ m).re) ∧
        (∑ j : Fin r, ws j * lam₁⁻¹ ^ (ks j) ≤ (k : ℝ) * harmonicNum n) ∧
        (((∑ j : Fin r, ks j : ℕ) : ℝ) ≤ ∑ d ∈ Finset.Icc 1 n, (3 * (d : ℝ) + 2 * (k : ℝ) / ε_ceil d)) ∧
        (∀ d : ℕ, 1 ≤ d → d ≤ n →
          (∑ j : Fin r, if ks j = d then ws j * lam₁⁻¹ ^ d else 0) ≤ (k : ℝ) / (d : ℝ)) by
    obtain ⟨r, ks, ws, F₀, h1, h2, h3, h4, h5, h6, _, _, h9, h10, h11⟩ := hind N le_rfl
    exact ⟨r, ks, ws, F₀, h1, h2, h3, h4, h5, h6, h9, h10, h11⟩
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨0, Fin.elim0, Fin.elim0, (qR : PowerSeries ℝ), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j; exact j.elim0
    · intro j; exact j.elim0
    · simp [cyclePoly]
    · simp [hq0]
    · intro m h1 h2; omega
    · intro m; simp [hqR m]
    · intro m _ _; simp [cyclePowerTrace]
    · intro m _ _ _; simp [cyclePowerTrace]
    · simp [harmonicNum]
    · simp
    · intro d h1 h2; omega
  | succ n ih =>
    intro hnN
    obtain ⟨r, ks, ws, F₀, hks, hws, hmul, hF0, hvan, hFR, htr0, htr_le, hsum_w, hsum_k, hdeg_w⟩ :=
      ih (by omega)
    -- Compute ξ := coeff (n + 1) F₀ ∈ R via formal log-derivative
    set ξ : ℝ := PowerSeries.coeff (n + 1) F₀
    have hξR : ξ ∈ R := hFR (n + 1)
    have hξ_eq : -(((n + 1 : ℕ) : ℝ) * ξ) = (powerTrace Λ (n + 1)).re - cyclePowerTrace ks ws (n + 1) := by
      set F₀C : PowerSeries ℂ := F₀.map Complex.ofRealHom
      set PC : PowerSeries ℂ := (((cyclePoly ks ws).map Complex.ofRealHom : Polynomial ℂ) : PowerSeries ℂ)
      have hF₀P : F₀C * PC = (qPoly Λ : PowerSeries ℂ) := by
        have h1 := congrArg (PowerSeries.map Complex.ofRealHom) hmul
        rw [map_mul] at h1
        have hPcoe : (cyclePoly ks ws : PowerSeries ℝ).map Complex.ofRealHom = PC := by ext m; simp [PC]
        have hqcoe : (qR : PowerSeries ℝ).map Complex.ofRealHom = (qPoly Λ : PowerSeries ℂ) := by
          rw [← hq]; ext m; simp
        rwa [hPcoe, hqcoe] at h1
      have hPC_unit : IsUnit PC := by
        rw [PowerSeries.isUnit_iff_constantCoeff]
        have hP0 : (cyclePoly ks ws).coeff 0 = 1 := by
          unfold cyclePoly
          rw [← Polynomial.constantCoeff_apply, map_prod]
          refine Finset.prod_eq_one fun j _ => ?_
          rw [Polynomial.constantCoeff_apply, Polynomial.coeff_sub, Polynomial.coeff_one_zero,
            Polynomial.coeff_C_mul_X_pow]
          simp [show 0 ≠ ks j by have := (hks j).1; omega]
        have : PowerSeries.constantCoeff PC = 1 := by rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [PC, hP0]
        rw [this]; exact isUnit_one
      set diffT : PowerSeries ℂ :=
        PowerSeries.mk fun m => if 1 ≤ m then powerTrace Λ m - (cyclePowerTrace ks ws m : ℂ) else 0
      have hF₀C_logd : -PowerSeries.X * PowerSeries.derivative F₀C = F₀C * diffT := by
        have hqD := neg_X_mul_deriv_qPoly Λ
        have hPD := neg_X_mul_deriv_cyclePoly ks ws (fun j => (hks j).1)
        rw [← hF₀P, powerSeries_deriv_mul] at hqD
        have hcomb : (-PowerSeries.X * PowerSeries.derivative F₀C) * PC = (F₀C * diffT) * PC := by
          have hsd : PowerSeries.mk (fun m => if 1 ≤ m then powerTrace Λ m else 0) -
              PowerSeries.mk (fun m => if 1 ≤ m then (cyclePowerTrace ks ws m : ℂ) else 0) = diffT := by
            ext m; simp only [map_sub, PowerSeries.coeff_mk, diffT]; split_ifs <;> ring
          calc
            (-PowerSeries.X * PowerSeries.derivative F₀C) * PC
                = -PowerSeries.X * (PowerSeries.derivative F₀C * PC + F₀C * PowerSeries.derivative PC) -
                  F₀C * (-PowerSeries.X * PowerSeries.derivative PC) := by ring
            _ = F₀C * PC * PowerSeries.mk (fun m => if 1 ≤ m then powerTrace Λ m else 0) -
                F₀C * (PC * PowerSeries.mk (fun m => if 1 ≤ m then (cyclePowerTrace ks ws m : ℂ) else 0)) := by
                  rw [hqD, hPD]
            _ = (F₀C * (PowerSeries.mk (fun m => if 1 ≤ m then powerTrace Λ m else 0) -
                  PowerSeries.mk (fun m => if 1 ≤ m then (cyclePowerTrace ks ws m : ℂ) else 0))) * PC := by ring
            _ = (F₀C * diffT) * PC := by rw [hsd]
        exact hPC_unit.mul_right_cancel hcomb
      have hdiff_van : ∀ m : ℕ, m ≤ n → PowerSeries.coeff m diffT = 0 := by
        intro m
        induction m using Nat.strong_induction_on with
        | h m ihm =>
          intro hm
          rcases m with _ | m
          · simp [diffT]
          · have hL0 : PowerSeries.coeff (m + 1) (-PowerSeries.X * PowerSeries.derivative F₀C) = 0 := by
              rw [neg_mul, map_neg, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
              have : PowerSeries.coeff (m + 1) F₀C = 0 := by simp [F₀C, hvan (m + 1) (by omega) hm]
              simp [this]
            have hR := congrArg (PowerSeries.coeff (m + 1)) hF₀C_logd
            rw [hL0, PowerSeries.coeff_mul,
              Finset.Nat.sum_antidiagonal_eq_sum_range_succ
                (fun i j => PowerSeries.coeff i F₀C * PowerSeries.coeff j diffT),
              Finset.sum_range_succ'] at hR
            have hrest : ∑ i ∈ Finset.range (m + 1),
                PowerSeries.coeff (i + 1) F₀C * PowerSeries.coeff (m + 1 - (i + 1)) diffT = 0 :=
              Finset.sum_eq_zero fun i hi => by
                rw [Finset.mem_range] at hi; rw [ihm (m + 1 - (i + 1)) (by omega) (by omega), mul_zero]
            have hF0' : PowerSeries.coeff 0 F₀C = 1 := by simp [F₀C, hF0]
            rw [hrest, zero_add, Nat.sub_zero, hF0', one_mul] at hR
            exact hR.symm
      -- Now take coeff (n + 1) of hF₀C_logd!
      have hC := congrArg (PowerSeries.coeff (n + 1)) hF₀C_logd
      have hLHS_C : PowerSeries.coeff (n + 1) (-PowerSeries.X * PowerSeries.derivative F₀C) =
          -(((n + 1 : ℕ) : ℂ) * (ξ : ℂ)) := by
        rw [neg_mul, map_neg, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
        simp only [F₀C, PowerSeries.coeff_map, Complex.ofRealHom_eq_coe, ξ]
        push_cast; ring
      have hRHS_C : PowerSeries.coeff (n + 1) (F₀C * diffT) =
          powerTrace Λ (n + 1) - (cyclePowerTrace ks ws (n + 1) : ℂ) := by
        rw [PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => PowerSeries.coeff i F₀C * PowerSeries.coeff j diffT),
          Finset.sum_range_succ']
        have hrest : ∑ i ∈ Finset.range (n + 1),
            PowerSeries.coeff (i + 1) F₀C * PowerSeries.coeff (n + 1 - (i + 1)) diffT = 0 :=
          Finset.sum_eq_zero fun i hi => by
            rw [Finset.mem_range] at hi; rw [hdiff_van (n + 1 - (i + 1)) (by omega), mul_zero]
        have hF0' : PowerSeries.coeff 0 F₀C = 1 := by simp [F₀C, hF0]
        rw [hrest, zero_add, Nat.sub_zero, hF0', one_mul]
        simp [diffT]
      rw [hLHS_C, hRHS_C] at hC
      have hre := congrArg Complex.re hC
      simpa using hre
    -- Split cases on (powerTrace Λ (n + 1)).re = 0 vs > 0
    obtain ⟨s_val, hs_nn, hs_eq⟩ := hTr.1 (n + 1) (by omega)
    have hre_val : (powerTrace Λ (n + 1)).re = s_val := by rw [hs_eq, Complex.ofReal_re]
    rcases eq_or_lt_of_le hs_nn with hs0 | hs_pos
    · -- Case 1: s_{n+1} = 0 => ξ = 0, keep (r, ks, ws, F₀) unchanged!
      have hre0 : (powerTrace Λ (n + 1)).re = 0 := by linarith
      have htr_n1 : cyclePowerTrace ks ws (n + 1) = 0 := htr0 (n + 1) (by omega) hre0
      have hξ0 : ξ = 0 := by
        rw [hre0, htr_n1, sub_self] at hξ_eq
        have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        nlinarith
      refine ⟨r, ks, ws, F₀,
        fun j => ⟨(hks j).1, by have := (hks j).2.1; omega, (hks j).2.2⟩,
        hws, hmul, hF0, ?_, hFR, htr0, ?_, ?_, ?_, ?_⟩
      · intro m hm1 hm2
        rcases eq_or_lt_of_le hm2 with rfl | hlt
        · exact hξ0
        · exact hvan m hm1 (by omega)
      · intro m hm1 hm2 hmpos
        have h1 := htr_le m (by omega) hm2 hmpos
        have hmono : ((n : ℝ) / (2 * (N : ℝ))) ≤ (((n + 1 : ℕ) : ℝ) / (2 * (N : ℝ))) :=
          div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ n) (by positivity)
        exact le_trans h1 (mul_le_mul_of_nonneg_right hmono hmpos.le)
      · have hH_mono : harmonicNum n ≤ harmonicNum (n + 1) := by
          unfold harmonicNum
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => by rw [Finset.mem_Icc] at hj ⊢; omega)
            (fun j _ _ => by positivity)
        exact le_trans hsum_w (mul_le_mul_of_nonneg_left hH_mono (Nat.cast_nonneg k))
      · refine le_trans hsum_k ?_
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => by rw [Finset.mem_Icc] at hd ⊢; omega)
          (fun d hd _ => by
            rw [Finset.mem_Icc] at hd
            have := hε_pos d hd.1 (by omega)
            positivity)
      · intro d hd1 hd2
        rcases eq_or_lt_of_le hd2 with rfl | hlt
        · have hzero : ∑ j : Fin r, (if ks j = n + 1 then ws j * lam₁⁻¹ ^ (n + 1) else 0) = 0 :=
            Finset.sum_eq_zero fun j _ => by simp [show ks j ≠ n + 1 by have := (hks j).2.1; omega]
          rw [hzero]; positivity
        · exact hdeg_w d hd1 (by omega)
    · -- Case 2: s_{n+1} > 0 => peel a = -ξ > 0 into M factors of degree n + 1!
      have hre_pos : 0 < (powerTrace Λ (n + 1)).re := by linarith
      have htr_lt : cyclePowerTrace ks ws (n + 1) ≤ ((n : ℝ) / (2 * (N : ℝ))) * (powerTrace Λ (n + 1)).re :=
        htr_le (n + 1) (by omega) hnN hre_pos
      have hres_pos : 0 < (powerTrace Λ (n + 1)).re - cyclePowerTrace ks ws (n + 1) := by
        have hfrac : (n : ℝ) / (2 * (N : ℝ)) < 1 := by
          rw [div_lt_one (by positivity)]
          have hnN_R : (n : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : n < N)
          linarith
        nlinarith
      set a : ℝ := -ξ
      have ha_eq : ((n + 1 : ℕ) : ℝ) * a = (powerTrace Λ (n + 1)).re - cyclePowerTrace ks ws (n + 1) := by
        dsimp only [a]; linarith
      have ha_pos : 0 < a := by
        have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        nlinarith
      have ha_RPos : RPos R a := ⟨R.neg_mem hξR, ha_pos⟩
      have htr_nn : 0 ≤ cyclePowerTrace ks ws (n + 1) := by
        unfold cyclePowerTrace
        refine Finset.sum_nonneg fun j _ => ?_
        split_ifs
        · exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hws j).1.2.le _)
        · exact le_rfl
      have ha_tilde_le : a * lam₁⁻¹ ^ (n + 1) ≤ (k : ℝ) / ((n + 1 : ℕ) : ℝ) := by
        have h1 : ((n + 1 : ℕ) : ℝ) * a ≤ (k : ℝ) * lam₁ ^ (n + 1) := by
          linarith [hsn_le_k (n + 1) (by omega)]
        have h2 : ((n + 1 : ℕ) : ℝ) * (a * lam₁⁻¹ ^ (n + 1)) ≤ (k : ℝ) := by
          calc
            ((n + 1 : ℕ) : ℝ) * (a * lam₁⁻¹ ^ (n + 1))
                = (((n + 1 : ℕ) : ℝ) * a) * lam₁⁻¹ ^ (n + 1) := by ring
            _ ≤ ((k : ℝ) * lam₁ ^ (n + 1)) * lam₁⁻¹ ^ (n + 1) :=
                  mul_le_mul_of_nonneg_right h1 (pow_nonneg (inv_nonneg.mpr hlam₁_pos.le) _)
            _ = (k : ℝ) * (lam₁ * lam₁⁻¹) ^ (n + 1) := by rw [mul_pow]; ring
            _ = (k : ℝ) := by rw [mul_inv_cancel₀ hlam₁_pos.ne', one_pow, mul_one]
        exact (le_div_iff₀' (by positivity)).mpr h2
      -- Split a over R_+ with ceiling ε_new := ε_ceil (n + 1) * lam₁^(n + 1)
      set ε_new : ℝ := ε_ceil (n + 1) * lam₁ ^ (n + 1)
      have hε_new_pos : 0 < ε_new := mul_pos (hε_pos (n + 1) (by omega) hnN) (pow_pos hlam₁_pos _)
      set M : ℕ := max 2 (Nat.ceil (2 * a / ε_new))
      obtain ⟨w_new, hw_new_prop, hw_new_sum⟩ := split_RPos_bounded R hR ha_RPos hε_new_pos
      -- Build new (r + M, ks', ws', F₀')
      let ks' : Fin (r + M) → ℕ := Fin.append ks (fun _ : Fin M => n + 1)
      let ws' : Fin (r + M) → ℝ := Fin.append ws w_new
      let Q_new : Polynomial ℝ := ∏ i : Fin M, (1 - Polynomial.C (w_new i) * Polynomial.X ^ (n + 1))
      have hQ_const : PowerSeries.constantCoeff (Q_new : PowerSeries ℝ) = 1 := by
        rw [Polynomial.constantCoeff_coe, ← Polynomial.constantCoeff_apply, map_prod]
        refine Finset.prod_eq_one fun i _ => ?_
        rw [Polynomial.constantCoeff_apply, Polynomial.coeff_sub, Polynomial.coeff_one_zero,
          Polynomial.coeff_C_mul_X_pow]
        simp
      have hQ_unit : IsUnit (Q_new : PowerSeries ℝ) := by
        rw [PowerSeries.isUnit_iff_constantCoeff, hQ_const]; exact isUnit_one
      obtain ⟨uQ, huQ⟩ := hQ_unit
      set F₀' : PowerSeries ℝ := F₀ * (uQ⁻¹ : (PowerSeries ℝ)ˣ)
      have hP'_eq : cyclePoly ks' ws' = cyclePoly ks ws * Q_new := by
        unfold cyclePoly Q_new
        rw [Fin.prod_univ_add]
        simp [ks', ws']
      have hmul' : F₀' * (cyclePoly ks' ws' : PowerSeries ℝ) = (qR : PowerSeries ℝ) := by
        rw [hP'_eq, Polynomial.coe_mul]
        dsimp only [F₀']
        calc
          F₀ * ↑uQ⁻¹ * ((cyclePoly ks ws : PowerSeries ℝ) * (Q_new : PowerSeries ℝ))
              = (F₀ * (cyclePoly ks ws : PowerSeries ℝ)) * (↑uQ⁻¹ * ↑uQ) := by rw [huQ]; ring
          _ = (qR : PowerSeries ℝ) := by rw [hmul, Units.inv_mul, mul_one]
      have hF0'_mul_Q : F₀' * (Q_new : PowerSeries ℝ) = F₀ := by
        dsimp only [F₀']; rw [mul_assoc, ← huQ, Units.inv_mul, mul_one]
      -- Coefficients of Q_new up to degree n + 1: 1 at 0, 0 on 1..n, -a at n + 1!
      have hQ_coeffs :
          Q_new.coeff 0 = 1 ∧
          (∀ m : ℕ, 1 ≤ m → m ≤ n → Q_new.coeff m = 0) ∧
          Q_new.coeff (n + 1) = -a ∧
          (∀ m : ℕ, Q_new.coeff m ∈ R) := by
        -- Prove for any Finset s : Finset (Fin M)
        have hgen : ∀ s : Finset (Fin M),
            let Qs := ∏ i ∈ s, (1 - Polynomial.C (w_new i) * Polynomial.X ^ (n + 1))
            Qs.coeff 0 = 1 ∧
            (∀ m : ℕ, 1 ≤ m → m ≤ n → Qs.coeff m = 0) ∧
            Qs.coeff (n + 1) = -(∑ i ∈ s, w_new i) ∧
            (∀ m : ℕ, Qs.coeff m ∈ R) := by
          classical
          intro s
          induction s using Finset.induction_on with
          | empty =>
            refine ⟨by simp, fun m hm1 _ => by simp [Polynomial.coeff_one, show m ≠ 0 by omega],
              by simp [Polynomial.coeff_one], fun m => by
                rcases m with _ | m <;> simp [Polynomial.coeff_one, R.one_mem, R.zero_mem]⟩
          | insert i s hi ihs =>
            dsimp only at ihs ⊢
            rw [Finset.prod_insert hi, Finset.sum_insert hi]
            set Qs := ∏ j ∈ s, (1 - Polynomial.C (w_new j) * Polynomial.X ^ (n + 1))
            have hmul_c : ∀ m : ℕ, ((1 - Polynomial.C (w_new i) * Polynomial.X ^ (n + 1)) * Qs).coeff m =
                Qs.coeff m - if n + 1 ≤ m then w_new i * Qs.coeff (m - (n + 1)) else 0 := by
              intro m
              rw [sub_mul, one_mul, Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul,
                Polynomial.coeff_X_pow_mul']
              split_ifs <;> simp
            refine ⟨?_, ?_, ?_, ?_⟩
            · rw [hmul_c 0]; simp [ihs.1]
            · intro m hm1 hmn
              rw [hmul_c m, ihs.2.1 m hm1 hmn]; simp [show ¬ n + 1 ≤ m by omega]
            · rw [hmul_c (n + 1), ihs.2.2.1, Nat.sub_self, ihs.1]; simp; ring
            · intro m
              rw [hmul_c m]
              refine R.sub_mem (ihs.2.2.2 m) ?_
              split_ifs
              · exact R.mul_mem (hw_new_prop i).1.1 (ihs.2.2.2 _)
              · exact R.zero_mem
        have hgu := hgen Finset.univ
        rw [hw_new_sum] at hgu
        exact hgu
      -- Deduce F₀' coeff 0 = 1, coeff m = 0 on 1..n+1, coeff m ∈ R!
      have hF0'_0 : PowerSeries.coeff 0 F₀' = 1 := by
        have h := congrArg (PowerSeries.coeff 0) hF0'_mul_Q
        rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, hQ_const, mul_one,
          ← PowerSeries.coeff_zero_eq_constantCoeff, hF0] at h
        exact h
      have hF0'_van : ∀ m : ℕ, 1 ≤ m → m ≤ n + 1 → PowerSeries.coeff m F₀' = 0 := by
        intro m
        induction m using Nat.strong_induction_on with
        | h m ihm =>
          intro hm1 hm2
          obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
          have h := congrArg (PowerSeries.coeff (m' + 1)) hF0'_mul_Q
          rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => PowerSeries.coeff i F₀' * PowerSeries.coeff j (Q_new : PowerSeries ℝ)),
            Finset.sum_range_succ, Finset.sum_range_succ'] at h
          simp only [Nat.sub_self, Polynomial.coeff_coe, hQ_coeffs.1, mul_one, Nat.sub_zero,
            hF0'_0, one_mul] at h
          have hmid : ∑ i ∈ Finset.range m',
              PowerSeries.coeff (i + 1) F₀' * Q_new.coeff (m' + 1 - (i + 1)) = 0 :=
            Finset.sum_eq_zero fun i hi => by
              rw [Finset.mem_range] at hi
              rw [ihm (i + 1) (by omega) (by omega) (by omega), zero_mul]
          rw [hmid, zero_add] at h
          by_cases hlt : m' + 1 ≤ n
          · rw [hQ_coeffs.2.1 (m' + 1) (by omega) hlt, hvan (m' + 1) (by omega) hlt, zero_add] at h
            exact h
          · have heq : m' + 1 = n + 1 := by omega
            rw [heq, hQ_coeffs.2.2.1] at h
            have hF_n1 : PowerSeries.coeff (n + 1) F₀ = ξ := rfl
            show PowerSeries.coeff (m' + 1) F₀' = 0
            rw [heq]
            dsimp only [a] at h
            linarith
      have hF0'_R : ∀ m : ℕ, PowerSeries.coeff m F₀' ∈ R := by
        intro m
        induction m using Nat.strong_induction_on with
        | h m ihm =>
          have h := congrArg (PowerSeries.coeff m) hF0'_mul_Q
          rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => PowerSeries.coeff i F₀' * PowerSeries.coeff j (Q_new : PowerSeries ℝ)),
            Finset.sum_range_succ] at h
          simp only [Nat.sub_self, Polynomial.coeff_coe, hQ_coeffs.1, mul_one] at h
          have hsum_R : ∑ i ∈ Finset.range m, PowerSeries.coeff i F₀' * Q_new.coeff (m - i) ∈ R :=
            R.sum_mem fun i hi => R.mul_mem (ihm i (Finset.mem_range.mp hi)) (hQ_coeffs.2.2.2 _)
          have heq : PowerSeries.coeff m F₀' = PowerSeries.coeff m F₀ -
              ∑ i ∈ Finset.range m, PowerSeries.coeff i F₀' * Q_new.coeff (m - i) := by linarith
          rw [heq]
          exact R.sub_mem (hFR m) hsum_R
      -- Cycle power trace of (ks', ws') = old + new
      have htr_split : ∀ m : ℕ,
          cyclePowerTrace ks' ws' m =
            cyclePowerTrace ks ws m +
            (if (n + 1) ∣ m then ((n + 1 : ℕ) : ℝ) * ∑ i : Fin M, (w_new i) ^ (m / (n + 1)) else 0) := by
        intro m
        unfold cyclePowerTrace
        rw [Fin.sum_univ_add]
        congr 1
        · refine Finset.sum_congr rfl fun j _ => by simp [ks', ws']
        · by_cases hdiv : (n + 1) ∣ m
          · simp only [ks', ws', Fin.append_right, hdiv, ↓reduceIte, Finset.mul_sum]
          · simp only [ks', Fin.append_right, hdiv, ↓reduceIte, Finset.sum_const_zero]
      -- Trace vanishing preserved for s_m = 0
      have htr0' : ∀ m : ℕ, 1 ≤ m → (powerTrace Λ m).re = 0 → cyclePowerTrace ks' ws' m = 0 := by
        intro m hm1 hm0
        rw [htr_split m, htr0 m hm1 hm0, zero_add]
        have hnotdiv : ¬ (n + 1) ∣ m := by
          rintro ⟨q, rfl⟩
          have hq1 : 1 ≤ q := by nlinarith
          obtain ⟨s', hs'_pos, hs'_eq⟩ := hTr.2 (n + 1) q (by omega) hq1 ⟨s_val, hs_pos, hs_eq⟩
          have := congrArg Complex.re hs'_eq
          simp only [Complex.ofReal_re] at this
          linarith
        simp [hnotdiv]
      -- Trace preservation for m ∈ [n+2, N] with s_m > 0
      have htr_le' : ∀ m : ℕ, n + 1 < m → m ≤ N → 0 < (powerTrace Λ m).re →
          cyclePowerTrace ks' ws' m ≤ (((n + 1 : ℕ) : ℝ) / (2 * (N : ℝ))) * (powerTrace Λ m).re := by
        intro m hm1 hmN hmpos
        rw [htr_split m]
        have hold := htr_le m (by omega) hmN hmpos
        have hstep_le : (if (n + 1) ∣ m then ((n + 1 : ℕ) : ℝ) * ∑ i : Fin M, (w_new i) ^ (m / (n + 1)) else 0) ≤
            (1 / (2 * (N : ℝ))) * (powerTrace Λ m).re := by
          by_cases hdiv : (n + 1) ∣ m
          · simp only [hdiv, ↓reduceIte]
            set ℓ : ℕ := m / (n + 1)
            have hℓ2 : 2 ≤ ℓ := by
              obtain ⟨q, hq⟩ := hdiv
              have hq_eq : ℓ = q := by dsimp only [ℓ]; rw [hq, Nat.mul_div_cancel_left _ (by omega)]
              have : 2 ≤ q := by nlinarith
              omega
            have hm_eq : m = (n + 1) * ℓ := by
              obtain ⟨q, hq⟩ := hdiv
              have hq_eq : ℓ = q := by dsimp only [ℓ]; rw [hq, Nat.mul_div_cancel_left _ (by omega)]
              rw [hq_eq, hq]
            -- Bound ∑ w_new i ^ ℓ ≤ a * ε_new ^ (ℓ - 1)
            have hsum_pow : ∑ i : Fin M, (w_new i) ^ ℓ ≤ a * ε_new ^ (ℓ - 1) := by
              calc
                ∑ i : Fin M, (w_new i) ^ ℓ
                    = ∑ i : Fin M, w_new i * (w_new i) ^ (ℓ - 1) := by
                      refine Finset.sum_congr rfl fun i _ => ?_
                      rw [← pow_succ', show ℓ - 1 + 1 = ℓ by omega]
                _ ≤ ∑ i : Fin M, w_new i * ε_new ^ (ℓ - 1) := by
                      refine Finset.sum_le_sum fun i _ =>
                        mul_le_mul_of_nonneg_left
                          (pow_le_pow_left₀ (hw_new_prop i).1.2.le (hw_new_prop i).2.le _)
                          (hw_new_prop i).1.2.le
                _ = (∑ i : Fin M, w_new i) * ε_new ^ (ℓ - 1) := by rw [← Finset.sum_mul]
                _ = a * ε_new ^ (ℓ - 1) := by rw [hw_new_sum]
            -- Scale by lam₁^m: ((n+1)*a) * ε_new^(ℓ-1) ≤ k * lam₁^m * ε_ceil(n+1)
            have hε_pow : ε_ceil (n + 1) ^ (ℓ - 1) ≤ ε_ceil (n + 1) := by
              have hle1 := hε_le1 (n + 1) (by omega) hnN
              have hpos := hε_pos (n + 1) (by omega) hnN
              calc
                ε_ceil (n + 1) ^ (ℓ - 1) ≤ ε_ceil (n + 1) ^ 1 :=
                  pow_le_pow_of_le_one hpos.le hle1 (by omega)
                _ = ε_ceil (n + 1) := pow_one _
            have hM_le : traceFloor Λ ≤ (powerTrace Λ m).re / lam₁ ^ m := by
              have h := traceFloor_le_of_pos hTr (by rw [hpr]; exact hlam₁_pos) (by omega : 2 ≤ m) hmpos
              rwa [hpr] at h
            have hM_mul : traceFloor Λ * lam₁ ^ m ≤ (powerTrace Λ m).re :=
              (le_div_iff₀ (pow_pos hlam₁_pos m)).mp hM_le
            have hpow_m : lam₁ ^ (n + 1) * (lam₁ ^ (n + 1)) ^ (ℓ - 1) = lam₁ ^ m := by
              rw [← pow_succ', show ℓ - 1 + 1 = ℓ by omega, ← pow_mul, ← hm_eq]
            calc
              ((n + 1 : ℕ) : ℝ) * ∑ i : Fin M, (w_new i) ^ ℓ
                  ≤ ((n + 1 : ℕ) : ℝ) * (a * ε_new ^ (ℓ - 1)) :=
                    mul_le_mul_of_nonneg_left hsum_pow (Nat.cast_nonneg _)
              _ = (((n + 1 : ℕ) : ℝ) * a) * (ε_ceil (n + 1) ^ (ℓ - 1) * (lam₁ ^ (n + 1)) ^ (ℓ - 1)) := by
                    dsimp only [ε_new]; rw [mul_pow]; ring
              _ ≤ ((k : ℝ) * lam₁ ^ (n + 1)) * (ε_ceil (n + 1) * (lam₁ ^ (n + 1)) ^ (ℓ - 1)) := by
                    have h1 : ((n + 1 : ℕ) : ℝ) * a ≤ (k : ℝ) * lam₁ ^ (n + 1) := by
                      linarith [hsn_le_k (n + 1) (by omega)]
                    exact mul_le_mul h1
                      (mul_le_mul_of_nonneg_right hε_pow (pow_nonneg (pow_nonneg hlam₁_pos.le _) _))
                      (mul_nonneg (pow_nonneg (hε_pos (n + 1) (by omega) hnN).le _)
                        (pow_nonneg (pow_nonneg hlam₁_pos.le _) _)) (by positivity)
              _ = ((k : ℝ) * ε_ceil (n + 1)) * (lam₁ ^ (n + 1) * (lam₁ ^ (n + 1)) ^ (ℓ - 1)) := by ring
              _ = ((k : ℝ) * ε_ceil (n + 1)) * lam₁ ^ m := by rw [hpow_m]
              _ ≤ (traceFloor Λ / (2 * (N : ℝ))) * lam₁ ^ m :=
                    mul_le_mul_of_nonneg_right (hε_M (n + 1) (by omega) hnN) (pow_nonneg hlam₁_pos.le m)
              _ = (1 / (2 * (N : ℝ))) * (traceFloor Λ * lam₁ ^ m) := by ring
              _ ≤ (1 / (2 * (N : ℝ))) * (powerTrace Λ m).re :=
                    mul_le_mul_of_nonneg_left hM_mul (by positivity)
          · simp only [hdiv, ↓reduceIte]; positivity
        have hadd : (n : ℝ) / (2 * (N : ℝ)) * (powerTrace Λ m).re +
            (1 / (2 * (N : ℝ))) * (powerTrace Λ m).re =
            (((n + 1 : ℕ) : ℝ) / (2 * (N : ℝ))) * (powerTrace Λ m).re := by
          push_cast; ring
        linarith
      -- Cumulative weight sum ≤ k * harmonicNum (n + 1)
      have hsum_w' : ∑ j : Fin (r + M), ws' j * lam₁⁻¹ ^ (ks' j) ≤ (k : ℝ) * harmonicNum (n + 1) := by
        rw [Fin.sum_univ_add]
        have hleft : ∑ j : Fin r, ws' (Fin.castAdd M j) * lam₁⁻¹ ^ (ks' (Fin.castAdd M j)) =
            ∑ j : Fin r, ws j * lam₁⁻¹ ^ (ks j) := by
          refine Finset.sum_congr rfl fun j _ => by simp [ks', ws']
        have hright : ∑ i : Fin M, ws' (Fin.natAdd r i) * lam₁⁻¹ ^ (ks' (Fin.natAdd r i)) =
            a * lam₁⁻¹ ^ (n + 1) := by
          have h1 : ∑ i : Fin M, ws' (Fin.natAdd r i) * lam₁⁻¹ ^ (ks' (Fin.natAdd r i)) =
              (∑ i : Fin M, w_new i) * lam₁⁻¹ ^ (n + 1) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by simp [ks', ws']
          rw [h1, hw_new_sum]
        have hH_succ : harmonicNum (n + 1) = harmonicNum n + 1 / ((n + 1 : ℕ) : ℝ) := by
          unfold harmonicNum
          have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot : n + 1 ∉ Finset.Icc 1 n := by simp
          rw [hsplit, Finset.sum_insert hnot, add_comm]
        rw [hleft, hright, hH_succ, mul_add]
        have : (k : ℝ) * (1 / ((n + 1 : ℕ) : ℝ)) = (k : ℝ) / ((n + 1 : ℕ) : ℝ) := by ring
        linarith
      -- Cumulative degree sum ≤ ∑_{d=1}^{n+1} (3 d + 2 k / ε_ceil d)
      have hsum_k' : (((∑ j : Fin (r + M), ks' j : ℕ) : ℝ)) ≤
          ∑ d ∈ Finset.Icc 1 (n + 1), (3 * (d : ℝ) + 2 * (k : ℝ) / ε_ceil d) := by
        have hsplit_Icc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : n + 1 ∉ Finset.Icc 1 n := by simp
        rw [hsplit_Icc, Finset.sum_insert hnot]
        have hk_add : (∑ j : Fin (r + M), ks' j) = (∑ j : Fin r, ks j) + M * (n + 1) := by
          rw [Fin.sum_univ_add]
          congr 1
          · refine Finset.sum_congr rfl fun j _ => by simp [ks']
          · simp [ks']
        rw [hk_add, Nat.cast_add, Nat.cast_mul]
        have hM_le : (M : ℝ) ≤ 3 + 2 * a / ε_new := by
          dsimp only [M]
          rcases le_total 2 (Nat.ceil (2 * a / ε_new)) with hge | hle
          · rw [max_eq_right hge]
            have hceil := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 * a / ε_new by positivity)
            linarith
          · rw [max_eq_left hle]
            have : (0 : ℝ) ≤ 2 * a / ε_new := by positivity
            norm_num; linarith
        have hMn_le : (M : ℝ) * ((n + 1 : ℕ) : ℝ) ≤
            3 * ((n + 1 : ℕ) : ℝ) + 2 * (k : ℝ) / ε_ceil (n + 1) := by
          have h1 : (2 * a / ε_new) * ((n + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) / ε_ceil (n + 1) := by
            have h2 : (2 * a / ε_new) * ((n + 1 : ℕ) : ℝ) =
                2 * (((n + 1 : ℕ) : ℝ) * (a * lam₁⁻¹ ^ (n + 1))) / ε_ceil (n + 1) := by
              dsimp only [ε_new]
              have hne : lam₁ ^ (n + 1) ≠ 0 := (pow_pos hlam₁_pos _).ne'
              have hinv : lam₁⁻¹ ^ (n + 1) = (lam₁ ^ (n + 1))⁻¹ := inv_pow lam₁ (n + 1)
              rw [hinv]; field_simp
            rw [h2]
            refine div_le_div_of_nonneg_right ?_ (hε_pos (n + 1) (by omega) hnN).le
            have h3 := (le_div_iff₀' (show (0 : ℝ) < ((n + 1 : ℕ) : ℝ) by positivity)).mp ha_tilde_le
            linarith
          have hmul := mul_le_mul_of_nonneg_right hM_le (Nat.cast_nonneg (n + 1))
          linarith
        linarith
      -- Per-degree weight sum ≤ k / d
      have hdeg_w' : ∀ d : ℕ, 1 ≤ d → d ≤ n + 1 →
          (∑ j : Fin (r + M), if ks' j = d then ws' j * lam₁⁻¹ ^ d else 0) ≤ (k : ℝ) / (d : ℝ) := by
        intro d hd1 hd2
        rw [Fin.sum_univ_add]
        rcases eq_or_lt_of_le hd2 with rfl | hlt
        · have hL0 : ∑ j : Fin r, (if ks' (Fin.castAdd M j) = n + 1 then ws' (Fin.castAdd M j) * lam₁⁻¹ ^ (n + 1) else 0) = 0 :=
            Finset.sum_eq_zero fun j _ => by simp [ks', show ks j ≠ n + 1 by have := (hks j).2.1; omega]
          have hR : ∑ i : Fin M, (if ks' (Fin.natAdd r i) = n + 1 then ws' (Fin.natAdd r i) * lam₁⁻¹ ^ (n + 1) else 0) =
              a * lam₁⁻¹ ^ (n + 1) := by
            simp only [ks', ws', Fin.append_right, ↓reduceIte, ← Finset.sum_mul]
            rw [hw_new_sum]
          rw [hL0, zero_add, hR]
          exact ha_tilde_le
        · have hR0 : ∑ i : Fin M, (if ks' (Fin.natAdd r i) = d then ws' (Fin.natAdd r i) * lam₁⁻¹ ^ d else 0) = 0 :=
            Finset.sum_eq_zero fun i _ => by simp [ks', show n + 1 ≠ d by omega]
          have hL : ∑ j : Fin r, (if ks' (Fin.castAdd M j) = d then ws' (Fin.castAdd M j) * lam₁⁻¹ ^ d else 0) =
              ∑ j : Fin r, (if ks j = d then ws j * lam₁⁻¹ ^ d else 0) :=
            Finset.sum_congr rfl fun j _ => by simp [ks', ws']
          rw [hL, hR0, add_zero]
          exact hdeg_w d hd1 (by omega)
      -- Package new witness
      refine ⟨r + M, ks', ws', F₀', ?_, ?_, hmul', hF0'_0, hF0'_van, hF0'_R, htr0', htr_le', hsum_w', hsum_k', hdeg_w'⟩
      · intro j
        refine Fin.addCases (fun j₁ => ?_) (fun i => ?_) j
        · simp only [ks', Fin.append_left]
          exact ⟨(hks j₁).1, by have := (hks j₁).2.1; omega, (hks j₁).2.2⟩
        · simp only [ks', Fin.append_right]
          exact ⟨by omega, le_rfl, hre_pos⟩
      · intro j
        refine Fin.addCases (fun j₁ => ?_) (fun i => ?_) j
        · simp only [ks', ws', Fin.append_left]
          exact hws j₁
        · simp only [ks', ws', Fin.append_right]
          refine ⟨(hw_new_prop i).1, ?_⟩
          have hlt := (hw_new_prop i).2
          have hmul := mul_lt_mul_of_pos_right hlt (pow_pos (inv_pos.mpr hlam₁_pos) (n + 1))
          have hcancel : ε_new * lam₁⁻¹ ^ (n + 1) = ε_ceil (n + 1) := by
            dsimp only [ε_new]
            rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hlam₁_pos.ne', one_pow, mul_one]
          linarith

/-! ### Part 4: Weighted `\ell^1(r₀^{-n})` error factorization for Section 4.2 -/

private noncomputable def scaleSeriesC (c : ℂ) (F : PowerSeries ℝ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => ((PowerSeries.coeff n F : ℝ) : ℂ) * c ^ n

private lemma weightedL1C_mul_le {f g : PowerSeries ℂ} {θ : ℝ} (hθ : 0 < θ)
    (hf : Summable (fun s : ℕ => ‖PowerSeries.coeff s f‖ * θ⁻¹ ^ s))
    (hg : Summable (fun s : ℕ => ‖PowerSeries.coeff s g‖ * θ⁻¹ ^ s)) :
    Summable (fun s : ℕ => ‖PowerSeries.coeff s (f * g)‖ * θ⁻¹ ^ s) ∧
    (∑' s : ℕ, ‖PowerSeries.coeff s (f * g)‖ * θ⁻¹ ^ s) ≤
      (∑' s : ℕ, ‖PowerSeries.coeff s f‖ * θ⁻¹ ^ s) * (∑' s : ℕ, ‖PowerSeries.coeff s g‖ * θ⁻¹ ^ s) := by
  set a : ℕ → ℝ := fun n => ‖PowerSeries.coeff n f‖ * θ⁻¹ ^ n
  set b : ℕ → ℝ := fun n => ‖PowerSeries.coeff n g‖ * θ⁻¹ ^ n
  obtain ⟨hconv_sum, hconv_eq⟩ := summable_antidiagonal_of_nonneg
    (fun n => mul_nonneg (norm_nonneg _) (by positivity))
    (fun n => mul_nonneg (norm_nonneg _) (by positivity)) hf hg
  have hterm : ∀ n : ℕ,
      ‖PowerSeries.coeff n (f * g)‖ * θ⁻¹ ^ n ≤ ∑ p ∈ Finset.antidiagonal n, a p.1 * b p.2 := by
    intro n
    rw [PowerSeries.coeff_mul]
    calc
      ‖∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g‖ * θ⁻¹ ^ n
          ≤ (∑ p ∈ Finset.antidiagonal n,
              ‖PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g‖) * θ⁻¹ ^ n :=
            mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)
      _ = ∑ p ∈ Finset.antidiagonal n,
            ‖PowerSeries.coeff p.1 f‖ * ‖PowerSeries.coeff p.2 g‖ * θ⁻¹ ^ n := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ => by rw [norm_mul]
      _ = ∑ p ∈ Finset.antidiagonal n, a p.1 * b p.2 := by
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [Finset.mem_antidiagonal] at hp
            dsimp only [a, b]; rw [← hp, pow_add]; ring
  have hfg_sum : Summable (fun s : ℕ => ‖PowerSeries.coeff s (f * g)‖ * θ⁻¹ ^ s) :=
    Summable.of_nonneg_of_le (fun s => mul_nonneg (norm_nonneg _) (by positivity)) hterm hconv_sum
  exact ⟨hfg_sum, le_trans (hfg_sum.tsum_le_tsum hterm hconv_sum) hconv_eq.le⟩

private lemma weightedL1C_add_le {f g : PowerSeries ℂ} {θ : ℝ} (hθ : 0 < θ)
    (hf : Summable (fun s : ℕ => ‖PowerSeries.coeff s f‖ * θ⁻¹ ^ s))
    (hg : Summable (fun s : ℕ => ‖PowerSeries.coeff s g‖ * θ⁻¹ ^ s)) :
    Summable (fun s : ℕ => ‖PowerSeries.coeff s (f + g)‖ * θ⁻¹ ^ s) ∧
    (∑' s : ℕ, ‖PowerSeries.coeff s (f + g)‖ * θ⁻¹ ^ s) ≤
      (∑' s : ℕ, ‖PowerSeries.coeff s f‖ * θ⁻¹ ^ s) + (∑' s : ℕ, ‖PowerSeries.coeff s g‖ * θ⁻¹ ^ s) := by
  have hterm : ∀ s : ℕ,
      ‖PowerSeries.coeff s (f + g)‖ * θ⁻¹ ^ s ≤
        ‖PowerSeries.coeff s f‖ * θ⁻¹ ^ s + ‖PowerSeries.coeff s g‖ * θ⁻¹ ^ s := by
    intro s
    rw [map_add, ← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)
  have hs := Summable.of_nonneg_of_le (fun s => mul_nonneg (norm_nonneg _) (by positivity)) hterm (hf.add hg)
  exact ⟨hs, le_trans (hs.tsum_le_tsum hterm (hf.add hg)) (hf.tsum_add hg).le⟩

private lemma dickmanPhi_scaleC_logd (N : ℕ) (c : ℂ) :
    -PowerSeries.X * PowerSeries.derivative (scaleSeriesC c (dickmanPhi N)) =
      scaleSeriesC c (dickmanPhi N) * PowerSeries.mk (fun m => if N + 1 ≤ m then c ^ m else 0) := by
  have h1 : -PowerSeries.X * PowerSeries.derivative ((dickmanPhi N).map Complex.ofRealHom) =
      (dickmanPhi N).map Complex.ofRealHom * PowerSeries.mk (fun m => if N + 1 ≤ m then (1 : ℂ) else 0) := by
    have hPhi_m : (dickmanPhi N).map Complex.ofRealHom =
        (1 - PowerSeries.X) * (dickmanExpSeries N).map Complex.ofRealHom := by
      unfold dickmanPhi; rw [map_mul, map_sub, map_one, PowerSeries.map_X]
    rw [hPhi_m, powerSeries_deriv_mul]
    have hD1 : -PowerSeries.X * PowerSeries.derivative (1 - PowerSeries.X : PowerSeries ℂ) =
        (1 - PowerSeries.X) * PowerSeries.mk (fun m => if 1 ≤ m then (1 : ℂ) else 0) := by
      simpa using neg_X_mul_deriv_one_sub_C_X_pow (1 : ℂ) 1 le_rfl
    have hD2 : -PowerSeries.X * PowerSeries.derivative ((dickmanExpSeries N).map Complex.ofRealHom) =
        (dickmanExpSeries N).map Complex.ofRealHom *
          PowerSeries.mk (fun m => if 1 ≤ m ∧ m ≤ N then (-1 : ℂ) else 0) := by
      have hdm : PowerSeries.derivative ((dickmanExpSeries N).map Complex.ofRealHom) =
          (PowerSeries.derivative (dickmanExpSeries N)).map Complex.ofRealHom := by
        ext m; simp [PowerSeries.coeff_derivative]
      rw [hdm, dickmanExpSeries_deriv N, map_mul]
      have hsum_m : -PowerSeries.X * (∑ j ∈ Finset.range N, (PowerSeries.X : PowerSeries ℝ) ^ j).map Complex.ofRealHom =
          PowerSeries.mk (fun m => if 1 ≤ m ∧ m ≤ N then (-1 : ℂ) else 0) := by
        ext m; rcases m with _ | m
        · simp
        · rw [neg_mul, map_neg, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_map, map_sum]
          simp only [PowerSeries.coeff_X_pow, PowerSeries.coeff_mk]
          by_cases hm : m < N
          · rw [Finset.sum_eq_single m]
            · simp [show 1 ≤ m + 1 ∧ m + 1 ≤ N by omega]
            · intro b _ hb; simp [hb.symm]
            · intro hnot; exact (hnot (Finset.mem_range.mpr hm)).elim
          · have hzero : ∑ x ∈ Finset.range N, (if m = x then (1 : ℝ) else 0) = 0 :=
              Finset.sum_eq_zero fun x hx => by rw [Finset.mem_range] at hx; simp [show m ≠ x by omega]
            have hnot : ¬ (1 ≤ m + 1 ∧ m + 1 ≤ N) := by omega
            simp only [hnot, ↓reduceIte, hzero, map_zero, neg_zero]
      calc
        -PowerSeries.X * ((∑ j ∈ Finset.range N, (PowerSeries.X : PowerSeries ℝ) ^ j).map Complex.ofRealHom *
            (dickmanExpSeries N).map Complex.ofRealHom)
            = (dickmanExpSeries N).map Complex.ofRealHom *
                (-PowerSeries.X * (∑ j ∈ Finset.range N, (PowerSeries.X : PowerSeries ℝ) ^ j).map Complex.ofRealHom) := by ring
        _ = _ := by rw [hsum_m]
    have hsumL : PowerSeries.mk (fun m => if 1 ≤ m then (1 : ℂ) else 0) +
        PowerSeries.mk (fun m => if 1 ≤ m ∧ m ≤ N then (-1 : ℂ) else 0) =
        PowerSeries.mk (fun m => if N + 1 ≤ m then (1 : ℂ) else 0) := by
      ext m; simp only [map_add, PowerSeries.coeff_mk]
      by_cases hm0 : m = 0
      · subst hm0; simp
      · by_cases hmN : m ≤ N
        · simp [show 1 ≤ m by omega, hmN, show ¬ N + 1 ≤ m by omega]
        · simp [show 1 ≤ m by omega, hmN, show N + 1 ≤ m by omega]
    set X1 : PowerSeries ℂ := 1 - PowerSeries.X
    set X2 : PowerSeries ℂ := (dickmanExpSeries N).map Complex.ofRealHom
    calc
      -PowerSeries.X * (PowerSeries.derivative X1 * X2 + X1 * PowerSeries.derivative X2)
          = (-PowerSeries.X * PowerSeries.derivative X1) * X2 +
            X1 * (-PowerSeries.X * PowerSeries.derivative X2) := by ring
      _ = X1 * X2 *
            (PowerSeries.mk (fun m => if 1 ≤ m then (1 : ℂ) else 0) +
             PowerSeries.mk (fun m => if 1 ≤ m ∧ m ≤ N then (-1 : ℂ) else 0)) := by rw [hD1, hD2]; ring
      _ = _ := by rw [hsumL]
  ext n
  have hn := congrArg (fun p => PowerSeries.coeff n p * c ^ n) h1
  rcases n with _ | n
  · simp [PowerSeries.coeff_mul]
  · have hL : PowerSeries.coeff (n + 1) (-PowerSeries.X * PowerSeries.derivative (scaleSeriesC c (dickmanPhi N))) =
        PowerSeries.coeff (n + 1) (-PowerSeries.X * PowerSeries.derivative ((dickmanPhi N).map Complex.ofRealHom)) * c ^ (n + 1) := by
      simp only [neg_mul, map_neg, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
        scaleSeriesC, PowerSeries.coeff_mk, PowerSeries.coeff_map, Complex.ofRealHom_eq_coe]
      ring
    have hR : PowerSeries.coeff (n + 1)
        (scaleSeriesC c (dickmanPhi N) * PowerSeries.mk (fun m => if N + 1 ≤ m then c ^ m else 0)) =
        PowerSeries.coeff (n + 1)
          ((dickmanPhi N).map Complex.ofRealHom * PowerSeries.mk (fun m => if N + 1 ≤ m then (1 : ℂ) else 0)) * c ^ (n + 1) := by
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.mem_antidiagonal] at hp
      rw [← hp, pow_add]
      simp only [scaleSeriesC, PowerSeries.coeff_mk, PowerSeries.coeff_map, Complex.ofRealHom_eq_coe]
      split_ifs <;> ring
    rw [hL, hR, hn]

private lemma adaptive_log_deriv_prod (N : ℕ) {k : ℕ} (Λ : Fin k → ℂ)
    (i₀ : Fin k) (lam₁ : ℝ) (hlam₁_pos : 0 < lam₁) (hΛi₀ : Λ i₀ = (lam₁ : ℂ))
    (qR : Polynomial ℝ) (hq : qR.map Complex.ofRealHom = qPoly Λ)
    (r : ℕ) (ks : Fin r → ℕ) (ws : Fin r → ℝ) (F₀ : PowerSeries ℝ)
    (hks : ∀ j : Fin r, 1 ≤ ks j)
    (hF₀_mul : F₀ * (cyclePoly ks ws : PowerSeries ℝ) = (qR : PowerSeries ℝ))
    (hF₀_0 : PowerSeries.coeff 0 F₀ = 1)
    (hF₀_van : ∀ n : ℕ, 1 ≤ n → n ≤ N → PowerSeries.coeff n F₀ = 0)
    (G_N_C : PowerSeries ℂ)
    (hGN_def : G_N_C = ∏ j ∈ Finset.univ.erase i₀, scaleSeriesC (Λ j / (lam₁ : ℂ)) (dickmanPhi N))
    (hGN_c0 : PowerSeries.constantCoeff G_N_C = 1)
    (A_eps E_eps : PowerSeries ℝ)
    (hAeps_def : A_eps = PowerSeries.mk fun m =>
      if N + 1 ≤ m then (cyclePowerTrace ks ws m * lam₁⁻¹ ^ m) / (m : ℝ) else 0)
    (hAeps0 : PowerSeries.constantCoeff A_eps = 0)
    (hE_def : E_eps = PowerSeries.subst A_eps (PowerSeries.exp ℝ)) :
    (scaleSeries lam₁⁻¹ F₀).map Complex.ofRealHom =
      (dickmanPhi N).map Complex.ofRealHom * (G_N_C * E_eps.map Complex.ofRealHom) := by
  have hL_c0 : PowerSeries.constantCoeff ((scaleSeries lam₁⁻¹ F₀).map Complex.ofRealHom) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map, scaleSeries,
      PowerSeries.coeff_mk, hF₀_0, pow_zero, mul_one, map_one]
  have hR_c0 : PowerSeries.constantCoeff
      ((dickmanPhi N).map Complex.ofRealHom * (G_N_C * E_eps.map Complex.ofRealHom)) = 1 := by
    have h1 : PowerSeries.constantCoeff ((dickmanPhi N).map Complex.ofRealHom) = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map, dickmanPhi_coeff_zero, map_one]
    have h2 : PowerSeries.constantCoeff (E_eps.map Complex.ofRealHom) = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff, hE_def, constantCoeff_subst_exp hAeps0, map_one]
    rw [map_mul, map_mul, h1, hGN_c0, h2, one_mul, one_mul]
  set L_t : PowerSeries ℂ :=
    PowerSeries.mk fun m =>
      if N + 1 ≤ m then (powerTrace Λ m - (cyclePowerTrace ks ws m : ℂ)) * (lam₁⁻¹ : ℂ) ^ m else 0
  have hLHS_logd :
      -PowerSeries.X * PowerSeries.derivative ((scaleSeries lam₁⁻¹ F₀).map Complex.ofRealHom) =
        (scaleSeries lam₁⁻¹ F₀).map Complex.ofRealHom * L_t := by
    set F₀C : PowerSeries ℂ := F₀.map Complex.ofRealHom
    set PC : PowerSeries ℂ := (((cyclePoly ks ws).map Complex.ofRealHom : Polynomial ℂ) : PowerSeries ℂ)
    have hF₀P : F₀C * PC = (qPoly Λ : PowerSeries ℂ) := by
      have h1 := congrArg (PowerSeries.map Complex.ofRealHom) hF₀_mul
      rw [map_mul] at h1
      have hPcoe : (cyclePoly ks ws : PowerSeries ℝ).map Complex.ofRealHom = PC := by ext m; simp [PC]
      have hqcoe : (qR : PowerSeries ℝ).map Complex.ofRealHom = (qPoly Λ : PowerSeries ℂ) := by rw [← hq]; ext m; simp
      rwa [hPcoe, hqcoe] at h1
    have hPC_unit : IsUnit PC := by
      rw [PowerSeries.isUnit_iff_constantCoeff]
      have hP0 : (cyclePoly ks ws).coeff 0 = 1 := by
        unfold cyclePoly
        rw [← Polynomial.constantCoeff_apply, map_prod]
        refine Finset.prod_eq_one fun j _ => by
          rw [Polynomial.constantCoeff_apply, Polynomial.coeff_sub, Polynomial.coeff_one_zero,
            Polynomial.coeff_C_mul_X_pow]
          simp [show 0 ≠ ks j by have := hks j; omega]
      have : PowerSeries.constantCoeff PC = 1 := by rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [PC, hP0]
      rw [this]; exact isUnit_one
    set diffT : PowerSeries ℂ :=
      PowerSeries.mk fun m => if 1 ≤ m then powerTrace Λ m - (cyclePowerTrace ks ws m : ℂ) else 0
    have hF₀C_logd : -PowerSeries.X * PowerSeries.derivative F₀C = F₀C * diffT := by
      have hqD := neg_X_mul_deriv_qPoly Λ
      have hPD := neg_X_mul_deriv_cyclePoly ks ws hks
      rw [← hF₀P, powerSeries_deriv_mul] at hqD
      have hcomb : (-PowerSeries.X * PowerSeries.derivative F₀C) * PC = (F₀C * diffT) * PC := by
        have hsd : PowerSeries.mk (fun m => if 1 ≤ m then powerTrace Λ m else 0) -
            PowerSeries.mk (fun m => if 1 ≤ m then (cyclePowerTrace ks ws m : ℂ) else 0) = diffT := by
          ext m; simp only [map_sub, PowerSeries.coeff_mk, diffT]; split_ifs <;> ring
        calc
          (-PowerSeries.X * PowerSeries.derivative F₀C) * PC
              = -PowerSeries.X * (PowerSeries.derivative F₀C * PC + F₀C * PowerSeries.derivative PC) -
                F₀C * (-PowerSeries.X * PowerSeries.derivative PC) := by ring
          _ = F₀C * PC * PowerSeries.mk (fun m => if 1 ≤ m then powerTrace Λ m else 0) -
              F₀C * (PC * PowerSeries.mk (fun m => if 1 ≤ m then (cyclePowerTrace ks ws m : ℂ) else 0)) := by
                rw [hqD, hPD]
          _ = (F₀C * (PowerSeries.mk (fun m => if 1 ≤ m then powerTrace Λ m else 0) -
                PowerSeries.mk (fun m => if 1 ≤ m then (cyclePowerTrace ks ws m : ℂ) else 0))) * PC := by ring
          _ = (F₀C * diffT) * PC := by rw [hsd]
      exact hPC_unit.mul_right_cancel hcomb
    have hdiff_van : ∀ m : ℕ, m ≤ N → PowerSeries.coeff m diffT = 0 := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ihm =>
        intro hm
        rcases m with _ | m
        · simp [diffT]
        · have hL0 : PowerSeries.coeff (m + 1) (-PowerSeries.X * PowerSeries.derivative F₀C) = 0 := by
            rw [neg_mul, map_neg, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
            have : PowerSeries.coeff (m + 1) F₀C = 0 := by simp [F₀C, hF₀_van (m + 1) (by omega) hm]
            simp [this]
          have hR := congrArg (PowerSeries.coeff (m + 1)) hF₀C_logd
          rw [hL0, PowerSeries.coeff_mul,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ
              (fun i j => PowerSeries.coeff i F₀C * PowerSeries.coeff j diffT),
            Finset.sum_range_succ'] at hR
          have hrest : ∑ i ∈ Finset.range (m + 1),
              PowerSeries.coeff (i + 1) F₀C * PowerSeries.coeff (m + 1 - (i + 1)) diffT = 0 :=
            Finset.sum_eq_zero fun i hi => by
              rw [Finset.mem_range] at hi; rw [ihm (m + 1 - (i + 1)) (by omega) (by omega), mul_zero]
          have hF0' : PowerSeries.coeff 0 F₀C = 1 := by simp [F₀C, hF₀_0]
          rw [hrest, zero_add, Nat.sub_zero, hF0', one_mul] at hR
          exact hR.symm
    ext n
    have hn := congrArg (fun p => PowerSeries.coeff n p * (lam₁⁻¹ : ℂ) ^ n) hF₀C_logd
    rcases n with _ | n
    · simp [PowerSeries.coeff_mul, L_t]
    · have hLHS_n :
          PowerSeries.coeff (n + 1)
              (-PowerSeries.X * PowerSeries.derivative ((scaleSeries lam₁⁻¹ F₀).map Complex.ofRealHom)) =
            PowerSeries.coeff (n + 1) (-PowerSeries.X * PowerSeries.derivative F₀C) * (lam₁⁻¹ : ℂ) ^ (n + 1) := by
        simp only [neg_mul, map_neg, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
          PowerSeries.coeff_map, scaleSeries, PowerSeries.coeff_mk, F₀C,
          Complex.ofRealHom_eq_coe, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv]
        ring
      have hRHS_n :
          PowerSeries.coeff (n + 1) (((scaleSeries lam₁⁻¹ F₀).map Complex.ofRealHom) * L_t) =
            PowerSeries.coeff (n + 1) (F₀C * diffT) * (lam₁⁻¹ : ℂ) ^ (n + 1) := by
        rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.mem_antidiagonal] at hp
        have hpow : (lam₁⁻¹ : ℂ) ^ (n + 1) = (lam₁⁻¹ : ℂ) ^ p.1 * (lam₁⁻¹ : ℂ) ^ p.2 := by
          rw [← hp, pow_add]
        rw [hpow]
        have hLp2 : PowerSeries.coeff p.2 L_t = PowerSeries.coeff p.2 diffT * (lam₁⁻¹ : ℂ) ^ p.2 := by
          by_cases hp2 : N + 1 ≤ p.2
          · simp only [L_t, diffT, PowerSeries.coeff_mk, hp2, show 1 ≤ p.2 by omega, ↓reduceIte]
          · simp only [L_t, PowerSeries.coeff_mk, hp2, ↓reduceIte]
            rw [hdiff_van p.2 (by omega), zero_mul]
        rw [hLp2]
        simp only [PowerSeries.coeff_map, scaleSeries, PowerSeries.coeff_mk, F₀C,
          Complex.ofRealHom_eq_coe, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv]
        ring
      rw [hLHS_n, hRHS_n, hn]
  have hE_logd :
      -PowerSeries.X * PowerSeries.derivative (E_eps.map Complex.ofRealHom) =
        E_eps.map Complex.ofRealHom *
          PowerSeries.mk (fun m => if N + 1 ≤ m then -((cyclePowerTrace ks ws m : ℂ) * (lam₁⁻¹ : ℂ) ^ m) else 0) := by
    have hsub : PowerSeries.HasSubst A_eps := PowerSeries.HasSubst.of_constantCoeff_zero' hAeps0
    have hdm : PowerSeries.derivative (E_eps.map Complex.ofRealHom) =
        (PowerSeries.derivative E_eps).map Complex.ofRealHom := by
      ext m; simp [PowerSeries.coeff_derivative]
    have hDE : PowerSeries.derivative E_eps = E_eps * PowerSeries.derivative A_eps := by
      rw [hE_def, PowerSeries.derivative_subst hsub, PowerSeries.derivative_exp]
    rw [hdm, hDE, map_mul]
    have hAd : -PowerSeries.X * (PowerSeries.derivative A_eps).map Complex.ofRealHom =
        PowerSeries.mk (fun m => if N + 1 ≤ m then -((cyclePowerTrace ks ws m : ℂ) * (lam₁⁻¹ : ℂ) ^ m) else 0) := by
      ext m; rcases m with _ | m
      · simp
      · rw [neg_mul, map_neg, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_map, PowerSeries.coeff_derivative]
        rw [hAeps_def]
        simp only [PowerSeries.coeff_mk, Complex.ofRealHom_eq_coe]
        by_cases hm : N + 1 ≤ m + 1
        · simp only [hm, ↓reduceIte, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
            Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_add, Complex.ofReal_one]
          have hne : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
          push_cast; field_simp
        · simp [hm]
    calc
      -PowerSeries.X * (E_eps.map Complex.ofRealHom * (PowerSeries.derivative A_eps).map Complex.ofRealHom)
          = E_eps.map Complex.ofRealHom * (-PowerSeries.X * (PowerSeries.derivative A_eps).map Complex.ofRealHom) := by ring
      _ = _ := by rw [hAd]
  have hRHS_logd :
      -PowerSeries.X * PowerSeries.derivative
          ((dickmanPhi N).map Complex.ofRealHom * (G_N_C * E_eps.map Complex.ofRealHom)) =
        ((dickmanPhi N).map Complex.ofRealHom * (G_N_C * E_eps.map Complex.ofRealHom)) * L_t := by
    have hPhi_eq1 : (dickmanPhi N).map Complex.ofRealHom = scaleSeriesC 1 (dickmanPhi N) := by
      ext m; simp [scaleSeriesC]
    have hGN_logd : -PowerSeries.X * PowerSeries.derivative G_N_C =
        G_N_C * ∑ j ∈ Finset.univ.erase i₀, PowerSeries.mk (fun m => if N + 1 ≤ m then (Λ j / (lam₁ : ℂ)) ^ m else 0) := by
      rw [hGN_def]
      exact neg_X_mul_deriv_prod _ _ _ (fun j _ => dickmanPhi_scaleC_logd N _)
    have hPhi1_logd : -PowerSeries.X * PowerSeries.derivative ((dickmanPhi N).map Complex.ofRealHom) =
        (dickmanPhi N).map Complex.ofRealHom * PowerSeries.mk (fun m => if N + 1 ≤ m then (1 : ℂ) else 0) := by
      rw [hPhi_eq1]; simpa using dickmanPhi_scaleC_logd N 1
    have hsumL :
        PowerSeries.mk (fun m => if N + 1 ≤ m then (1 : ℂ) else 0) +
          (∑ j ∈ Finset.univ.erase i₀, PowerSeries.mk (fun m => if N + 1 ≤ m then (Λ j / (lam₁ : ℂ)) ^ m else 0)) +
          PowerSeries.mk (fun m => if N + 1 ≤ m then -((cyclePowerTrace ks ws m : ℂ) * (lam₁⁻¹ : ℂ) ^ m) else 0) =
        L_t := by
      ext m
      simp only [map_add, map_sum, PowerSeries.coeff_mk, L_t]
      by_cases hm : N + 1 ≤ m
      · simp only [hm, ↓reduceIte]
        have hpt : powerTrace Λ m = (lam₁ : ℂ) ^ m + ∑ j ∈ Finset.univ.erase i₀, (Λ j) ^ m := by
          unfold powerTrace; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hΛi₀]
        have hlam_ne : (lam₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam₁_pos.ne'
        have h1 : (lam₁ : ℂ) ^ m * (lam₁⁻¹ : ℂ) ^ m = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ hlam_ne, one_pow]
        have h2 : ∑ j ∈ Finset.univ.erase i₀, (Λ j / (lam₁ : ℂ)) ^ m =
            (∑ j ∈ Finset.univ.erase i₀, (Λ j) ^ m) * (lam₁⁻¹ : ℂ) ^ m := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by rw [div_eq_mul_inv, mul_pow]
        rw [hpt, h2, sub_mul, add_mul, h1]; ring
      · simp [hm]
    rw [powerSeries_deriv_mul, powerSeries_deriv_mul]
    set E1 := (dickmanPhi N).map Complex.ofRealHom
    set E2 := G_N_C
    set E3 := E_eps.map Complex.ofRealHom
    calc
      -PowerSeries.X * (PowerSeries.derivative E1 * (E2 * E3) +
          E1 * (PowerSeries.derivative E2 * E3 + E2 * PowerSeries.derivative E3))
          = (-PowerSeries.X * PowerSeries.derivative E1) * (E2 * E3) +
            E1 * ((-PowerSeries.X * PowerSeries.derivative E2) * E3 +
              E2 * (-PowerSeries.X * PowerSeries.derivative E3)) := by ring
      _ = E1 * (E2 * E3) *
            (PowerSeries.mk (fun m => if N + 1 ≤ m then (1 : ℂ) else 0) +
              (∑ j ∈ Finset.univ.erase i₀, PowerSeries.mk (fun m => if N + 1 ≤ m then (Λ j / (lam₁ : ℂ)) ^ m else 0)) +
              PowerSeries.mk (fun m => if N + 1 ≤ m then -((cyclePowerTrace ks ws m : ℂ) * (lam₁⁻¹ : ℂ) ^ m) else 0)) := by
            rw [hPhi1_logd, hGN_logd, hE_logd]; ring
      _ = E1 * (E2 * E3) * L_t := by rw [hsumL]
  refine powerSeries_eq_of_log_deriv_eq hL_c0 hR_c0 ?_
  refine X_mul_cancel ?_
  set Lhs := (scaleSeries lam₁⁻¹ F₀).map Complex.ofRealHom
  set Rhs := (dickmanPhi N).map Complex.ofRealHom * (G_N_C * E_eps.map Complex.ofRealHom)
  have h1 : PowerSeries.X * (PowerSeries.derivative Lhs * Rhs) =
      -((-PowerSeries.X * PowerSeries.derivative Lhs) * Rhs) := by ring
  have h2 : PowerSeries.X * (Lhs * PowerSeries.derivative Rhs) =
      -(Lhs * (-PowerSeries.X * PowerSeries.derivative Rhs)) := by ring
  rw [h1, h2, hLHS_logd, hRHS_logd]; ring

private lemma adaptive_GN_bound (N : ℕ) (hN : 14 ≤ N) {k : ℕ} (Λ : Fin k → ℂ)
    (i₀ : Fin k) (lam₁ ρ r₀ : ℝ) (hlam₁_pos : 0 < lam₁) (hr₀_pos : 0 < r₀)
    (hρ_pos : 0 < ρ) (hρ_le : ∀ j : Fin k, j ≠ i₀ → ‖Λ j‖ ≤ ρ)
    (hτ_lt_r0 : ρ / lam₁ < r₀)
    (hτ_cond :
      let C1p : ℝ := 2 + Real.exp (2 + Real.exp 1)
      let ratio : ℝ := (ρ / lam₁) / r₀
      ratio ^ (N + 1) / (((N + 1 : ℕ) : ℝ) * (1 - ratio)) ≤ 1 / (144 * C1p * (k : ℝ) * (N : ℝ))) :
    let C1p : ℝ := 2 + Real.exp (2 + Real.exp 1)
    let G_N_C : PowerSeries ℂ :=
      ∏ j ∈ Finset.univ.erase i₀, scaleSeriesC (Λ j / (lam₁ : ℂ)) (dickmanPhi N)
    (∀ s : ℕ, 1 ≤ s → s ≤ N → PowerSeries.coeff s G_N_C = 0) ∧
    PowerSeries.constantCoeff G_N_C = 1 ∧
    Summable (fun s : ℕ => ‖PowerSeries.coeff s (G_N_C - 1)‖ * r₀⁻¹ ^ s) ∧
    (∑' s : ℕ, ‖PowerSeries.coeff s (G_N_C - 1)‖ * r₀⁻¹ ^ s) ≤ 1 / (72 * C1p * (N : ℝ)) := by
  dsimp only
  set C1p : ℝ := 2 + Real.exp (2 + Real.exp 1)
  have hC1_gt100 : 100 < C1p := by dsimp only [C1p]; exact C1prime_gt_100
  have hC1_pos : 0 < C1p := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have : 0 < k := Fin.pos i₀
    exact_mod_cast this
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  set τ : ℝ := ρ / lam₁
  set ratio : ℝ := τ / r₀
  have hτ_pos : 0 < τ := div_pos hρ_pos hlam₁_pos
  have hratio_pos : 0 < ratio := div_pos hτ_pos hr₀_pos
  have hratio_lt1 : ratio < 1 := (div_lt_one hr₀_pos).mpr hτ_lt_r0
  set εg : ℝ := 1 / (144 * C1p * (k : ℝ) * (N : ℝ))
  have hεg_pos : 0 < εg := by positivity
  have hfac : ∀ j ∈ Finset.univ.erase i₀,
      let φ : PowerSeries ℂ := scaleSeriesC (Λ j / (lam₁ : ℂ)) (dickmanPhi N) - 1
      (∀ s : ℕ, s ≤ N → PowerSeries.coeff s φ = 0) ∧
      Summable (fun s : ℕ => ‖PowerSeries.coeff s φ‖ * r₀⁻¹ ^ s) ∧
      (∑' s : ℕ, ‖PowerSeries.coeff s φ‖ * r₀⁻¹ ^ s) ≤ εg := by
    intro j hj
    dsimp only
    set φ : PowerSeries ℂ := scaleSeriesC (Λ j / (lam₁ : ℂ)) (dickmanPhi N) - 1
    have hvan_φ : ∀ s : ℕ, s ≤ N → PowerSeries.coeff s φ = 0 := by
      intro s hs
      rcases s with _ | s
      · simp [φ, scaleSeriesC, dickmanPhi_coeff_zero]
      · have h1 := (lemma_2_3_dickman_proved N (by omega)).1.2.2.2.1 (s + 1) (by omega) hs
        simp [φ, scaleSeriesC, h1]
    have hnorm_le : ∀ s : ℕ,
        ‖PowerSeries.coeff s φ‖ * r₀⁻¹ ^ s ≤
          if N + 1 ≤ s then (1 / ((N + 1 : ℕ) : ℝ)) * ratio ^ s else 0 := by
      intro s
      by_cases hs : N + 1 ≤ s
      · simp only [hs, ↓reduceIte]
        have hsub : PowerSeries.coeff s φ = ((PowerSeries.coeff s (dickmanPhi N) : ℝ) : ℂ) * (Λ j / (lam₁ : ℂ)) ^ s := by
          simp [φ, scaleSeriesC, show s ≠ 0 by omega]
        rw [hsub, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_div,
          Complex.norm_real, Real.norm_of_nonneg hlam₁_pos.le]
        have hPhi_abs : |PowerSeries.coeff s (dickmanPhi N)| ≤ 1 / ((N + 1 : ℕ) : ℝ) := by
          have hB : PowerSeries.coeff s (dickmanPhi N) = -dickmanB N s := by unfold dickmanB; simp [hs]
          rw [hB, abs_neg, dickmanB_eq_gamma_div N (by omega) s hs]
          have hspos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
          rw [abs_of_nonneg (div_nonneg (dickmanGamma_pos N (by omega) _).le hspos.le)]
          calc
            dickmanGamma N (s - 1 - N) / (s : ℝ) ≤ 1 / (s : ℝ) :=
              div_le_div_of_nonneg_right (dickmanGamma_le_one N (by omega) _) hspos.le
            _ ≤ 1 / ((N + 1 : ℕ) : ℝ) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hs)
        have hlam_le : ‖Λ j‖ / lam₁ ≤ τ := div_le_div_of_nonneg_right (hρ_le j (Finset.ne_of_mem_erase hj)) hlam₁_pos.le
        have hpow_le : (‖Λ j‖ / lam₁) ^ s * r₀⁻¹ ^ s ≤ ratio ^ s := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (by positivity) (by dsimp only [ratio]; rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right hlam_le (inv_nonneg.mpr hr₀_pos.le)) s
        calc
          |PowerSeries.coeff s (dickmanPhi N)| * (‖Λ j‖ / lam₁) ^ s * r₀⁻¹ ^ s
              = |PowerSeries.coeff s (dickmanPhi N)| * ((‖Λ j‖ / lam₁) ^ s * r₀⁻¹ ^ s) := by ring
          _ ≤ (1 / ((N + 1 : ℕ) : ℝ)) * ratio ^ s :=
                mul_le_mul hPhi_abs hpow_le (by positivity) (by positivity)
      · simp [hs, hvan_φ s (by omega)]
    have hgeom : Summable (fun s : ℕ => if N + 1 ≤ s then (1 / ((N + 1 : ℕ) : ℝ)) * ratio ^ s else 0) :=
      Summable.of_nonneg_of_le (fun s => by split_ifs <;> positivity)
        (fun s => by split_ifs; exact le_rfl; positivity)
        ((summable_geometric_of_lt_one hratio_pos.le hratio_lt1).mul_left _)
    have hgeom_val :
        ∑' s : ℕ, (if N + 1 ≤ s then (1 / ((N + 1 : ℕ) : ℝ)) * ratio ^ s else 0) =
          ratio ^ (N + 1) / (((N + 1 : ℕ) : ℝ) * (1 - ratio)) := by
      have h1 : (fun s : ℕ => if N + 1 ≤ s then (1 / ((N + 1 : ℕ) : ℝ)) * ratio ^ s else 0) =
          fun s => (1 / ((N + 1 : ℕ) : ℝ)) * (if N + 1 ≤ s then ratio ^ s else 0) := by
        ext s; split_ifs <;> ring
      rw [h1, tsum_mul_left]
      have hs : Summable (fun s : ℕ => if N + 1 ≤ s then ratio ^ s else 0) :=
        Summable.of_nonneg_of_le (fun s => by split_ifs <;> positivity)
          (fun s => by split_ifs; exact le_rfl; positivity)
          (summable_geometric_of_lt_one hratio_pos.le hratio_lt1)
      rw [← hs.sum_add_tsum_nat_add (N + 1)]
      have hhead : ∑ i ∈ Finset.range (N + 1), (if N + 1 ≤ i then ratio ^ i else 0) = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [Finset.mem_range] at hi; simp [show ¬ N + 1 ≤ i by omega]
      rw [hhead, zero_add]
      have hshift : (fun i : ℕ => if N + 1 ≤ i + (N + 1) then ratio ^ (i + (N + 1)) else 0) =
          fun i => ratio ^ (N + 1) * ratio ^ i := by
        ext i; simp only [Nat.le_add_left, ↓reduceIte, pow_add]; ring
      rw [hshift, tsum_mul_left, tsum_geometric_of_lt_one hratio_pos.le hratio_lt1]
      field_simp
    have hs_φ : Summable (fun s : ℕ => ‖PowerSeries.coeff s φ‖ * r₀⁻¹ ^ s) :=
      Summable.of_nonneg_of_le (fun s => mul_nonneg (norm_nonneg _) (by positivity)) hnorm_le hgeom
    exact ⟨hvan_φ, hs_φ, le_trans (le_trans (hs_φ.tsum_le_tsum hnorm_le hgeom) hgeom_val.le) hτ_cond⟩
  have hind : ∀ s : Finset (Fin k), s ⊆ Finset.univ.erase i₀ →
      let P := ∏ j ∈ s, scaleSeriesC (Λ j / (lam₁ : ℂ)) (dickmanPhi N)
      (∀ m : ℕ, 1 ≤ m → m ≤ N → PowerSeries.coeff m P = 0) ∧
      PowerSeries.constantCoeff P = 1 ∧
      Summable (fun m : ℕ => ‖PowerSeries.coeff m (P - 1)‖ * r₀⁻¹ ^ m) ∧
      (∑' m : ℕ, ‖PowerSeries.coeff m (P - 1)‖ * r₀⁻¹ ^ m) ≤ (1 + εg) ^ s.card - 1 := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨fun m hm1 _ => by simp [show m ≠ 0 by omega], by simp, ?_, ?_⟩
      · simp [summable_zero]
      · simp
    | insert a s ha ihs =>
      intro hsub
      have ha_mem : a ∈ Finset.univ.erase i₀ := hsub (Finset.mem_insert_self a s)
      have hs_sub : s ⊆ Finset.univ.erase i₀ := fun x hx => hsub (Finset.mem_insert_of_mem hx)
      obtain ⟨hvan_s, hc0_s, hsum_s, hle_s⟩ := ihs hs_sub
      obtain ⟨hvan_a, hsum_a, hle_a⟩ := hfac a ha_mem
      set Pa := scaleSeriesC (Λ a / (lam₁ : ℂ)) (dickmanPhi N)
      set Ps := ∏ j ∈ s, scaleSeriesC (Λ j / (lam₁ : ℂ)) (dickmanPhi N)
      set φa := Pa - 1
      set φs := Ps - 1
      have hPeq : (∏ j ∈ insert a s, scaleSeriesC (Λ j / (lam₁ : ℂ)) (dickmanPhi N)) = Pa * Ps :=
        Finset.prod_insert ha
      have hdiff_eq : Pa * Ps - 1 = φa + φs + φa * φs := by dsimp only [φa, φs]; ring
      have hc0_a : PowerSeries.constantCoeff Pa = 1 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [Pa, scaleSeriesC, dickmanPhi_coeff_zero]
      rw [hPeq, Finset.card_insert_of_notMem ha]
      refine ⟨?_, by rw [map_mul, hc0_a, hc0_s, mul_one], ?_, ?_⟩
      · intro m hm1 hmN
        have h1 : PowerSeries.coeff m (Pa * Ps) = PowerSeries.coeff m (Pa * Ps - 1) := by
          simp [show m ≠ 0 by omega]
        rw [h1, hdiff_eq, map_add, map_add, hvan_a m hmN, zero_add]
        have hφs_m : PowerSeries.coeff m φs = 0 := by
          simp [φs, show m ≠ 0 by omega, hvan_s m hm1 hmN]
        rw [hφs_m, zero_add, PowerSeries.coeff_mul]
        exact Finset.sum_eq_zero fun p hp => by
          rw [Finset.mem_antidiagonal] at hp; rw [hvan_a p.1 (by omega), zero_mul]
      · rw [hdiff_eq]
        obtain ⟨hadd1_s, _⟩ := weightedL1C_add_le hr₀_pos hsum_a hsum_s
        obtain ⟨hmul_s, _⟩ := weightedL1C_mul_le hr₀_pos hsum_a hsum_s
        exact (weightedL1C_add_le hr₀_pos hadd1_s hmul_s).1
      · rw [hdiff_eq]
        obtain ⟨hadd1_s, hadd1_le⟩ := weightedL1C_add_le hr₀_pos hsum_a hsum_s
        obtain ⟨hmul_s, hmul_le⟩ := weightedL1C_mul_le hr₀_pos hsum_a hsum_s
        obtain ⟨_, hadd2_le⟩ := weightedL1C_add_le hr₀_pos hadd1_s hmul_s
        have hnn_a : 0 ≤ ∑' m : ℕ, ‖PowerSeries.coeff m φa‖ * r₀⁻¹ ^ m :=
          tsum_nonneg fun m => mul_nonneg (norm_nonneg _) (by positivity)
        have hnn_s : 0 ≤ ∑' m : ℕ, ‖PowerSeries.coeff m φs‖ * r₀⁻¹ ^ m :=
          tsum_nonneg fun m => mul_nonneg (norm_nonneg _) (by positivity)
        have hprod_le : (∑' m : ℕ, ‖PowerSeries.coeff m φa‖ * r₀⁻¹ ^ m) *
            (∑' m : ℕ, ‖PowerSeries.coeff m φs‖ * r₀⁻¹ ^ m) ≤ εg * ((1 + εg) ^ s.card - 1) :=
          mul_le_mul hle_a hle_s hnn_s hεg_pos.le
        rw [pow_succ']
        linarith
  obtain ⟨hvan, hc0, hsum, hle⟩ := hind (Finset.univ.erase i₀) (Finset.Subset.refl _)
  have hcard : (Finset.univ.erase i₀).card = k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
  rw [hcard] at hle
  have hpow_le : (1 + εg) ^ (k - 1) - 1 ≤ 1 / (72 * C1p * (N : ℝ)) := by
    have h1 : (1 + εg) ^ (k - 1) ≤ Real.exp (((k - 1 : ℕ) : ℝ) * εg) := by
      calc
        (1 + εg) ^ (k - 1) ≤ (Real.exp εg) ^ (k - 1) :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp εg]) (k - 1)
        _ = Real.exp (((k - 1 : ℕ) : ℝ) * εg) := (Real.exp_nat_mul εg (k - 1)).symm
    have harg_le : ((k - 1 : ℕ) : ℝ) * εg ≤ 1 / (144 * C1p * (N : ℝ)) := by
      have hk1 : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
      calc
        ((k - 1 : ℕ) : ℝ) * εg ≤ (k : ℝ) * εg := mul_le_mul_of_nonneg_right hk1 hεg_pos.le
        _ = 1 / (144 * C1p * (N : ℝ)) := by dsimp only [εg]; field_simp
    have hlog2 : 1 / (144 * C1p * (N : ℝ)) ≤ Real.log 2 := by
      have hN14 : (14 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have h2 : 1 / (144 * C1p * (N : ℝ)) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by nlinarith)
      linarith [Real.log_two_gt_d9]
    have hexp2 := exp_sub_one_le_two_mul (by positivity : 0 ≤ ((k - 1 : ℕ) : ℝ) * εg)
      (le_trans harg_le hlog2)
    have h2eq : 2 * (1 / (144 * C1p * (N : ℝ))) = 1 / (72 * C1p * (N : ℝ)) := by field_simp; ring
    linarith
  exact ⟨hvan, hc0, hsum, le_trans hle hpow_le⟩

/-- Section 4.2 error factorization: `scaleSeries lam₁⁻¹ F₀ = dickmanPhi N * (1 + H)` with
`H(u) = O(u^{N+1})` and `‖H‖_{r₀} ≤ 1 / (24 C₁' N)`. -/
theorem adaptive_error_factorization (N : ℕ) (hN : 14 ≤ N)
    (R : Subring ℝ) {k : ℕ} (Λ : Fin k → ℂ) (hk : 2 ≤ k) (hBH : SatisfiesBH R Λ)
    (qR : Polynomial ℝ) (hq : qR.map Complex.ofRealHom = qPoly Λ)
    (r₀ : ℝ) (hr₀_pos : 0 < r₀) (hr₀_lt1 : r₀ < 1)
    (hτ_lt_r0 : secondaryRadius Λ / perronRoot Λ < r₀)
    (hτ_cond :
      let C1p : ℝ := 2 + Real.exp (2 + Real.exp 1)
      let ratio : ℝ := (secondaryRadius Λ / perronRoot Λ) / r₀
      ratio ^ (N + 1) / (((N + 1 : ℕ) : ℝ) * (1 - ratio)) ≤ 1 / (144 * C1p * (k : ℝ) * (N : ℝ)))
    (r : ℕ) (ks : Fin r → ℕ) (ws : Fin r → ℝ) (F₀ : PowerSeries ℝ)
    (hks : ∀ j : Fin r, 1 ≤ ks j ∧ ks j ≤ N)
    (hws_pos : ∀ j : Fin r, 0 < ws j)
    (hws_ceil :
      let C1p : ℝ := 2 + Real.exp (2 + Real.exp 1)
      ∀ j : Fin r, ws j * (perronRoot Λ)⁻¹ ^ (ks j) ≤
        r₀ ^ (2 * ks j) / (288 * C1p * (k : ℝ) * (N : ℝ) * harmonicNum N))
    (hws_sum : ∑ j : Fin r, ws j * (perronRoot Λ)⁻¹ ^ (ks j) ≤ (k : ℝ) * harmonicNum N)
    (hF₀_mul : F₀ * (cyclePoly ks ws : PowerSeries ℝ) = (qR : PowerSeries ℝ))
    (hF₀_0 : PowerSeries.coeff 0 F₀ = 1)
    (hF₀_van : ∀ n : ℕ, 1 ≤ n → n ≤ N → PowerSeries.coeff n F₀ = 0) :
    let C1p : ℝ := 2 + Real.exp (2 + Real.exp 1)
    ∃ H : PowerSeries ℝ,
      (∀ s : ℕ, s ≤ N → PowerSeries.coeff s H = 0) ∧
      scaleSeries (perronRoot Λ)⁻¹ F₀ = dickmanPhi N * (1 + H) ∧
      Summable (fun s : ℕ => |PowerSeries.coeff s H| * r₀⁻¹ ^ s) ∧
      weightedL1Norm H r₀ ≤ 1 / (24 * C1p * (N : ℝ)) := by
  dsimp only at hτ_cond hws_ceil ⊢
  set C1p : ℝ := 2 + Real.exp (2 + Real.exp 1)
  have hC1_pos : 0 < C1p := by dsimp only [C1p]; positivity
  have hC1_gt100 : (100 : ℝ) < C1p := C1prime_gt_100
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  obtain ⟨h_nz, ⟨i₀, lam₁, hlam₁_pos, hΛi₀, hdom⟩, _, hTr⟩ := hBH
  have hpr : perronRoot Λ = lam₁ := perronRoot_eq_of_perron hlam₁_pos hΛi₀ hdom
  obtain ⟨hρ_pos, hρ_lt, hρ_le, _⟩ := secondaryRadius_spec hk h_nz hlam₁_pos hΛi₀ hdom
  rw [hpr] at hτ_lt_r0 hτ_cond hws_ceil hws_sum ⊢
  set ρ := secondaryRadius Λ
  set τ := ρ / lam₁
  set ratio := τ / r₀
  have hτ_pos : 0 < τ := div_pos hρ_pos hlam₁_pos
  have hratio_pos : 0 < ratio := div_pos hτ_pos hr₀_pos
  have hratio_lt1 : ratio < 1 := (div_lt_one hr₀_pos).mpr hτ_lt_r0
  have hHN_ge1 : (1 : ℝ) ≤ harmonicNum N := by
    unfold harmonicNum
    have hmem : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have h := Finset.single_le_sum (f := fun m : ℕ => (1 : ℝ) / (m : ℝ))
      (fun m _ => by positivity) hmem
    simpa using h
  -- Step 1: Define E_ε = exp(A_ε) where A_ε has coeff m = (tr_m(P) * lam₁^{-m}) / m for m ≥ N + 1
  let wTilde : Fin r → ℝ := fun j => ws j * lam₁⁻¹ ^ (ks j)
  let A_eps : PowerSeries ℝ :=
    PowerSeries.mk fun m =>
      if N + 1 ≤ m then
        (cyclePowerTrace ks ws m * lam₁⁻¹ ^ m) / (m : ℝ)
      else 0
  have hAeps_van : ∀ s : ℕ, s ≤ N → PowerSeries.coeff s A_eps = 0 := by
    intro s hs; simp only [A_eps, PowerSeries.coeff_mk]; simp [show ¬ N + 1 ≤ s by omega]
  have hAeps0 : PowerSeries.constantCoeff A_eps = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]; exact hAeps_van 0 (Nat.zero_le N)
  set E_eps : PowerSeries ℝ := PowerSeries.subst A_eps (PowerSeries.exp ℝ)
  -- Bound weightedL1Norm A_eps r₀ ≤ 1 / (144 * C1p * N)
  have hAeps_norm :
      Summable (fun s : ℕ => |PowerSeries.coeff s A_eps| * r₀⁻¹ ^ s) ∧
      weightedL1Norm A_eps r₀ ≤ 1 / (144 * C1p * (N : ℝ)) := by
    -- Express |coeff m A_eps| * r₀⁻¹ ^ m = ∑ j : Fin r, (if N+1 ≤ m ∧ ks j ∣ m then (1 / (m/ks j)) * (wTilde j * r₀⁻¹^(ks j))^(m/ks j) else 0)
    have hcoeff_eq : ∀ m : ℕ,
        |PowerSeries.coeff m A_eps| * r₀⁻¹ ^ m =
          ∑ j : Fin r,
            if N + 1 ≤ m ∧ ks j ∣ m then
              ((ks j : ℝ) / (m : ℝ)) * (wTilde j * r₀⁻¹ ^ (ks j)) ^ (m / ks j)
            else 0 := by
      intro m
      simp only [A_eps, PowerSeries.coeff_mk]
      by_cases hm : N + 1 ≤ m
      · have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        have htr_nn : 0 ≤ cyclePowerTrace ks ws m := by
          unfold cyclePowerTrace
          refine Finset.sum_nonneg fun j _ => by split_ifs; exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hws_pos j).le _); exact le_rfl
        simp only [hm, true_and, ↓reduceIte,
          abs_of_nonneg (div_nonneg (mul_nonneg htr_nn (pow_nonneg (inv_nonneg.mpr hlam₁_pos.le) m)) hmpos.le)]
        unfold cyclePowerTrace
        rw [Finset.sum_mul, Finset.sum_div, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hdiv : ks j ∣ m
        · simp only [hdiv, ↓reduceIte]
          have hmq : ks j * (m / ks j) = m := Nat.mul_div_cancel' hdiv
          dsimp only [wTilde]
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, hmq]; ring
        · simp [hdiv]
      · simp [hm]
    -- For each j : Fin r, bound ∑'_m (term j m) ≤ 2 * wTilde j ^ 2 * r₀⁻¹ ^ (2 * ks j)
    have hj_bound : ∀ j : Fin r,
        Summable (fun m : ℕ =>
          if N + 1 ≤ m ∧ ks j ∣ m then
            ((ks j : ℝ) / (m : ℝ)) * (wTilde j * r₀⁻¹ ^ (ks j)) ^ (m / ks j)
          else 0) ∧
        (∑' m : ℕ,
          if N + 1 ≤ m ∧ ks j ∣ m then
            ((ks j : ℝ) / (m : ℝ)) * (wTilde j * r₀⁻¹ ^ (ks j)) ^ (m / ks j)
          else 0) ≤
        2 * wTilde j / (288 * C1p * (k : ℝ) * (N : ℝ) * harmonicNum N) := by
      intro j
      set x : ℝ := wTilde j * r₀⁻¹ ^ (ks j)
      have hx_pos : 0 < x := mul_pos (mul_pos (hws_pos j) (pow_pos (inv_pos.mpr hlam₁_pos) _))
        (pow_pos (inv_pos.mpr hr₀_pos) _)
      have hceil_j : wTilde j * r₀⁻¹ ^ (2 * ks j) ≤ 1 / (288 * C1p * (k : ℝ) * (N : ℝ) * harmonicNum N) := by
        have h1 := hws_ceil j
        have hmul := mul_le_mul_of_nonneg_right h1 (pow_nonneg (inv_nonneg.mpr hr₀_pos.le) (2 * ks j))
        have hcancel : r₀ ^ (2 * ks j) / (288 * C1p * (k : ℝ) * (N : ℝ) * harmonicNum N) *
            r₀⁻¹ ^ (2 * ks j) = 1 / (288 * C1p * (k : ℝ) * (N : ℝ) * harmonicNum N) := by
          have hc : r₀ ^ (2 * ks j) * r₀⁻¹ ^ (2 * ks j) = 1 := by
            rw [← mul_pow, mul_inv_cancel₀ hr₀_pos.ne', one_pow]
          calc
            r₀ ^ (2 * ks j) / (288 * C1p * (k : ℝ) * (N : ℝ) * harmonicNum N) * r₀⁻¹ ^ (2 * ks j)
                = (r₀ ^ (2 * ks j) * r₀⁻¹ ^ (2 * ks j)) / (288 * C1p * (k : ℝ) * (N : ℝ) * harmonicNum N) := by ring
            _ = 1 / (288 * C1p * (k : ℝ) * (N : ℝ) * harmonicNum N) := by rw [hc]
        linarith
      have hx_le_half : x ≤ 1 / 2 := by
        have hpow_le : r₀ ^ (ks j) ≤ 1 := pow_le_one₀ hr₀_pos.le hr₀_lt1.le
        have hx_eq : x = (wTilde j * r₀⁻¹ ^ (2 * ks j)) * r₀ ^ (ks j) := by
          dsimp only [x]
          have hcancel : r₀⁻¹ ^ (ks j) * r₀ ^ (ks j) = 1 := by
            rw [← mul_pow, inv_mul_cancel₀ hr₀_pos.ne', one_pow]
          rw [two_mul, pow_add]
          linear_combination -wTilde j * r₀⁻¹ ^ (ks j) * hcancel
        rw [hx_eq]
        have hdenom : (2 : ℝ) ≤ 288 * C1p * (k : ℝ) * (N : ℝ) * harmonicNum N := by
          have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have hN14 : (14 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          have hC1p_ge1 : (1 : ℝ) ≤ C1p := by dsimp only [C1p]; linarith [Real.exp_pos (2 + Real.exp 1)]
          calc
            (2 : ℝ) ≤ 288 * 1 * 2 * 14 * 1 := by norm_num
            _ ≤ 288 * C1p * (k : ℝ) * (N : ℝ) * harmonicNum N := by gcongr
        have hsmall : 1 / (288 * C1p * (k : ℝ) * (N : ℝ) * harmonicNum N) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) hdenom
        have h1 : wTilde j * r₀⁻¹ ^ (2 * ks j) ≤ 1 / 2 := le_trans hceil_j hsmall
        have hwT_nn : 0 ≤ wTilde j := mul_nonneg (hws_pos j).le (pow_nonneg (inv_nonneg.mpr hlam₁_pos.le) _)
        nlinarith [mul_nonneg hwT_nn (pow_nonneg (inv_nonneg.mpr hr₀_pos.le) (2 * ks j))]
      -- Bound partial sums over range K by 2 * x^2
      have hpart : ∀ K : ℕ,
          ∑ m ∈ Finset.range K,
            (if N + 1 ≤ m ∧ ks j ∣ m then ((ks j : ℝ) / (m : ℝ)) * x ^ (m / ks j) else 0) ≤
          2 * x ^ 2 := by
        intro K
        rw [← Finset.sum_filter]
        -- Reindex m ↦ ℓ = m / ks j ∈ Icc 2 K
        have hinj : ∀ m ∈ (Finset.range K).filter (fun m => N + 1 ≤ m ∧ ks j ∣ m),
            2 ≤ m / ks j ∧ m / ks j < K + 2 := by
          intro m hm
          rw [Finset.mem_filter, Finset.mem_range] at hm
          have hks1 := (hks j).1
          have hksN := (hks j).2
          obtain ⟨q, hq⟩ := hm.2.2
          have hq_eq : m / ks j = q := by rw [hq, Nat.mul_div_cancel_left _ (by omega)]
          have hq2 : 2 ≤ q := by nlinarith
          have hqK : q < K + 2 := by nlinarith
          omega
        calc
          ∑ m ∈ (Finset.range K).filter (fun m => N + 1 ≤ m ∧ ks j ∣ m),
              ((ks j : ℝ) / (m : ℝ)) * x ^ (m / ks j)
              ≤ ∑ m ∈ (Finset.range K).filter (fun m => N + 1 ≤ m ∧ ks j ∣ m), x ^ (m / ks j) := by
                refine Finset.sum_le_sum fun m hm => ?_
                rw [Finset.mem_filter] at hm
                have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
                have hfrac : (ks j : ℝ) / (m : ℝ) ≤ 1 :=
                  (div_le_one hmpos).mpr (by exact_mod_cast (by have := (hks j).2; omega : ks j ≤ m))
                calc
                  ((ks j : ℝ) / (m : ℝ)) * x ^ (m / ks j) ≤ 1 * x ^ (m / ks j) :=
                    mul_le_mul_of_nonneg_right hfrac (pow_nonneg hx_pos.le _)
                  _ = x ^ (m / ks j) := one_mul _
          _ ≤ ∑ ℓ ∈ Finset.Icc 2 (K + 1), x ^ ℓ := by
                set S_m := (Finset.range K).filter (fun m => N + 1 ≤ m ∧ ks j ∣ m)
                have h_inj_div : Set.InjOn (fun m : ℕ => m / ks j) (S_m : Set ℕ) := by
                  intro m₁ hm₁ m₂ hm₂ heq
                  dsimp only at heq
                  rw [Finset.mem_coe, Finset.mem_filter] at hm₁ hm₂
                  have h1 := Nat.mul_div_cancel' hm₁.2.2
                  have h2 := Nat.mul_div_cancel' hm₂.2.2
                  rw [← h1, ← h2, heq]
                have h_img_sub : S_m.image (fun m : ℕ => m / ks j) ⊆ Finset.Icc 2 (K + 1) := by
                  intro ℓ hℓ
                  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hℓ
                  have := hinj m hm
                  rw [Finset.mem_Icc]; omega
                rw [← Finset.sum_image (fun a ha b hb h => h_inj_div ha hb h)]
                exact Finset.sum_le_sum_of_subset_of_nonneg h_img_sub (fun _ _ _ => pow_nonneg hx_pos.le _)
          _ ≤ 2 * x ^ 2 := by
                have hgeom : Summable (fun t : ℕ => x ^ (t + 2)) :=
                  (summable_nat_add_iff 2).mpr (summable_geometric_of_lt_one hx_pos.le (by linarith))
                have hsub : ∑ ℓ ∈ Finset.Icc 2 (K + 1), x ^ ℓ ≤ ∑' t : ℕ, x ^ (t + 2) := by
                  have hre : ∑ ℓ ∈ Finset.Icc 2 (K + 1), x ^ ℓ = ∑ t ∈ Finset.range K, x ^ (t + 2) := by
                    refine Finset.sum_bij (fun ℓ _ => ℓ - 2) ?_ ?_ ?_ ?_
                    · intro ℓ hℓ; rw [Finset.mem_Icc] at hℓ; rw [Finset.mem_range]; omega
                    · intro a ha b hb h; rw [Finset.mem_Icc] at ha hb; omega
                    · intro t ht; rw [Finset.mem_range] at ht; exact ⟨t + 2, Finset.mem_Icc.mpr (by omega), by omega⟩
                    · intro ℓ hℓ; rw [Finset.mem_Icc] at hℓ; rw [show ℓ - 2 + 2 = ℓ by omega]
                  rw [hre]
                  exact hgeom.sum_le_tsum (Finset.range K) (fun t _ => pow_nonneg hx_pos.le _)
                have hval : ∑' t : ℕ, x ^ (t + 2) = x ^ 2 / (1 - x) := by
                  have : (fun t : ℕ => x ^ (t + 2)) = fun t => x ^ 2 * x ^ t := by ext t; rw [pow_add]; ring
                  rw [this, tsum_mul_left, tsum_geometric_of_lt_one hx_pos.le (by linarith)]; ring
                have h2x : x ^ 2 / (1 - x) ≤ 2 * x ^ 2 := by
                  rw [div_le_iff₀ (by linarith)]; nlinarith
                linarith
      have hsum_j : Summable (fun m : ℕ =>
          if N + 1 ≤ m ∧ ks j ∣ m then ((ks j : ℝ) / (m : ℝ)) * x ^ (m / ks j) else 0) :=
        summable_of_sum_range_le (fun m => by split_ifs <;> positivity) hpart
      have htsum_j : (∑' m : ℕ,
          if N + 1 ≤ m ∧ ks j ∣ m then ((ks j : ℝ) / (m : ℝ)) * x ^ (m / ks j) else 0) ≤ 2 * x ^ 2 :=
        Real.tsum_le_of_sum_range_le (fun m => by split_ifs <;> positivity) hpart
      have hx2_eq : x ^ 2 = wTilde j * (wTilde j * r₀⁻¹ ^ (2 * ks j)) := by
        dsimp only [x]; rw [mul_pow, ← pow_mul, mul_comm (ks j) 2]; ring
      have h2x_le : 2 * x ^ 2 ≤ 2 * wTilde j / (288 * C1p * (k : ℝ) * (N : ℝ) * harmonicNum N) := by
        rw [hx2_eq]
        have hwT_nn : 0 ≤ wTilde j := mul_nonneg (hws_pos j).le (pow_nonneg (inv_nonneg.mpr hlam₁_pos.le) _)
        have h2w_nn : (0 : ℝ) ≤ 2 * wTilde j := mul_nonneg (by norm_num) hwT_nn
        have hmul := mul_le_mul_of_nonneg_left hceil_j h2w_nn
        linarith [show 2 * wTilde j * (1 / (288 * C1p * (k : ℝ) * (N : ℝ) * harmonicNum N)) =
          2 * wTilde j / (288 * C1p * (k : ℝ) * (N : ℝ) * harmonicNum N) by ring]
      exact ⟨hsum_j, le_trans htsum_j h2x_le⟩
    simp_rw [hcoeff_eq]
    have hsum_all : Summable (fun m : ℕ => ∑ j : Fin r,
        if N + 1 ≤ m ∧ ks j ∣ m then ((ks j : ℝ) / (m : ℝ)) * (wTilde j * r₀⁻¹ ^ (ks j)) ^ (m / ks j) else 0) :=
      summable_sum fun j _ => (hj_bound j).1
    refine ⟨hsum_all, ?_⟩
    unfold weightedL1Norm
    simp_rw [hcoeff_eq]
    rw [Summable.tsum_finsetSum (fun j _ => (hj_bound j).1)]
    calc
      ∑ j : Fin r, ∑' m : ℕ,
          (if N + 1 ≤ m ∧ ks j ∣ m then ((ks j : ℝ) / (m : ℝ)) * (wTilde j * r₀⁻¹ ^ (ks j)) ^ (m / ks j) else 0)
          ≤ ∑ j : Fin r, 2 * wTilde j / (288 * C1p * (k : ℝ) * (N : ℝ) * harmonicNum N) :=
            Finset.sum_le_sum fun j _ => (hj_bound j).2
      _ = 2 * (∑ j : Fin r, wTilde j) / (288 * C1p * (k : ℝ) * (N : ℝ) * harmonicNum N) := by
            rw [← Finset.sum_div, ← Finset.mul_sum]
      _ ≤ 2 * ((k : ℝ) * harmonicNum N) / (288 * C1p * (k : ℝ) * (N : ℝ) * harmonicNum N) := by
            refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hws_sum (by norm_num)) (by positivity)
      _ = 1 / (144 * C1p * (N : ℝ)) := by
            have hH_ne : harmonicNum N ≠ 0 := by linarith
            field_simp; ring
  -- Deduce ‖E_eps - 1‖_{r₀} ≤ 1 / (72 * C1p * N)
  obtain ⟨hE_sum, hE_exp⟩ := weightedL1Norm_subst_exp_sub_one hr₀_pos hAeps0 hAeps_norm.1
  have hE_norm : weightedL1Norm (E_eps - 1) r₀ ≤ 1 / (72 * C1p * (N : ℝ)) := by
    have hlog2 : 1 / (144 * C1p * (N : ℝ)) ≤ Real.log 2 := by
      have h1 : (2 : ℝ) ≤ 144 * C1p * (N : ℝ) := by
        have hN14 : (14 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        nlinarith
      have h2 : 1 / (144 * C1p * (N : ℝ)) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h1
      linarith [Real.log_two_gt_d9]
    have h2 := exp_sub_one_le_two_mul (weightedL1Norm_nonneg A_eps hr₀_pos) (le_trans hAeps_norm.2 hlog2)
    have h3 : 2 * (1 / (144 * C1p * (N : ℝ))) = 1 / (72 * C1p * (N : ℝ)) := by field_simp; ring
    linarith
  -- Step 2: Construct G_N_C = ∏_{j ≠ i₀} scaleSeriesC (Λ j / lam₁) (dickmanPhi N)
  let G_N_C : PowerSeries ℂ :=
    ∏ j ∈ Finset.univ.erase i₀, scaleSeriesC (Λ j / (lam₁ : ℂ)) (dickmanPhi N)
  obtain ⟨hGN_van_s, hGN_c0, hGN_sum, hGN_le⟩ :=
    adaptive_GN_bound N hN Λ i₀ lam₁ ρ r₀ hlam₁_pos hr₀_pos hρ_pos hρ_le hτ_lt_r0 hτ_cond
  -- Step 3: Prove (scaleSeries lam₁⁻¹ F₀)_ℂ = (dickmanPhi N)_ℂ * G_N_C * (E_eps)_ℂ via log-deriv uniqueness!
  have hPhi_unit : IsUnit (dickmanPhi N) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
      dickmanPhi_coeff_zero]
    exact isUnit_one
  obtain ⟨uPhi, huPhi⟩ := hPhi_unit
  let H : PowerSeries ℝ := scaleSeries lam₁⁻¹ F₀ * (uPhi⁻¹ : (PowerSeries ℝ)ˣ) - 1
  have hF0_eq : scaleSeries lam₁⁻¹ F₀ = dickmanPhi N * (1 + H) := by
    dsimp only [H]
    rw [add_sub_cancel, ← mul_assoc, mul_comm (dickmanPhi N), mul_assoc, ← huPhi, Units.mul_inv, mul_one]
  -- Prove H.map ofRealHom = G_N_C * E_eps.map ofRealHom - 1
  have hH_map_eq : H.map Complex.ofRealHom = G_N_C * E_eps.map Complex.ofRealHom - 1 := by
    have hprod :
        (scaleSeries lam₁⁻¹ F₀).map Complex.ofRealHom =
          (dickmanPhi N).map Complex.ofRealHom * (G_N_C * E_eps.map Complex.ofRealHom) :=
      adaptive_log_deriv_prod N Λ i₀ lam₁ hlam₁_pos hΛi₀ qR hq r ks ws F₀ (fun j => (hks j).1)
        hF₀_mul hF₀_0 hF₀_van G_N_C rfl hGN_c0 A_eps E_eps rfl hAeps0 rfl
    have h1 := congrArg (PowerSeries.map Complex.ofRealHom) hF0_eq
    rw [map_mul, map_add, map_one, hprod] at h1
    have hPhiC_unit : IsUnit ((dickmanPhi N).map Complex.ofRealHom) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
        PowerSeries.coeff_map, dickmanPhi_coeff_zero, map_one]
      exact isUnit_one
    have h2 := hPhiC_unit.mul_left_cancel h1
    linear_combination -h2
  -- Step 4: Transfer vanishing + weighted norm bound from H.map = (G_N_C - 1) + (E_eps - 1)_ℂ + (G_N_C - 1)*(E_eps - 1)_ℂ
  have hH_van : ∀ s : ℕ, s ≤ N → PowerSeries.coeff s H = 0 := by
    intro s hs
    have hE_van : ∀ m : ℕ, m ≤ N → PowerSeries.coeff m (E_eps - 1) = 0 := by
      intro m hm
      rcases m with _ | m
      · rw [PowerSeries.coeff_zero_eq_constantCoeff, map_sub, constantCoeff_subst_exp hAeps0, map_one, sub_self]
      · have h1 : PowerSeries.coeff (m + 1) (E_eps - 1) = PowerSeries.coeff (m + 1) E_eps := by simp
        rw [h1, coeff_subst_exp_eq_sum hAeps0 (m + 1)]
        refine Finset.sum_eq_zero fun r _ => ?_
        rcases r with _ | r
        · simp
        · rw [coeff_pow_eq_zero_of_le hAeps_van (r + 1) (m + 1) (by omega) (by nlinarith), mul_zero]
    have hGN_van' : ∀ m : ℕ, m ≤ N → PowerSeries.coeff m (G_N_C - 1) = 0 := by
      intro m hm
      rcases m with _ | m
      · rw [PowerSeries.coeff_zero_eq_constantCoeff, map_sub, hGN_c0, map_one, sub_self]
      · rw [map_sub, hGN_van_s (m + 1) (by omega) hm, PowerSeries.coeff_one]
        simp
    have hC := congrArg (PowerSeries.coeff s) hH_map_eq
    have hsplit : G_N_C * E_eps.map Complex.ofRealHom - 1 =
        (G_N_C - 1) + (E_eps - 1).map Complex.ofRealHom + (G_N_C - 1) * (E_eps - 1).map Complex.ofRealHom := by
      rw [map_sub, map_one]; ring
    rw [hsplit, map_add, map_add, hGN_van' s hs, zero_add,
      PowerSeries.coeff_map Complex.ofRealHom s (E_eps - 1), hE_van s hs,
      map_zero, zero_add, PowerSeries.coeff_mul] at hC
    have hprod0 : ∑ p ∈ Finset.antidiagonal s,
        PowerSeries.coeff p.1 (G_N_C - 1) * PowerSeries.coeff p.2 ((E_eps - 1).map Complex.ofRealHom) = 0 :=
      Finset.sum_eq_zero fun p hp => by rw [Finset.mem_antidiagonal] at hp; rw [hGN_van' p.1 (by omega), zero_mul]
    rw [hprod0, PowerSeries.coeff_map, Complex.ofRealHom_eq_coe] at hC
    exact Complex.ofReal_injective (by simpa using hC)
  have hnorm_eq : ∀ s : ℕ, |PowerSeries.coeff s H| * r₀⁻¹ ^ s =
      ‖PowerSeries.coeff s ((G_N_C - 1) + (E_eps - 1).map Complex.ofRealHom +
        (G_N_C - 1) * (E_eps - 1).map Complex.ofRealHom)‖ * r₀⁻¹ ^ s := by
    intro s
    have hC := congrArg (PowerSeries.coeff s) hH_map_eq
    have hsplit : G_N_C * E_eps.map Complex.ofRealHom - 1 =
        (G_N_C - 1) + (E_eps - 1).map Complex.ofRealHom + (G_N_C - 1) * (E_eps - 1).map Complex.ofRealHom := by
      rw [map_sub, map_one]; ring
    rw [hsplit] at hC
    rw [← hC, PowerSeries.coeff_map, Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs]
  have hE_C_sum : Summable (fun s : ℕ => ‖PowerSeries.coeff s ((E_eps - 1).map Complex.ofRealHom)‖ * r₀⁻¹ ^ s) := by
    have heq : (fun s : ℕ => ‖PowerSeries.coeff s ((E_eps - 1).map Complex.ofRealHom)‖ * r₀⁻¹ ^ s) =
        fun s => |PowerSeries.coeff s (E_eps - 1)| * r₀⁻¹ ^ s := by
      ext s; rw [PowerSeries.coeff_map, Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs]
    rw [heq]; exact hE_sum
  have hE_C_le : (∑' s : ℕ, ‖PowerSeries.coeff s ((E_eps - 1).map Complex.ofRealHom)‖ * r₀⁻¹ ^ s) ≤
      1 / (72 * C1p * (N : ℝ)) := by
    have heq : (fun s : ℕ => ‖PowerSeries.coeff s ((E_eps - 1).map Complex.ofRealHom)‖ * r₀⁻¹ ^ s) =
        fun s => |PowerSeries.coeff s (E_eps - 1)| * r₀⁻¹ ^ s := by
      ext s; rw [PowerSeries.coeff_map, Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs]
    rw [heq]; exact hE_norm
  obtain ⟨hadd1_s, hadd1_le⟩ := weightedL1C_add_le hr₀_pos hGN_sum hE_C_sum
  obtain ⟨hmul_s, hmul_le⟩ := weightedL1C_mul_le hr₀_pos hGN_sum hE_C_sum
  obtain ⟨hadd2_s, hadd2_le⟩ := weightedL1C_add_le hr₀_pos hadd1_s hmul_s
  refine ⟨H, hH_van, hF0_eq, ?_, ?_⟩
  · simp_rw [hnorm_eq]; exact hadd2_s
  · unfold weightedL1Norm
    simp_rw [hnorm_eq]
    have hprod_le :
        (∑' s : ℕ, ‖PowerSeries.coeff s (G_N_C - 1)‖ * r₀⁻¹ ^ s) *
          (∑' s : ℕ, ‖PowerSeries.coeff s ((E_eps - 1).map Complex.ofRealHom)‖ * r₀⁻¹ ^ s) ≤
        (1 / (72 * C1p * (N : ℝ))) * (1 / (72 * C1p * (N : ℝ))) :=
      mul_le_mul hGN_le hE_C_le (tsum_nonneg fun s => by positivity) (by positivity)
    have hsq_le : (1 / (72 * C1p * (N : ℝ))) * (1 / (72 * C1p * (N : ℝ))) ≤ 1 / (72 * C1p * (N : ℝ)) := by
      have hle1 : 1 / (72 * C1p * (N : ℝ)) ≤ 1 := by
        have hN14 : (14 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        refine (div_le_one (by positivity)).mpr ?_
        calc (1 : ℝ) ≤ 72 * 100 * 14 := by norm_num
          _ ≤ 72 * C1p * (N : ℝ) := by gcongr
      exact mul_le_of_le_one_right (by positivity) hle1
    have h3eq : 1 / (72 * C1p * (N : ℝ)) + 1 / (72 * C1p * (N : ℝ)) + 1 / (72 * C1p * (N : ℝ)) =
        1 / (24 * C1p * (N : ℝ)) := by field_simp; ring
    have hcomb : (∑' s : ℕ, ‖PowerSeries.coeff s ((G_N_C - 1) + (E_eps - 1).map Complex.ofRealHom +
          (G_N_C - 1) * (E_eps - 1).map Complex.ofRealHom)‖ * r₀⁻¹ ^ s) ≤
        1 / (72 * C1p * (N : ℝ)) + 1 / (72 * C1p * (N : ℝ)) + 1 / (72 * C1p * (N : ℝ)) :=
      le_trans hadd2_le (add_le_add (le_trans hadd1_le (add_le_add hGN_le hE_C_le))
        (le_trans hmul_le (le_trans hprod_le hsq_le)))
    exact h3eq ▸ hcomb

end BoyleHandelman.Proofs
