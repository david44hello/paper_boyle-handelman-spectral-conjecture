/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import BoyleHandelman.Proofs.Dickman
public import BoyleHandelman.Proofs.ExamplesCore
import all BoyleHandelman.Proofs.ExamplesCore
public import BoyleHandelman.Proofs.JLL
import all BoyleHandelman.Defs.Basic
import all BoyleHandelman.Defs.Construction
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace BoyleHandelman.Proofs

open BoyleHandelman

/-! ### Part 1: Reciprocal characteristic determinant -> `HasNonzeroSpectrum` & Example 3 traces -/

private lemma natDegree_charMatRecip_det_le {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) :
    (charMatRecip A).det.natDegree ≤ D := by
  rw [Matrix.det_apply]
  refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le D, fun σ _ => ?_⟩
  refine le_trans (Polynomial.natDegree_smul_le _ _) ?_
  refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
  calc
    ∑ i : Fin D, (charMatRecip A (σ i) i).natDegree
        ≤ ∑ _i : Fin D, 1 := by
          refine Finset.sum_le_sum fun i _ => ?_
          unfold charMatRecip
          by_cases h : σ i = i
          · simp only [Matrix.sub_apply, Matrix.one_apply, h, ↓reduceIte, Matrix.smul_apply,
              Matrix.map_apply, smul_eq_mul]
            refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) ?_)
            refine le_trans Polynomial.natDegree_mul_le ?_
            simp
          · simp only [Matrix.sub_apply, Matrix.one_apply, h, ↓reduceIte, Matrix.smul_apply,
              Matrix.map_apply, smul_eq_mul, zero_sub, Polynomial.natDegree_neg]
            refine le_trans Polynomial.natDegree_mul_le ?_
            simp
    _ = D := by simp

private lemma natDegree_qPoly_eq {k : ℕ} (Λ : Fin k → ℂ) (h_nz : ∀ j : Fin k, Λ j ≠ 0) :
    (qPoly Λ).natDegree = k := by
  unfold qPoly
  have h1 : ∀ j : Fin k, (1 - Polynomial.C (Λ j) * Polynomial.X).natDegree = 1 := by
    intro j
    refine le_antisymm ?_ ?_
    · refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) ?_)
      exact le_trans Polynomial.natDegree_mul_le (by simp)
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      simp [Polynomial.coeff_one, h_nz j]
  have hne : ∀ j : Fin k, (1 - Polynomial.C (Λ j) * Polynomial.X : Polynomial ℂ) ≠ 0 := by
    intro j h0
    have := congrArg (fun p => Polynomial.eval 0 p) h0
    simp at this
  rw [Polynomial.natDegree_prod Finset.univ _ (fun j _ => hne j)]
  simp [h1]

/-- If `det(I - tA) = qR` where `qR` maps to `qPoly Λ` over `ℂ` and all entries of `Λ` are nonzero,
then `HasNonzeroSpectrum A Λ`. -/
theorem hasNonzeroSpectrum_of_charMatRecip_det {D k : ℕ}
    (A : Matrix (Fin D) (Fin D) ℝ) (Λ : Fin k → ℂ)
    (h_nz : ∀ j : Fin k, Λ j ≠ 0)
    (qR : Polynomial ℝ) (hq : qR.map Complex.ofRealHom = qPoly Λ)
    (hdet : (charMatRecip A).det = qR) :
    HasNonzeroSpectrum A Λ := by
  have hk_le_D : k ≤ D := by
    have h1 : (qPoly Λ).natDegree = k := natDegree_qPoly_eq Λ h_nz
    have h2 : (qR.map Complex.ofRealHom).natDegree ≤ qR.natDegree := Polynomial.natDegree_map_le
    have h3 : qR.natDegree ≤ D := hdet ▸ natDegree_charMatRecip_det_le A
    rw [hq] at h2
    omega
  refine ⟨h_nz, hk_le_D, ?_⟩
  set AC : Matrix (Fin D) (Fin D) ℂ := A.map Complex.ofReal
  have heval_eq : ∀ z : ℂ, z ≠ 0 →
      AC.charpoly.eval z = (Polynomial.X ^ (D - k) * pPoly Λ).eval z := by
    intro z hz
    let φ : Polynomial ℝ →+* ℂ :=
      (Polynomial.evalRingHom z⁻¹).comp (Polynomial.mapRingHom Complex.ofRealHom)
    have hdet_eval : φ (charMatRecip A).det = ((charMatRecip A).map φ).det :=
      RingHom.map_det φ (charMatRecip A)
    have hmat_eq : (charMatRecip A).map φ =
        z⁻¹ • (z • (1 : Matrix (Fin D) (Fin D) ℂ) - AC) := by
      ext i j
      simp only [Matrix.map_apply, charMatRecip, Matrix.sub_apply, Matrix.one_apply,
        Matrix.smul_apply, smul_eq_mul, φ, RingHom.comp_apply, Polynomial.coe_mapRingHom,
        Polynomial.coe_evalRingHom, AC]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul,
          Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_one,
          Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, Complex.ofRealHom_eq_coe]
        field_simp [hz]
      · simp only [hij, ↓reduceIte, zero_sub, Polynomial.map_neg, Polynomial.map_mul,
          Polynomial.map_X, Polynomial.map_C, Polynomial.eval_neg, Polynomial.eval_mul,
          Polynomial.eval_X, Polynomial.eval_C, Complex.ofRealHom_eq_coe, mul_zero]
        ring
    have hchar_eval : AC.charpoly.eval z = (z • (1 : Matrix (Fin D) (Fin D) ℂ) - AC).det := by
      unfold Matrix.charpoly Matrix.charmatrix
      rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
      congr 1; ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply,
        Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Polynomial.coe_evalRingHom]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    have hLHS : (qPoly Λ).eval z⁻¹ = (z⁻¹) ^ D * AC.charpoly.eval z := by
      have hφ_q : φ (charMatRecip A).det = (qPoly Λ).eval z⁻¹ := by
        rw [hdet]
        simp only [φ, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.coe_evalRingHom, hq]
      rw [← hφ_q, hdet_eval, hmat_eq, Matrix.det_smul, Fintype.card_fin, hchar_eval]
    have hq_to_p : z ^ k * (qPoly Λ).eval z⁻¹ = (pPoly Λ).eval z := by
      unfold qPoly pPoly
      rw [Polynomial.eval_prod, Polynomial.eval_prod]
      have hzk : z ^ k = ∏ _j : Fin k, z := by simp
      rw [hzk, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      field_simp [hz]
    have hpow_split : z ^ D = z ^ (D - k) * z ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hk_le_D]
    have hmul_zD : z ^ D * (z⁻¹) ^ D = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hz, one_pow]
    have hres : AC.charpoly.eval z = (Polynomial.X ^ (D - k) * pPoly Λ).eval z := calc
      AC.charpoly.eval z = (z ^ D * (z⁻¹) ^ D) * AC.charpoly.eval z := by rw [hmul_zD, one_mul]
      _ = z ^ D * ((z⁻¹) ^ D * AC.charpoly.eval z) := by ring
      _ = z ^ D * (qPoly Λ).eval z⁻¹ := by rw [← hLHS]
      _ = z ^ (D - k) * (z ^ k * (qPoly Λ).eval z⁻¹) := by rw [hpow_split]; ring
      _ = z ^ (D - k) * (pPoly Λ).eval z := by rw [hq_to_p]
      _ = (Polynomial.X ^ (D - k) * pPoly Λ).eval z := by simp
    exact hres
  set diffP : Polynomial ℂ := AC.charpoly - Polynomial.X ^ (D - k) * pPoly Λ
  have hdiff0 : diffP = 0 := by
    by_contra hne
    have hsub : ∀ n : ℕ, ((n + 1 : ℕ) : ℂ) ∈ diffP.roots := by
      intro n
      rw [Polynomial.mem_roots hne, Polynomial.IsRoot]
      have hne0 : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      simp only [diffP, Polynomial.eval_sub, heval_eq _ hne0, sub_self]
    have hinj : Function.Injective (fun n : ℕ => ((n + 1 : ℕ) : ℂ)) := by
      intro a b hab
      have : (a + 1 : ℕ) = b + 1 := Nat.cast_injective hab
      omega
    have hcard : ∀ M : ℕ, M ≤ diffP.roots.toFinset.card := by
      intro M
      have hsubM : (Finset.range M).image (fun n : ℕ => ((n + 1 : ℕ) : ℂ)) ⊆ diffP.roots.toFinset := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨n, _, rfl⟩
        exact Multiset.mem_toFinset.mpr (hsub n)
      calc
        M = (Finset.range M).card := (Finset.card_range M).symm
        _ = ((Finset.range M).image (fun n : ℕ => ((n + 1 : ℕ) : ℂ))).card :=
            (Finset.card_image_of_injective _ hinj).symm
        _ ≤ diffP.roots.toFinset.card := Finset.card_le_card hsubM
    have := hcard (diffP.roots.toFinset.card + 1)
    omega
  exact sub_eq_zero.mp hdiff0

/-- General Newton trace identity from `det(I - tA) = q`:
`-X * q'(X) = q(X) * ∑_{n ≥ 1} tr(A^n) X^n` as formal power series over `ℝ`. -/
theorem neg_X_mul_deriv_charMatRecip_det {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) :
    -PowerSeries.X * PowerSeries.derivative ((charMatRecip A).det : PowerSeries ℝ) =
      ((charMatRecip A).det : PowerSeries ℝ) *
        PowerSeries.mk (fun n => if 1 ≤ n then Matrix.trace (A ^ n) else 0) := by
  set AC : Matrix (Fin D) (Fin D) ℂ := A.map Complex.ofReal
  have hsplits : AC.charpoly.Splits := IsAlgClosed.splits AC.charpoly
  have hcard : AC.charpoly.roots.card = D := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots hsplits, Matrix.charpoly_natDegree_eq_dim,
      Fintype.card_fin]
  have hlen : AC.charpoly.roots.toList.length = D := by simp [hcard]
  let Λ : Fin D → ℂ := fun j => AC.charpoly.roots.toList[j.val]'(by omega)
  have hmult_eq : Multiset.ofList (List.ofFn Λ) = AC.charpoly.roots := by
    have hofFn : List.ofFn Λ = AC.charpoly.roots.toList := by
      refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 => by simp [Λ]
    rw [hofFn]
    exact Multiset.coe_toList _
  have hchar_eq : AC.charpoly = pPoly Λ := by
    have h1 := Polynomial.Splits.eq_prod_roots_of_monic hsplits AC.charpoly_monic
    rw [h1, ← hmult_eq]
    unfold pPoly
    rw [Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn]
    rfl
  have hq_eq : (charMatRecip A).det.map Complex.ofRealHom = qPoly Λ := by
    have heval : ∀ z : ℂ, z ≠ 0 →
        ((charMatRecip A).det.map Complex.ofRealHom).eval z⁻¹ = (qPoly Λ).eval z⁻¹ := by
      intro z hz
      let φ : Polynomial ℝ →+* ℂ :=
        (Polynomial.evalRingHom z⁻¹).comp (Polynomial.mapRingHom Complex.ofRealHom)
      have hdet_eval : φ (charMatRecip A).det = ((charMatRecip A).map φ).det :=
        RingHom.map_det φ (charMatRecip A)
      have hmat_eq : (charMatRecip A).map φ =
          z⁻¹ • (z • (1 : Matrix (Fin D) (Fin D) ℂ) - AC) := by
        ext i j
        simp only [Matrix.map_apply, charMatRecip, Matrix.sub_apply, Matrix.one_apply,
          Matrix.smul_apply, smul_eq_mul, φ, RingHom.comp_apply, Polynomial.coe_mapRingHom,
          Polynomial.coe_evalRingHom, AC]
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul,
            Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_one,
            Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, Complex.ofRealHom_eq_coe]
          field_simp [hz]
        · simp only [hij, ↓reduceIte, zero_sub, Polynomial.map_neg, Polynomial.map_mul,
            Polynomial.map_X, Polynomial.map_C, Polynomial.eval_neg, Polynomial.eval_mul,
            Polynomial.eval_X, Polynomial.eval_C, Complex.ofRealHom_eq_coe, mul_zero]
          ring
      have hchar_eval : AC.charpoly.eval z = (z • (1 : Matrix (Fin D) (Fin D) ℂ) - AC).det := by
        unfold Matrix.charpoly Matrix.charmatrix
        rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
        congr 1; ext i j
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply,
          Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Polynomial.coe_evalRingHom]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      have hLHS : ((charMatRecip A).det.map Complex.ofRealHom).eval z⁻¹ =
          (z⁻¹) ^ D * AC.charpoly.eval z := by
        change φ (charMatRecip A).det = _
        rw [hdet_eval, hmat_eq, Matrix.det_smul, Fintype.card_fin, hchar_eval]
      have hRHS : (z⁻¹) ^ D * (pPoly Λ).eval z = (qPoly Λ).eval z⁻¹ := by
        unfold qPoly pPoly
        rw [Polynomial.eval_prod, Polynomial.eval_prod]
        have hzk : (z⁻¹) ^ D = ∏ _j : Fin D, z⁻¹ := by simp
        rw [hzk, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X]
        field_simp [hz]
      rw [hLHS, hchar_eq, hRHS]
    set diffP : Polynomial ℂ := (charMatRecip A).det.map Complex.ofRealHom - qPoly Λ
    have hdiff0 : diffP = 0 := by
      by_contra hne
      have hsub : ∀ n : ℕ, (((n + 1 : ℕ) : ℂ)⁻¹) ∈ diffP.roots := by
        intro n
        rw [Polynomial.mem_roots hne, Polynomial.IsRoot]
        have hne0 : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
        simp only [diffP, Polynomial.eval_sub, heval _ hne0, sub_self]
      have hinj : Function.Injective (fun n : ℕ => (((n + 1 : ℕ) : ℂ)⁻¹)) := by
        intro a b hab
        have h1 := inv_injective hab
        have : (a + 1 : ℕ) = b + 1 := Nat.cast_injective h1
        omega
      have hcard' : ∀ M : ℕ, M ≤ diffP.roots.toFinset.card := by
        intro M
        have hsubM : (Finset.range M).image (fun n : ℕ => (((n + 1 : ℕ) : ℂ)⁻¹)) ⊆ diffP.roots.toFinset := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨n, _, rfl⟩
          exact Multiset.mem_toFinset.mpr (hsub n)
        calc
          M = (Finset.range M).card := (Finset.card_range M).symm
          _ = ((Finset.range M).image (fun n : ℕ => (((n + 1 : ℕ) : ℂ)⁻¹))).card :=
              (Finset.card_image_of_injective _ hinj).symm
          _ ≤ diffP.roots.toFinset.card := Finset.card_le_card hsubM
      have := hcard' (diffP.roots.toFinset.card + 1)
      omega
    exact sub_eq_zero.mp hdiff0
  have htr_eq : ∀ n : ℕ, 1 ≤ n → ((Matrix.trace (A ^ n) : ℝ) : ℂ) = powerTrace Λ n := by
    intro n hn
    have hAC_pow : ∀ m : ℕ, (A ^ m).map Complex.ofReal = AC ^ m := by
      intro m
      induction m with
      | zero => ext i j; by_cases h : i = j <;> simp [h]
      | succ m ihm =>
        rw [pow_succ, pow_succ, ← ihm]
        ext i j; simp [Matrix.mul_apply, AC]
    have htr_map : ((Matrix.trace (A ^ n) : ℝ) : ℂ) = Matrix.trace (AC ^ n) := by
      rw [← hAC_pow n]
      simp [Matrix.trace, Matrix.diag]
    rw [htr_map, matrix_trace_pow_eq_sum_roots_charpoly AC n hn, ← hmult_eq]
    unfold powerTrace
    rw [Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn]
    rfl
  have hC := neg_X_mul_deriv_qPoly Λ
  ext n
  have hCn := congrArg (PowerSeries.coeff n) hC
  refine Complex.ofReal_injective ?_
  have hmapL : ((PowerSeries.coeff n (-PowerSeries.X * PowerSeries.derivative ((charMatRecip A).det : PowerSeries ℝ)) : ℝ) : ℂ) =
      PowerSeries.coeff n (-PowerSeries.X * PowerSeries.derivative (qPoly Λ : PowerSeries ℂ)) := by
    rw [← hq_eq]
    rcases n with _ | n
    · simp
    · simp [PowerSeries.coeff_derivative]
  have hmapR : ((PowerSeries.coeff n (((charMatRecip A).det : PowerSeries ℝ) *
        PowerSeries.mk (fun m => if 1 ≤ m then Matrix.trace (A ^ m) else 0)) : ℝ) : ℂ) =
      PowerSeries.coeff n ((qPoly Λ : PowerSeries ℂ) *
        PowerSeries.mk (fun m => if 1 ≤ m then powerTrace Λ m else 0)) := by
    rw [← hq_eq, PowerSeries.coeff_mul, PowerSeries.coeff_mul, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Complex.ofReal_mul, Polynomial.coeff_coe, Polynomial.coeff_map,
      Complex.ofRealHom_eq_coe, PowerSeries.coeff_mk]
    congr 1
    split_ifs with h
    · exact htr_eq p.2 h
    · simp
  rw [hmapL, hmapR]
  exact hCn

/-- Example 3 trace check: `det(I - tA) = 1 - (2 + 2√10)t³ - t⁴ + 2t⁶` implies
`tr(A) = tr(A²) = tr(A⁵) = 0`. -/
theorem traces_zero_of_charMatRecip_det_ex3 {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ)
    (hdet : (charMatRecip A).det =
      1 - Polynomial.C (2 + 2 * Real.sqrt 10) * Polynomial.X ^ 3 -
        Polynomial.X ^ 4 + Polynomial.C 2 * Polynomial.X ^ 6) :
    Matrix.trace A = 0 ∧ Matrix.trace (A ^ 2) = 0 ∧ Matrix.trace (A ^ 5) = 0 := by
  have hid := neg_X_mul_deriv_charMatRecip_det A
  rw [hdet] at hid
  set q : Polynomial ℝ :=
    1 - Polynomial.C (2 + 2 * Real.sqrt 10) * Polynomial.X ^ 3 -
      Polynomial.X ^ 4 + Polynomial.C 2 * Polynomial.X ^ 6
  have hq0 : q.coeff 0 = 1 := by
    simp only [q, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_X_pow]; norm_num
  have hq1 : q.coeff 1 = 0 := by
    simp only [q, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_X_pow]; norm_num
  have hq2 : q.coeff 2 = 0 := by
    simp only [q, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_X_pow]; norm_num
  have hq3 : q.coeff 3 = -(2 + 2 * Real.sqrt 10) := by
    simp only [q, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_X_pow]; norm_num
  have hq4 : q.coeff 4 = -1 := by
    simp only [q, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_X_pow]; norm_num
  have hq5 : q.coeff 5 = 0 := by
    simp only [q, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_X_pow]; norm_num
  have hc1 := congrArg (PowerSeries.coeff 1) hid
  have hc2 := congrArg (PowerSeries.coeff 2) hid
  have hc5 := congrArg (PowerSeries.coeff 5) hid
  have hL : ∀ n : ℕ, 1 ≤ n →
      PowerSeries.coeff n (-PowerSeries.X * PowerSeries.derivative (q : PowerSeries ℝ)) =
        -((n : ℝ) * q.coeff n) := by
    intro n hn
    cases n with
    | zero => omega
    | succ m =>
      simp only [neg_mul, map_neg, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
        Polynomial.coeff_coe]
      push_cast; ring
  have htr1 : Matrix.trace A = 0 := by
    rw [hL 1 (by omega), hq1, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i (q : PowerSeries ℝ) *
        PowerSeries.coeff j (PowerSeries.mk (fun n => if 1 ≤ n then Matrix.trace (A ^ n) else 0)))] at hc1
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Polynomial.coeff_coe, PowerSeries.coeff_mk, hq0] at hc1
    norm_num at hc1; linarith
  have htr2 : Matrix.trace (A ^ 2) = 0 := by
    rw [hL 2 (by omega), hq2, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i (q : PowerSeries ℝ) *
        PowerSeries.coeff j (PowerSeries.mk (fun n => if 1 ≤ n then Matrix.trace (A ^ n) else 0)))] at hc2
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Polynomial.coeff_coe, PowerSeries.coeff_mk, hq0, hq1] at hc2
    norm_num at hc2; linarith
  have htr5 : Matrix.trace (A ^ 5) = 0 := by
    rw [hL 5 (by omega), hq5, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i (q : PowerSeries ℝ) *
        PowerSeries.coeff j (PowerSeries.mk (fun n => if 1 ≤ n then Matrix.trace (A ^ n) else 0)))] at hc5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Polynomial.coeff_coe, PowerSeries.coeff_mk, hq0, hq1, hq2, hq3, hq4, htr2] at hc5
    norm_num at hc5; linarith
  exact ⟨htr1, htr2, htr5⟩

/-! ### Part 2: Ultra-fast 2-Hub Primitivity Checker (O(k₀) kernel bitmask steps!) -/

/-- Reverse adjacency bitmask array (`revAdj[v]` has bit `u` set if `(u, v)` is an edge). -/
def buildRevAdjMask (D : ℕ) (edges : List (ℕ × ℕ)) : Array ℕ :=
  buildAdjMask D (edges.map Prod.swap)

/-- Build `[init, step init, step^2 init, ..., step^maxT init]` as an array of length `maxT + 1`. -/
def stepTable (D : ℕ) (mat : Array ℕ) (init maxT : ℕ) : Array ℕ :=
  let rec go (rem : ℕ) (cur : ℕ) (acc : Array ℕ) : Array ℕ :=
    match rem with
    | 0 => acc
    | n + 1 =>
      let nxt := stepMask D mat cur
      go n nxt (acc.push nxt)
  go maxT init #[init]

/-- Given hub specs `(hubVertex, [t_1, t_2, ...])`, compute the list of `(rMask, fMask)` pairs
where `rMask = revStep^t (1 <<< v)` and `fMask = fwdStep^{k0 - t} (1 <<< v)`. -/
def hubCoverPairs (D k0 : ℕ) (adj revAdj : Array ℕ) (specs : List (ℕ × List ℕ)) : List (ℕ × ℕ) :=
  specs.flatMap fun (v, ts) =>
    let maxR := ts.foldl max 0
    let maxF := ts.foldl (fun m t => max m (k0 - t)) 0
    let rTab := stepTable D revAdj (1 <<< v) maxR
    let fTab := stepTable D adj (1 <<< v) maxF
    ts.map fun t => (rTab.getD t 0, fTab.getD (k0 - t) 0)

/-- Check that every row `i < D` is 100% covered by the OR of `fMask` over pairs `(rMask, fMask)`
with bit `i` set in `rMask`, and every `t ≤ k0` and `v < D`. -/
def checkHubCover (D k0 : ℕ) (adj revAdj : Array ℕ) (specs : List (ℕ × List ℕ)) : Bool :=
  let okSpecs := specs.all fun (v, ts) => v < D && ts.all (fun t => t ≤ k0)
  let pairs := hubCoverPairs D k0 adj revAdj specs
  let full := (1 <<< D) - 1
  let rec checkRows (rem : ℕ) : Bool :=
    match rem with
    | 0 => true
    | i + 1 =>
      let cov := pairs.foldl (fun acc p =>
        if ((p.1 >>> i) &&& 1) == 1 then acc ||| p.2 else acc) 0
      (cov == full) && checkRows i
  okSpecs && checkRows D

private lemma stepTable_go_spec (D : ℕ) (mat : Array ℕ) :
    ∀ (rem : ℕ) (cur : ℕ) (acc : Array ℕ),
      1 ≤ acc.size →
      acc.getD (acc.size - 1) 0 = cur →
      ∀ t ≤ rem,
        (stepTable.go D mat rem cur acc).getD (acc.size - 1 + t) 0 = iterStepMask D mat t cur := by
  intro rem
  induction rem with
  | zero =>
    intro cur acc _ hlast t ht
    have ht0 : t = 0 := by omega
    subst ht0
    simpa [stepTable.go, iterStepMask] using hlast
  | succ n ih =>
    intro cur acc hacc hlast t ht
    unfold stepTable.go
    set nxt := stepMask D mat cur
    have hpush_sz : (acc.push nxt).size = acc.size + 1 := Array.size_push ..
    have hpush_last : (acc.push nxt).getD ((acc.push nxt).size - 1) 0 = nxt := by
      simp [Array.getD, hpush_sz]
    rcases t with _ | t
    · -- t = 0: stays at acc.size - 1
      have hkeep : ∀ (r : ℕ) (c : ℕ) (a : Array ℕ) (idx : ℕ),
          idx < a.size → (stepTable.go D mat r c a).getD idx 0 = a.getD idx 0 := by
        intro r
        induction r with
        | zero => intro _ _ _ _; rfl
        | succ m ihm =>
          intro c a idx hidx
          unfold stepTable.go
          rw [ihm _ _ idx (by simp; omega)]
          have hlt2 : idx < (a.push (stepMask D mat c)).size := by simp; omega
          simp only [Array.getD, hidx, hlt2, ↓reduceDIte]
          exact Array.getElem_push_lt hidx
      rw [Nat.add_zero, hkeep n nxt (acc.push nxt) (acc.size - 1) (by rw [hpush_sz]; omega)]
      have hlt : acc.size - 1 < acc.size := by omega
      simpa [Array.getD, hlt, Array.getElem_push_lt, iterStepMask] using hlast
    · have hidx : acc.size - 1 + (t + 1) = (acc.push nxt).size - 1 + t := by omega
      rw [hidx, ih nxt (acc.push nxt) (by omega) hpush_last t (by omega)]
      rfl

lemma stepTable_getD_eq (D : ℕ) (mat : Array ℕ) (init maxT t : ℕ) (ht : t ≤ maxT) :
    (stepTable D mat init maxT).getD t 0 = iterStepMask D mat t init := by
  have h := stepTable_go_spec D mat maxT init #[init] (by simp) (by simp [Array.getD]) t ht
  simpa [stepTable] using h

private lemma iterStepMask_succ_eq (D : ℕ) (mat : Array ℕ) (t init : ℕ) :
    iterStepMask D mat (t + 1) init = stepMask D mat (iterStepMask D mat t init) := by
  induction t generalizing init with
  | zero => rfl
  | succ t ih => exact ih (stepMask D mat init)

lemma iterStepMask_fwd_sound {D : ℕ} {A : Matrix (Fin D) (Fin D) ℝ}
    (hA_nn : ∀ i j, 0 ≤ A i j) {adj : Array ℕ} (hadj : MaskSoundLower A adj)
    (v : Fin D) :
    ∀ (t : ℕ) (j : Fin D),
      ((iterStepMask D adj t (1 <<< v.val) >>> j.val) &&& 1) = 1 → 0 < (A ^ t) v j := by
  obtain ⟨hsz, hpos⟩ := hadj
  intro t
  induction t with
  | zero =>
    intro j hj
    dsimp only [iterStepMask] at hj
    have heq : v = j := Fin.ext ((testBit_shiftLeft_one v.val j.val).mp hj)
    subst heq; simp
  | succ t ih =>
    intro j hj
    rw [iterStepMask_succ_eq] at hj
    obtain ⟨m, hm1, hm2⟩ := (stepMask_bit_one adj _ j.val).mp hj
    have hget : adj.getD m.val 0 = adj[m.val]'(hsz ▸ m.isLt) := by simp [Array.getD, hsz, m.isLt]
    rw [hget] at hm2
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_pos'
      (fun k _ => mul_nonneg (matrix_pow_nonneg hA_nn t v k) (hA_nn k j))
      ⟨m, Finset.mem_univ m, mul_pos (ih m hm1) (hpos m j hm2)⟩

lemma iterStepMask_bwd_sound {D : ℕ} {A : Matrix (Fin D) (Fin D) ℝ}
    (hA_nn : ∀ i j, 0 ≤ A i j) {revAdj : Array ℕ}
    (hrev : MaskSoundLower A.transpose revAdj)
    (v : Fin D) :
    ∀ (t : ℕ) (i : Fin D),
      ((iterStepMask D revAdj t (1 <<< v.val) >>> i.val) &&& 1) = 1 → 0 < (A ^ t) i v := by
  intro t i hi
  have hAt_nn : ∀ a b, 0 ≤ A.transpose a b := fun a b => hA_nn b a
  have h1 := iterStepMask_fwd_sound hAt_nn hrev v t i hi
  have hpowT : (A.transpose ^ t) v i = (A ^ t) i v := by
    have : A.transpose ^ t = (A ^ t).transpose := (Matrix.transpose_pow A t).symm
    rw [this]; rfl
  rwa [hpowT] at h1

private lemma foldl_max_le (f : ℕ → ℕ) (xs : List ℕ) (init : ℕ) :
    init ≤ xs.foldl (fun m t => max m (f t)) init ∧
    ∀ x ∈ xs, f x ≤ xs.foldl (fun m t => max m (f t)) init := by
  induction xs generalizing init with
  | nil => exact ⟨le_rfl, fun _ h => by cases h⟩
  | cons a t ih =>
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (max init (f a))
    refine ⟨le_trans (le_max_left _ _) h1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact le_trans (le_max_right _ _) h1
    · exact h2 x hxt

private lemma foldl_cov_bit_one (pairs : List (ℕ × ℕ)) (i j : ℕ) (acc : ℕ) :
    (((pairs.foldl (fun a p => if ((p.1 >>> i) &&& 1) == 1 then a ||| p.2 else a) acc) >>> j) &&& 1 = 1) →
      ((acc >>> j) &&& 1 = 1) ∨
      ∃ p ∈ pairs, ((p.1 >>> i) &&& 1 = 1) ∧ ((p.2 >>> j) &&& 1 = 1) := by
  induction pairs generalizing acc with
  | nil => intro h; exact Or.inl h
  | cons hd tl ih =>
    intro h
    simp only [List.foldl_cons] at h
    rcases ih _ h with hacc | ⟨p, hp, h1, h2⟩
    · by_cases hhd : ((hd.1 >>> i) &&& 1 == 1) = true
      · simp only [hhd, ↓reduceIte, testBit_or_iff] at hacc
        rcases hacc with ha | hb
        · exact Or.inl ha
        · exact Or.inr ⟨hd, List.mem_cons_self, beq_iff_eq.mp hhd, hb⟩
      · have hf : ((hd.1 >>> i) &&& 1 == 1) = false := Bool.eq_false_iff.mpr hhd
        simp only [hf, Bool.false_eq_true, ↓reduceIte] at hacc
        exact Or.inl hacc
    · exact Or.inr ⟨p, List.mem_cons_of_mem _ hp, h1, h2⟩

private lemma checkHubCover_checkRows_sound (pairs : List (ℕ × ℕ)) (full : ℕ) :
    ∀ (rem : ℕ), checkHubCover.checkRows pairs full rem = true →
      ∀ i < rem,
        pairs.foldl (fun acc p => if ((p.1 >>> i) &&& 1) == 1 then acc ||| p.2 else acc) 0 = full := by
  intro rem
  induction rem with
  | zero => intro _ i hi; omega
  | succ r ih =>
    intro h i hi
    unfold checkHubCover.checkRows at h
    have hsplit := Bool.and_eq_true_iff.mp h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact ih hsplit.2 i hlt
    · exact beq_iff_eq.mp hsplit.1

/-- Main 2-hub primitivity soundness theorem: if `checkHubCover D k0 adj revAdj specs = true`,
then every entry `(A ^ k0) i j` is strictly positive! -/
theorem all_pos_of_checkHubCover {D : ℕ} {A : Matrix (Fin D) (Fin D) ℝ}
    (hA_nn : ∀ i j, 0 ≤ A i j)
    {adj revAdj : Array ℕ}
    (hadj : MaskSoundLower A adj)
    (hrev : MaskSoundLower A.transpose revAdj)
    (k0 : ℕ) (specs : List (ℕ × List ℕ))
    (hchk : checkHubCover D k0 adj revAdj specs = true) :
    ∀ i j : Fin D, 0 < (A ^ k0) i j := by
  unfold checkHubCover at hchk
  simp only [Bool.and_eq_true, List.all_eq_true] at hchk
  obtain ⟨hok, hrows⟩ := hchk
  have hrow_eq := checkHubCover_checkRows_sound _ _ D hrows
  intro i j
  have hcov := hrow_eq i.val i.isLt
  have hbit : (((hubCoverPairs D k0 adj revAdj specs).foldl
      (fun acc p => if ((p.1 >>> i.val) &&& 1) == 1 then acc ||| p.2 else acc) 0 >>> j.val) &&& 1) = 1 := by
    rw [hcov, and_one_eq_one_iff_testBit]
    have h1 : 1 <<< D = 2 ^ D := by rw [Nat.shiftLeft_eq, one_mul]
    rw [h1, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true j.isLt
  rcases foldl_cov_bit_one _ i.val j.val 0 hbit with hzero | ⟨p, hp_mem, hp1, hp2⟩
  · simp at hzero
  · unfold hubCoverPairs at hp_mem
    rw [List.mem_flatMap] at hp_mem
    rcases hp_mem with ⟨⟨v, ts⟩, hsp_mem, ht_map⟩
    rw [List.mem_map] at ht_map
    rcases ht_map with ⟨t, ht_mem, rfl⟩
    have hspec := hok (v, ts) hsp_mem
    simp only [decide_eq_true_eq] at hspec
    have hv_lt : v < D := hspec.1
    have ht_le : t ≤ k0 := hspec.2 t ht_mem
    have ht_maxR : t ≤ ts.foldl max 0 := (foldl_max_le id ts 0).2 t ht_mem
    have ht_maxF : k0 - t ≤ ts.foldl (fun m x => max m (k0 - x)) 0 :=
      (foldl_max_le (fun x => k0 - x) ts 0).2 t ht_mem
    rw [stepTable_getD_eq D revAdj (1 <<< v) _ t ht_maxR] at hp1
    rw [stepTable_getD_eq D adj (1 <<< v) _ (k0 - t) ht_maxF] at hp2
    let vFin : Fin D := ⟨v, hv_lt⟩
    have hbwd : 0 < (A ^ t) i vFin := iterStepMask_bwd_sound hA_nn hrev vFin t i hp1
    have hfwd : 0 < (A ^ (k0 - t)) vFin j := iterStepMask_fwd_sound hA_nn hadj vFin (k0 - t) j hp2
    have hsplit : A ^ k0 = A ^ t * A ^ (k0 - t) := by
      rw [← pow_add, Nat.add_sub_of_le ht_le]
    rw [hsplit, Matrix.mul_apply]
    exact Finset.sum_pos'
      (fun m _ => mul_nonneg (matrix_pow_nonneg hA_nn t i m) (matrix_pow_nonneg hA_nn (k0 - t) m j))
      ⟨vFin, Finset.mem_univ vFin, mul_pos hbwd hfwd⟩

/-! ### Part 3: Concrete Proposition 2.6 Subdivision Graph & Exact Block Schur Complement -/

/-- Strictly lower-bidiagonal path matrix `I - t N_down` on `Fin m`:
`1` on diagonal, `-X` at `(i, j)` with `i = j + 1`, `0` elsewhere. -/
noncomputable def lowerPathMat (m : ℕ) : Matrix (Fin m) (Fin m) (Polynomial ℝ) :=
  fun i j => if i = j then 1 else if i.val = j.val + 1 then -Polynomial.X else 0

/-- Exact inverse of `lowerPathMat m`: `X^(i - j)` for `j ≤ i`, `0` otherwise. -/
noncomputable def lowerPathInv (m : ℕ) : Matrix (Fin m) (Fin m) (Polynomial ℝ) :=
  fun i j => if j.val ≤ i.val then Polynomial.X ^ (i.val - j.val) else 0

/-- Strictly upper-bidiagonal path matrix `I - t N_up` on `Fin m`:
`1` on diagonal, `-X` at `(i, j)` with `i + 1 = j`, `0` elsewhere. -/
noncomputable def upperPathMat (m : ℕ) : Matrix (Fin m) (Fin m) (Polynomial ℝ) :=
  fun i j => if i = j then 1 else if i.val + 1 = j.val then -Polynomial.X else 0

/-- Exact inverse of `upperPathMat m`: `X^(j - i)` for `i ≤ j`, `0` otherwise. -/
noncomputable def upperPathInv (m : ℕ) : Matrix (Fin m) (Fin m) (Polynomial ℝ) :=
  fun i j => if i.val ≤ j.val then Polynomial.X ^ (j.val - i.val) else 0

lemma lowerPathMat_det (m : ℕ) : (lowerPathMat m).det = 1 := by
  have hlt : (lowerPathMat m).BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hlt_ij : i.val < j.val := hij
    simp [lowerPathMat, show i ≠ j by intro h; subst h; omega, show i.val ≠ j.val + 1 by omega]
  rw [Matrix.det_of_isLowerTriangular (lowerPathMat m) hlt]
  refine Finset.prod_eq_one fun i _ => by simp [lowerPathMat]

lemma upperPathMat_det (m : ℕ) : (upperPathMat m).det = 1 := by
  have hut : (upperPathMat m).BlockTriangular id := by
    intro i j hij
    have hlt_ji : j.val < i.val := hij
    simp [upperPathMat, show i ≠ j by intro h; subst h; omega, show i.val + 1 ≠ j.val by omega]
  rw [Matrix.det_of_isUpperTriangular hut]
  refine Finset.prod_eq_one fun i _ => by simp [upperPathMat]

lemma lowerPathMat_mul_inv (m : ℕ) : lowerPathMat m * lowerPathInv m = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hi0 : i.val = 0
  · rw [Finset.sum_eq_single i]
    · simp only [lowerPathMat, ↓reduceIte, one_mul, lowerPathInv]
      by_cases hij : i = j
      · subst hij; simp
      · have hnot : ¬ j.val ≤ i.val := by intro h; apply hij; ext; omega
        simp [hij, hnot]
    · intro k _ hki
      simp [lowerPathMat, show i ≠ k from hki.symm, show i.val ≠ k.val + 1 by omega]
    · intro h; exact (h (Finset.mem_univ i)).elim
  · let ip : Fin m := ⟨i.val - 1, by omega⟩
    have hip_ne : ip ≠ i := by intro h; have := congrArg Fin.val h; dsimp [ip] at this; omega
    have hsum : ∑ k : Fin m, lowerPathMat m i k * lowerPathInv m k j =
        lowerPathMat m i i * lowerPathInv m i j + lowerPathMat m i ip * lowerPathInv m ip j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hip_ne, Finset.mem_univ ip⟩)]
      have hrest : ∑ k ∈ (Finset.univ.erase i).erase ip,
          lowerPathMat m i k * lowerPathInv m k j = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [Finset.mem_erase, Finset.mem_erase] at hk
        have h1 : i ≠ k := hk.2.1.symm
        have h2 : i.val ≠ k.val + 1 := by
          intro heq; apply hk.1; ext; dsimp [ip]; omega
        simp [lowerPathMat, h1, h2]
      rw [hrest, add_zero]
    rw [hsum]
    have hLii : lowerPathMat m i i = 1 := by simp [lowerPathMat]
    have hLip : lowerPathMat m i ip = -Polynomial.X := by
      simp [lowerPathMat, hip_ne.symm, show i.val = ip.val + 1 by dsimp [ip]; omega]
    rw [hLii, hLip, one_mul]
    by_cases hij : i = j
    · subst hij
      have hnot : ¬ i.val ≤ ip.val := by dsimp [ip]; omega
      simp [lowerPathInv, hnot]
    · simp only [hij, ↓reduceIte, lowerPathInv]
      by_cases hle : j.val ≤ i.val
      · have hle_p : j.val ≤ ip.val := by
          dsimp [ip]
          have hne : j.val ≠ i.val := fun h => hij (Fin.ext h.symm)
          omega
        simp only [hle, hle_p, ↓reduceIte]
        have hexp : i.val - j.val = (ip.val - j.val) + 1 := by dsimp [ip]; omega
        rw [hexp, pow_succ']; simp [mul_comm]
      · have hnot_p : ¬ j.val ≤ ip.val := by dsimp [ip]; omega
        simp [hle, hnot_p]

lemma upperPathMat_mul_inv (m : ℕ) : upperPathMat m * upperPathInv m = 1 := by
  have h1 : upperPathMat m = (lowerPathMat m).transpose := by
    ext i j
    simp only [upperPathMat, lowerPathMat, Matrix.transpose_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij, eq_comm]
  have h2 : upperPathInv m = (lowerPathInv m).transpose := by
    ext i j; simp [upperPathInv, lowerPathInv]
  -- Wait: transpose reverses product order, so prove directly cleanly in 15 lines!
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hil : i.val + 1 = m
  · rw [Finset.sum_eq_single i]
    · simp only [upperPathMat, ↓reduceIte, one_mul, upperPathInv]
      by_cases hij : i = j
      · subst hij; simp
      · have hnot : ¬ i.val ≤ j.val := by intro h; apply hij; ext; omega
        simp [hij, hnot]
    · intro k _ hki
      simp [upperPathMat, show i ≠ k from hki.symm, show i.val + 1 ≠ k.val by omega]
    · intro h; exact (h (Finset.mem_univ i)).elim
  · let inxt : Fin m := ⟨i.val + 1, by omega⟩
    have hin_ne : inxt ≠ i := by intro h; have := congrArg Fin.val h; dsimp [inxt] at this; omega
    have hsum : ∑ k : Fin m, upperPathMat m i k * upperPathInv m k j =
        upperPathMat m i i * upperPathInv m i j + upperPathMat m i inxt * upperPathInv m inxt j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hin_ne, Finset.mem_univ inxt⟩)]
      have hrest : ∑ k ∈ (Finset.univ.erase i).erase inxt,
          upperPathMat m i k * upperPathInv m k j = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [Finset.mem_erase, Finset.mem_erase] at hk
        have h1 : i ≠ k := hk.2.1.symm
        have h2 : i.val + 1 ≠ k.val := by
          intro heq; apply hk.1; ext; dsimp [inxt]; omega
        simp [upperPathMat, h1, h2]
      rw [hrest, add_zero]
    rw [hsum]
    have hUii : upperPathMat m i i = 1 := by simp [upperPathMat]
    have hUin : upperPathMat m i inxt = -Polynomial.X := by
      simp [upperPathMat, hin_ne.symm, show i.val + 1 = inxt.val by dsimp [inxt]]
    rw [hUii, hUin, one_mul]
    by_cases hij : i = j
    · subst hij
      have hnot : ¬ inxt.val ≤ i.val := by dsimp [inxt]; omega
      simp [upperPathInv, hnot]
    · simp only [hij, ↓reduceIte, upperPathInv]
      by_cases hle : i.val ≤ j.val
      · have hle_n : inxt.val ≤ j.val := by
          dsimp [inxt]
          have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
          omega
        simp only [hle, hle_n, ↓reduceIte]
        have hexp : j.val - i.val = (j.val - inxt.val) + 1 := by dsimp [inxt]; omega
        rw [hexp, pow_succ']; simp [mul_comm]
      · have hnot_n : ¬ inxt.val ≤ j.val := by dsimp [inxt]; omega
        simp [hle, hnot_n]

/-- Generic `2 × 2` block Schur complement determinant over any commutative ring
when the bottom-right block `T` has `T.det = 1` and right-inverse `T_inv`. -/
lemma det_fromBlocks_schur {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [CommRing R]
    (P : Matrix α α R) (Q : Matrix α β R) (S : Matrix β α R) (T T_inv : Matrix β β R)
    (hTdet : T.det = 1) (hTinv : T * T_inv = 1) :
    (Matrix.fromBlocks P Q S T).det = (P - Q * T_inv * S).det := by
  have h1 : Matrix.fromBlocks P Q S T *
      Matrix.fromBlocks (1 : Matrix α α R) 0 (-(T_inv * S)) (1 : Matrix β β R) =
      Matrix.fromBlocks (P - Q * T_inv * S) Q 0 T := by
    rw [Matrix.fromBlocks_multiply]
    have h11 : P * (1 : Matrix α α R) + Q * -(T_inv * S) = P - Q * T_inv * S := by
      rw [Matrix.mul_one, Matrix.mul_neg, ← Matrix.mul_assoc, sub_eq_add_neg]
    have h12 : P * (0 : Matrix α β R) + Q * (1 : Matrix β β R) = Q := by simp
    have h21 : S * (1 : Matrix α α R) + T * -(T_inv * S) = 0 := by
      rw [Matrix.mul_one, Matrix.mul_neg, ← Matrix.mul_assoc, hTinv, Matrix.one_mul, add_neg_cancel]
    have h22 : S * (0 : Matrix α β R) + T * (1 : Matrix β β R) = T := by simp
    rw [h11, h12, h21, h22]
  have hd := congrArg Matrix.det h1
  rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, Matrix.det_one, hTdet, mul_one, mul_one, mul_one] at hd
  exact hd

/-- Auxiliary subdivision vertex type `W = Y ⊕ X ⊕ Z ⊕ U` (all `k_j ≥ 2`, `M₀ = L - 1`). -/
abbrev SubdivW (R L dStar : ℕ) (ks : Fin R → ℕ) :=
  Fin (L - 2) ⊕ Fin (L - 2) ⊕ (Σ j : Fin R, Fin (ks j - 1)) ⊕ Fin (dStar - 1)

/-- Full subdivision vertex type `V = V₀ ⊕ W`. -/
abbrev SubdivV (R L dStar : ℕ) (ks : Fin R → ℕ) :=
  Fin (R + 2) ⊕ SubdivW R L dStar ks

/-- Concrete Proposition 2.6 subdivision matrix on `SubdivV R L dStar ks` (with `k_j ≥ 2`, `M₀ = L - 1`). -/
noncomputable def subdivMatTyped {R : ℕ} (L dStar : ℕ) (ks : Fin R → ℕ) (ws : Fin R → ℝ)
    (a : Polynomial ℝ) (vs : Fin R → Polynomial ℝ) (v0 d0 : Polynomial ℝ) :
    Matrix (SubdivV R L dStar ks) (SubdivV R L dStar ks) ℝ
  | Sum.inl r, Sum.inl c =>
      if c.val = 0 then
        if h1 : 1 ≤ r.val ∧ r.val ≤ R then (vs ⟨r.val - 1, by omega⟩).coeff 0
        else if r.val = R + 1 then v0.coeff 0
        else 0
      else 0
  | Sum.inl r, Sum.inr (Sum.inl p) =>
      if r.val = 0 then a.coeff (p.val + 2)
      else if h1 : 1 ≤ r.val ∧ r.val ≤ R then (vs ⟨r.val - 1, by omega⟩).coeff (p.val + 1)
      else v0.coeff (p.val + 1)
  | Sum.inl r, Sum.inr (Sum.inr (Sum.inl p)) =>
      if r.val = 0 ∧ p.val = 0 then 1 else 0
  | Sum.inl r, Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨j, p⟩))) =>
      if r.val = j.val + 1 ∧ p.val = 0 then 1 else 0
  | Sum.inl r, Sum.inr (Sum.inr (Sum.inr (Sum.inr p))) =>
      if r.val = R + 1 then d0.coeff (p.val + 2) else 0
  | Sum.inr (Sum.inl p), Sum.inl c =>
      if p.val = 0 ∧ c.val = 0 then 1 else 0
  | Sum.inr (Sum.inl p), Sum.inr (Sum.inl q) =>
      if p.val = q.val + 1 then 1 else 0
  | Sum.inr (Sum.inr (Sum.inl p)), Sum.inl c =>
      if p.val + 1 = L - 2 ∧ c.val = 1 then 1 else 0
  | Sum.inr (Sum.inr (Sum.inl p)), Sum.inr (Sum.inr (Sum.inl q)) =>
      if p.val + 1 = q.val then 1 else 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨j, p⟩))), Sum.inl c =>
      if p.val + 1 = ks j - 1 then
        if c.val = j.val + 1 then ws j
        else if c.val = j.val + 2 then 1
        else 0
      else 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨j, p⟩))), Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨j', q⟩))) =>
      if j = j' ∧ p.val + 1 = q.val then 1 else 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr p))), Sum.inl c =>
      if p.val = 0 ∧ c.val = R + 1 then 1 else 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr p))), Sum.inr (Sum.inr (Sum.inr (Sum.inr q))) =>
      if p.val = q.val + 1 then 1 else 0
  | _, _ => 0

/-- Reciprocal characteristic matrix `I - X • A` for a matrix on any finite type. -/
noncomputable def charMatRecipGen {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ) :
    Matrix ι ι (Polynomial ℝ) :=
  (1 : Matrix ι ι (Polynomial ℝ)) - (Polynomial.X : Polynomial ℝ) • A.map Polynomial.C

private lemma det_sigma_block_diag {R : ℕ} (ks : Fin R → ℕ)
    (M : (j : Fin R) → Matrix (Fin (ks j - 1)) (Fin (ks j - 1)) (Polynomial ℝ))
    (hdet : ∀ j : Fin R, (M j).det = 1) :
    Matrix.det (fun (x y : Σ j : Fin R, Fin (ks j - 1)) =>
      if h : x.1 = y.1 then M x.1 x.2 (h ▸ y.2) else 0 :
      Matrix (Σ j : Fin R, Fin (ks j - 1)) (Σ j : Fin R, Fin (ks j - 1)) (Polynomial ℝ)) = 1 := by
  let Z : Matrix (Σ j : Fin R, Fin (ks j - 1)) (Σ j : Fin R, Fin (ks j - 1)) (Polynomial ℝ) :=
    fun x y => if h : x.1 = y.1 then M x.1 x.2 (h ▸ y.2) else 0
  have hbt : Z.BlockTriangular (fun x => x.1) := by
    intro x y hlt
    have hne : x.1 ≠ y.1 := ne_of_gt hlt
    simp [Z, hne]
  rw [Matrix.BlockTriangular.det hbt]
  refine Finset.prod_eq_one fun j _ => ?_
  let e : { x : Σ i : Fin R, Fin (ks i - 1) // x.1 = j } ≃ Fin (ks j - 1) :=
    { toFun := fun ⟨⟨i, p⟩, hi⟩ => hi ▸ p
      invFun := fun p => ⟨⟨j, p⟩, rfl⟩
      left_inv := fun ⟨⟨i, p⟩, hi⟩ => by subst hi; rfl
      right_inv := fun _ => rfl }
  have hre : (Z.toSquareBlock (fun x => x.1) j).reindex e e = M j := by
    refine Matrix.ext fun p q => ?_
    change Z ⟨j, p⟩ ⟨j, q⟩ = M j p q
    simp [Z]
  rw [← Matrix.det_reindex_self e (Z.toSquareBlock (fun x => x.1) j), hre, hdet j]

/-- Exact Schur complement identity for `subdivMatTyped`:
`det(I - X • subdivMatTyped) = det(bidiagIB L ks ws a vs v0 d0)`. -/
theorem subdivMatTyped_det_eq_bidiagIB_det {R : ℕ} (L dStar : ℕ)
    (hL : 3 ≤ L) (hdStar : 2 ≤ dStar) (hdStar_le : dStar ≤ L - 1)
    (ks : Fin R → ℕ) (ws : Fin R → ℝ)
    (hks : ∀ j : Fin R, 2 ≤ ks j) (hks_le : ∀ j : Fin R, ks j ≤ dStar)
    (a : Polynomial ℝ) (vs : Fin R → Polynomial ℝ) (v0 d0 : Polynomial ℝ)
    (ha_0 : a.coeff 0 = 0) (ha_1 : a.coeff 1 = 0) (ha_deg : ∀ m, L ≤ m → a.coeff m = 0)
    (hvs_deg : ∀ j m, ks j ≤ m → (vs j).coeff m = 0)
    (hv0_deg : ∀ m, dStar ≤ m → v0.coeff m = 0)
    (hd0_0 : d0.coeff 0 = 0) (hd0_1 : d0.coeff 1 = 0) (hd0_deg : ∀ m, dStar < m → d0.coeff m = 0) :
    (charMatRecipGen (subdivMatTyped L dStar ks ws a vs v0 d0)).det =
      (bidiagIB L ks ws a vs v0 d0).det := by
  set A := subdivMatTyped L dStar ks ws a vs v0 d0
  set M := charMatRecipGen A
  let P : Matrix (Fin (R + 2)) (Fin (R + 2)) (Polynomial ℝ) := fun r c => M (Sum.inl r) (Sum.inl c)
  let Q : Matrix (Fin (R + 2)) (SubdivW R L dStar ks) (Polynomial ℝ) := fun r w => M (Sum.inl r) (Sum.inr w)
  let S : Matrix (SubdivW R L dStar ks) (Fin (R + 2)) (Polynomial ℝ) := fun w c => M (Sum.inr w) (Sum.inl c)
  let T : Matrix (SubdivW R L dStar ks) (SubdivW R L dStar ks) (Polynomial ℝ) := fun w1 w2 => M (Sum.inr w1) (Sum.inr w2)
  have hM_blk : M = Matrix.fromBlocks P Q S T := by
    refine Matrix.ext fun x y => ?_
    rcases x with r | w <;> rcases y with c | w' <;> rfl
  -- Z-block matrix and inverse
  let TZ : Matrix (Σ j : Fin R, Fin (ks j - 1)) (Σ j : Fin R, Fin (ks j - 1)) (Polynomial ℝ) :=
    fun x y => if h : x.1 = y.1 then upperPathMat (ks x.1 - 1) x.2 (h ▸ y.2) else 0
  let TZ_inv : Matrix (Σ j : Fin R, Fin (ks j - 1)) (Σ j : Fin R, Fin (ks j - 1)) (Polynomial ℝ) :=
    fun x y => if h : x.1 = y.1 then upperPathInv (ks x.1 - 1) x.2 (h ▸ y.2) else 0
  have hTZ_det : TZ.det = 1 := det_sigma_block_diag ks (fun j => upperPathMat (ks j - 1))
    (fun j => upperPathMat_det _)
  have hTZ_inv : TZ * TZ_inv = 1 := by
    refine Matrix.ext fun ⟨j, p⟩ ⟨j', q⟩ => ?_
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hjj : j = j'
    · subst hjj
      have hsum : ∑ x : Σ i : Fin R, Fin (ks i - 1), TZ ⟨j, p⟩ x * TZ_inv x ⟨j, q⟩ =
          ∑ k : Fin (ks j - 1), upperPathMat (ks j - 1) p k * upperPathInv (ks j - 1) k q := by
        rw [Fintype.sum_sigma]
        rw [Finset.sum_eq_single j]
        · refine Finset.sum_congr rfl fun k _ => by simp [TZ, TZ_inv]
        · intro i _ hij; exact Finset.sum_eq_zero fun k _ => by simp [TZ, hij.symm]
        · intro h; exact (h (Finset.mem_univ j)).elim
      rw [hsum]
      have hmul := congrFun (congrFun (upperPathMat_mul_inv (ks j - 1)) p) q
      rw [Matrix.mul_apply, Matrix.one_apply] at hmul
      by_cases hpq : p = q
      · subst hpq
        simp only [↓reduceIte] at hmul ⊢
        exact hmul
      · have hne : (⟨j, p⟩ : Σ i : Fin R, Fin (ks i - 1)) ≠ ⟨j, q⟩ := fun h => hpq (by cases h; rfl)
        simp only [hpq, hne, ↓reduceIte] at hmul ⊢
        exact hmul
    · have hne : (⟨j, p⟩ : Σ i : Fin R, Fin (ks i - 1)) ≠ ⟨j', q⟩ := fun h => hjj (by cases h; rfl)
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ => ?_
      rcases x with ⟨i, k⟩
      by_cases hji : j = i
      · subst hji; simp [TZ_inv, hjj]
      · simp [TZ, hji]
  -- Express T and T_inv as nested block diagonal matrices on SubdivW
  let T_blk : Matrix (SubdivW R L dStar ks) (SubdivW R L dStar ks) (Polynomial ℝ) :=
    Matrix.fromBlocks (lowerPathMat (L - 2)) 0 0
      (Matrix.fromBlocks (upperPathMat (L - 2)) 0 0
        (Matrix.fromBlocks TZ 0 0 (lowerPathMat (dStar - 1))))
  let T_inv : Matrix (SubdivW R L dStar ks) (SubdivW R L dStar ks) (Polynomial ℝ) :=
    Matrix.fromBlocks (lowerPathInv (L - 2)) 0 0
      (Matrix.fromBlocks (upperPathInv (L - 2)) 0 0
        (Matrix.fromBlocks TZ_inv 0 0 (lowerPathInv (dStar - 1))))
  have hT_eq : T = T_blk := by
    refine Matrix.ext fun x y => ?_
    rcases x with p | p | ⟨j, p⟩ | p <;> rcases y with q | q | ⟨j', q⟩ | q
    · -- Y, Y
      simp only [T, T_blk, M, A, charMatRecipGen, Matrix.sub_apply, Matrix.one_apply,
        Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, subdivMatTyped,
        Matrix.fromBlocks_apply₁₁, lowerPathMat]
      by_cases hpq : p = q
      · subst hpq; simp
      · have hne : (Sum.inr (Sum.inl p) : SubdivV R L dStar ks) ≠ Sum.inr (Sum.inl q) := by
          intro h; apply hpq; cases h; rfl
        simp only [hpq, hne, ↓reduceIte, zero_sub]
        split_ifs <;> simp
    · simp [T, T_blk, M, A, charMatRecipGen, subdivMatTyped, Matrix.fromBlocks_apply₁₂]
    · simp [T, T_blk, M, A, charMatRecipGen, subdivMatTyped, Matrix.fromBlocks_apply₁₂]
    · simp [T, T_blk, M, A, charMatRecipGen, subdivMatTyped, Matrix.fromBlocks_apply₁₂]
    · simp [T, T_blk, M, A, charMatRecipGen, subdivMatTyped, Matrix.fromBlocks_apply₂₁]
    · -- X, X
      simp only [T, T_blk, M, A, charMatRecipGen, Matrix.sub_apply, Matrix.one_apply,
        Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, subdivMatTyped,
        Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₁, upperPathMat]
      by_cases hpq : p = q
      · subst hpq; simp
      · have hne : (Sum.inr (Sum.inr (Sum.inl p)) : SubdivV R L dStar ks) ≠ Sum.inr (Sum.inr (Sum.inl q)) := by
          intro h; apply hpq; cases h; rfl
        simp only [hpq, hne, ↓reduceIte, zero_sub]
        split_ifs <;> simp
    · simp [T, T_blk, M, A, charMatRecipGen, subdivMatTyped, Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₂]
    · simp [T, T_blk, M, A, charMatRecipGen, subdivMatTyped, Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₂]
    · simp [T, T_blk, M, A, charMatRecipGen, subdivMatTyped, Matrix.fromBlocks_apply₂₁]
    · simp [T, T_blk, M, A, charMatRecipGen, subdivMatTyped, Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₂₁]
    · -- Z, Z
      simp only [T, T_blk, M, A, charMatRecipGen, Matrix.sub_apply, Matrix.one_apply,
        Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, subdivMatTyped,
        Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₁]
      dsimp only [TZ]
      by_cases hjj : j = j'
      · subst hjj
        simp only [↓reduceDIte, upperPathMat]
        by_cases hpq : p = q
        · subst hpq; simp
        · have hne : (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨j, p⟩))) : SubdivV R L dStar ks) ≠
              Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨j, q⟩))) := by
            intro h; apply hpq; cases h; rfl
          simp only [hpq, hne, ↓reduceIte, zero_sub, true_and]
          split_ifs <;> simp
      · have hne : (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨j, p⟩))) : SubdivV R L dStar ks) ≠
            Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨j', q⟩))) := by
          intro h; apply hjj; cases h; rfl
        simp [hjj, hne]
    · simp [T, T_blk, M, A, charMatRecipGen, subdivMatTyped, Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₂]
    · simp [T, T_blk, M, A, charMatRecipGen, subdivMatTyped, Matrix.fromBlocks_apply₂₁]
    · simp [T, T_blk, M, A, charMatRecipGen, subdivMatTyped, Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₂₁]
    · simp [T, T_blk, M, A, charMatRecipGen, subdivMatTyped, Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₂₁]
    · -- U, U
      simp only [T, T_blk, M, A, charMatRecipGen, Matrix.sub_apply, Matrix.one_apply,
        Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, subdivMatTyped,
        Matrix.fromBlocks_apply₂₂, lowerPathMat]
      by_cases hpq : p = q
      · subst hpq; simp
      · have hne : (Sum.inr (Sum.inr (Sum.inr (Sum.inr p))) : SubdivV R L dStar ks) ≠
            Sum.inr (Sum.inr (Sum.inr (Sum.inr q))) := by
          intro h; apply hpq; cases h; rfl
        simp only [hpq, hne, ↓reduceIte, zero_sub]
        split_ifs <;> simp
  have hT_det : T.det = 1 := by
    rw [hT_eq]
    simp only [T_blk, Matrix.det_fromBlocks_zero₂₁, lowerPathMat_det, upperPathMat_det, hTZ_det, mul_one]
  have hT_mul_inv : T * T_inv = 1 := by
    rw [hT_eq]
    simp only [T_blk, T_inv, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, lowerPathMat_mul_inv, upperPathMat_mul_inv, hTZ_inv,
      Matrix.fromBlocks_one]
  -- Apply block Schur complement!
  rw [hM_blk, det_fromBlocks_schur P Q S T T_inv hT_det hT_mul_inv]
  -- Show P - Q * T_inv * S = bidiagIB L ks ws a vs v0 d0 entry-by-entry!
  congr 1
  refine Matrix.ext fun r c => ?_
  rw [Matrix.sub_apply, Matrix.mul_apply]
  -- Expand ∑ w : SubdivW, (Q * T_inv) r w * S w c into Y, X, Z, U sums!
  have hQTS : (Q * T_inv * S) r c =
      (∑ p : Fin (L - 2), Q r (Sum.inl p) *
        (∑ q : Fin (L - 2), lowerPathInv (L - 2) p q * S (Sum.inl q) c)) +
      (∑ p : Fin (L - 2), Q r (Sum.inr (Sum.inl p)) *
        (∑ q : Fin (L - 2), upperPathInv (L - 2) p q * S (Sum.inr (Sum.inl q)) c)) +
      (∑ x : Σ j : Fin R, Fin (ks j - 1), Q r (Sum.inr (Sum.inr (Sum.inl x))) *
        (∑ y : Σ j : Fin R, Fin (ks j - 1), TZ_inv x y * S (Sum.inr (Sum.inr (Sum.inl y))) c)) +
      (∑ p : Fin (dStar - 1), Q r (Sum.inr (Sum.inr (Sum.inr p))) *
        (∑ q : Fin (dStar - 1), lowerPathInv (dStar - 1) p q * S (Sum.inr (Sum.inr (Sum.inr q))) c)) := by
    have hmul_assoc : (Q * T_inv * S) r c = ∑ w1 : SubdivW R L dStar ks,
        Q r w1 * ∑ w2 : SubdivW R L dStar ks, T_inv w1 w2 * S w2 c := by
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun w1 _ => by rw [Matrix.mul_apply]
    rw [hmul_assoc]
    simp only [Fintype.sum_sum_type, T_inv, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add]
    ring
  rw [← Matrix.mul_apply, hQTS]
  -- Evaluate each of the 4 block contributions explicitly!
  -- 1. Y contribution: S (inl q) c is nonzero only for q = 0 and c = 0 (value -X)
  have hY : (∑ p : Fin (L - 2), Q r (Sum.inl p) *
        (∑ q : Fin (L - 2), lowerPathInv (L - 2) p q * S (Sum.inl q) c)) =
      if c.val = 0 then
        ∑ p : Fin (L - 2), Polynomial.C (A (Sum.inl r) (Sum.inr (Sum.inl p))) * Polynomial.X ^ (p.val + 2)
      else 0 := by
    have hS_Y : ∀ q : Fin (L - 2), S (Sum.inl q) c = if q.val = 0 ∧ c.val = 0 then -Polynomial.X else 0 := by
      intro q
      simp [S, M, A, charMatRecipGen, subdivMatTyped]
      split_ifs <;> simp
    have hQ_Y : ∀ p : Fin (L - 2), Q r (Sum.inl p) = -Polynomial.X * Polynomial.C (A (Sum.inl r) (Sum.inr (Sum.inl p))) := by
      intro p; simp [Q, M, A, charMatRecipGen]
    by_cases hc0 : c.val = 0
    · simp only [hc0, ↓reduceIte]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hQ_Y p, Finset.sum_eq_single (⟨0, by omega⟩ : Fin (L - 2))]
      · simp only [hS_Y, hc0, and_self, ↓reduceIte, lowerPathInv, Nat.zero_le, Nat.sub_zero]
        rw [pow_add, pow_two]; ring
      · intro q _ hq0
        have hne : q.val ≠ 0 := fun h => hq0 (Fin.ext h)
        simp [hS_Y, hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [hc0, ↓reduceIte]
      refine Finset.sum_eq_zero fun p _ => ?_
      have : ∑ q : Fin (L - 2), lowerPathInv (L - 2) p q * S (Sum.inl q) c = 0 :=
        Finset.sum_eq_zero fun q _ => by simp [hS_Y, hc0]
      rw [this, mul_zero]
  -- 2. X contribution: Q nonzero only at r = 0, p = 0 (-X); S nonzero only at q = L - 3, c = 1 (-X)
  have hX : (∑ p : Fin (L - 2), Q r (Sum.inr (Sum.inl p)) *
        (∑ q : Fin (L - 2), upperPathInv (L - 2) p q * S (Sum.inr (Sum.inl q)) c)) =
      if r.val = 0 ∧ c.val = 1 then Polynomial.X ^ (L - 1) else 0 := by
    have hQ_X : ∀ p : Fin (L - 2), Q r (Sum.inr (Sum.inl p)) = if r.val = 0 ∧ p.val = 0 then -Polynomial.X else 0 := by
      intro p; simp [Q, M, A, charMatRecipGen, subdivMatTyped]; split_ifs <;> simp
    have hS_X : ∀ q : Fin (L - 2), S (Sum.inr (Sum.inl q)) c = if q.val + 1 = L - 2 ∧ c.val = 1 then -Polynomial.X else 0 := by
      intro q; simp [S, M, A, charMatRecipGen, subdivMatTyped]; split_ifs <;> simp
    by_cases hrc : r.val = 0 ∧ c.val = 1
    · simp only [hrc]
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (L - 2))]
      · rw [Finset.sum_eq_single (⟨L - 3, by omega⟩ : Fin (L - 2))]
        · simp only [hQ_X, hS_X, upperPathInv, hrc.1, hrc.2, Nat.zero_le, Nat.sub_zero,
            show L - 3 + 1 = L - 2 by omega, and_self, ↓reduceIte]
          have hexp : L - 1 = (L - 3) + 2 := by omega
          rw [hexp, pow_add, pow_two]; ring
        · intro q _ hql
          have hne : q.val + 1 ≠ L - 2 := fun h => hql (Fin.ext (by dsimp; omega))
          simp [hS_X, hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro p _ hp0
        have hne : p.val ≠ 0 := fun h => hp0 (Fin.ext h)
        simp [hQ_X, hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [hrc, ↓reduceIte]
      refine Finset.sum_eq_zero fun p _ => ?_
      by_cases hr0 : r.val = 0
      · have hc1 : c.val ≠ 1 := fun h => hrc ⟨hr0, h⟩
        have : ∑ q : Fin (L - 2), upperPathInv (L - 2) p q * S (Sum.inr (Sum.inl q)) c = 0 :=
          Finset.sum_eq_zero fun q _ => by simp [hS_X, hc1]
        rw [this, mul_zero]
      · simp [hQ_X, hr0]
  -- 3. Z contribution: nonzero only at r = j + 1 and c ∈ {j + 1, j + 2}
  have hZ : (∑ x : Σ j : Fin R, Fin (ks j - 1), Q r (Sum.inr (Sum.inr (Sum.inl x))) *
        (∑ y : Σ j : Fin R, Fin (ks j - 1), TZ_inv x y * S (Sum.inr (Sum.inr (Sum.inl y))) c)) =
      if hr : 1 ≤ r.val ∧ r.val ≤ R then
        let j : Fin R := ⟨r.val - 1, by omega⟩
        if c.val = r.val then Polynomial.C (ws j) * Polynomial.X ^ (ks j)
        else if c.val = r.val + 1 then Polynomial.X ^ (ks j)
        else 0
      else 0 := by
    have hQ_Z : ∀ x : Σ j : Fin R, Fin (ks j - 1),
        Q r (Sum.inr (Sum.inr (Sum.inl x))) = if r.val = x.1.val + 1 ∧ x.2.val = 0 then -Polynomial.X else 0 := by
      intro ⟨j, p⟩; simp [Q, M, A, charMatRecipGen, subdivMatTyped]; split_ifs <;> simp
    have hS_Z : ∀ y : Σ j : Fin R, Fin (ks j - 1),
        S (Sum.inr (Sum.inr (Sum.inl y))) c =
          if y.2.val + 1 = ks y.1 - 1 then
            if c.val = y.1.val + 1 then -Polynomial.X * Polynomial.C (ws y.1)
            else if c.val = y.1.val + 2 then -Polynomial.X
            else 0
          else 0 := by
      intro ⟨j, q⟩; simp [S, M, A, charMatRecipGen, subdivMatTyped]; split_ifs <;> simp
    by_cases hr : 1 ≤ r.val ∧ r.val ≤ R
    · simp only [hr, and_self, ↓reduceDIte]
      set j : Fin R := ⟨r.val - 1, by omega⟩
      have hkj : 2 ≤ ks j := hks j
      let x0 : Σ i : Fin R, Fin (ks i - 1) := ⟨j, ⟨0, by omega⟩⟩
      let yl : Σ i : Fin R, Fin (ks i - 1) := ⟨j, ⟨ks j - 2, by omega⟩⟩
      rw [Finset.sum_eq_single x0]
      · rw [Finset.sum_eq_single yl]
        · have hQ0 : Q r (Sum.inr (Sum.inr (Sum.inl x0))) = -Polynomial.X := by
            rw [hQ_Z]; dsimp only [x0, j]
            exact ite_eq_left_iff.mpr fun h => (h ⟨by omega, rfl⟩).elim
          have hTZ0 : TZ_inv x0 yl = Polynomial.X ^ (ks j - 2) := by
            simp [TZ_inv, x0, yl, upperPathInv]
          rw [hQ0, hTZ0, hS_Z]
          simp only [yl, j, show ks j - 2 + 1 = ks j - 1 by omega, ↓reduceIte,
            show r.val - 1 + 1 = r.val by omega, show r.val - 1 + 2 = r.val + 1 by omega]
          have hexp : (Polynomial.X : Polynomial ℝ) ^ (ks j) = Polynomial.X ^ (ks j - 2) * Polynomial.X ^ 2 := by
            rw [← pow_add, show ks j - 2 + 2 = ks j by omega]
          dsimp only [j] at hexp
          by_cases h1 : c.val = r.val
          · simp only [h1, ↓reduceIte, hexp]; ring
          · simp only [h1, ↓reduceIte]
            by_cases h2 : c.val = r.val + 1
            · simp only [h2, ↓reduceIte, hexp]; ring
            · simp only [h2, ↓reduceIte]; ring
        · intro ⟨j', q⟩ _ hne
          by_cases hjj : j = j'
          · subst hjj
            have hqn : q.val + 1 ≠ ks j - 1 := fun h => hne (by
              dsimp only [yl]; congr 1; ext; dsimp; omega)
            simp [hS_Z, hqn]
          · simp [TZ_inv, x0, hjj]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro ⟨j', p⟩ _ hne
        have hnot : ¬ (r.val = j'.val + 1 ∧ p.val = 0) := by
          rintro ⟨h1, h2⟩
          apply hne
          have hjeq : j' = j := Fin.ext (by dsimp [j]; omega)
          subst hjeq
          dsimp only [x0]; congr 1; ext; exact h2
        simp [hQ_Z, hnot]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [hr, ↓reduceDIte]
      refine Finset.sum_eq_zero fun ⟨j', p⟩ _ => ?_
      have hne : r.val ≠ j'.val + 1 := by omega
      simp [hQ_Z, hne]
  -- 4. U contribution: nonzero only at r = R + 1 and c = R + 1
  have hU : (∑ p : Fin (dStar - 1), Q r (Sum.inr (Sum.inr (Sum.inr p))) *
        (∑ q : Fin (dStar - 1), lowerPathInv (dStar - 1) p q * S (Sum.inr (Sum.inr (Sum.inr q))) c)) =
      if r.val = R + 1 ∧ c.val = R + 1 then d0 else 0 := by
    have hQ_U : ∀ p : Fin (dStar - 1), Q r (Sum.inr (Sum.inr (Sum.inr p))) =
        if r.val = R + 1 then -Polynomial.X * Polynomial.C (d0.coeff (p.val + 2)) else 0 := by
      intro p; simp [Q, M, A, charMatRecipGen, subdivMatTyped]; split_ifs <;> simp
    have hS_U : ∀ q : Fin (dStar - 1), S (Sum.inr (Sum.inr (Sum.inr q))) c =
        if q.val = 0 ∧ c.val = R + 1 then -Polynomial.X else 0 := by
      intro q; simp [S, M, A, charMatRecipGen, subdivMatTyped]; split_ifs <;> simp
    by_cases hrc : r.val = R + 1 ∧ c.val = R + 1
    · simp only [hrc]
      have hsum_d0 : ∑ p : Fin (dStar - 1), Polynomial.C (d0.coeff (p.val + 2)) * Polynomial.X ^ (p.val + 2) = d0 := by
        ext m
        rw [Polynomial.finsetSum_coeff]
        simp only [Polynomial.coeff_C_mul_X_pow]
        rcases m with _ | m
        · rw [hd0_0]; exact Finset.sum_eq_zero fun p _ => by simp
        · rcases m with _ | m
          · rw [hd0_1]; exact Finset.sum_eq_zero fun p _ => by simp
          · by_cases hm : m < dStar - 1
            · rw [Finset.sum_eq_single (⟨m, hm⟩ : Fin (dStar - 1))]
              · simp
              · intro p _ hp
                have hne : m ≠ p.val := fun h => hp (Fin.ext h.symm)
                simp [hne]
              · intro h; exact (h (Finset.mem_univ _)).elim
            · rw [hd0_deg (m + 2) (by omega)]
              exact Finset.sum_eq_zero fun p _ => by
                have hne : m ≠ p.val := by have := p.isLt; omega
                simp [hne]
      rw [← hsum_d0]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hQ_U p, Finset.sum_eq_single (⟨0, by omega⟩ : Fin (dStar - 1))]
      · simp only [hrc.1, hrc.2, ↓reduceIte, hS_U, and_self, lowerPathInv, Nat.zero_le, Nat.sub_zero]
        rw [pow_add, pow_two]; ring
      · intro q _ hq0
        have hne : q.val ≠ 0 := fun h => hq0 (Fin.ext h)
        simp [hS_U, hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [hrc, ↓reduceIte]
      refine Finset.sum_eq_zero fun p _ => ?_
      by_cases hr : r.val = R + 1
      · have hc : c.val ≠ R + 1 := fun h => hrc ⟨hr, h⟩
        have : ∑ q : Fin (dStar - 1), lowerPathInv (dStar - 1) p q * S (Sum.inr (Sum.inr (Sum.inr q))) c = 0 :=
          Finset.sum_eq_zero fun q _ => by simp [hS_U, hc]
        rw [this, mul_zero]
      · simp [hQ_U, hr]
  rw [hY, hX, hZ, hU]
  -- Helper polynomial reconstructions from Y-block sums
  have ha_sum : ∑ p : Fin (L - 2), Polynomial.C (a.coeff (p.val + 2)) * Polynomial.X ^ (p.val + 2) = a := by
    ext m
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rcases m with _ | m
    · rw [ha_0]; exact Finset.sum_eq_zero fun p _ => by simp
    · rcases m with _ | m
      · rw [ha_1]; exact Finset.sum_eq_zero fun p _ => by simp
      · by_cases hm : m < L - 2
        · rw [Finset.sum_eq_single (⟨m, hm⟩ : Fin (L - 2))]
          · simp
          · intro p _ hp
            have hne : m ≠ p.val := fun h => hp (Fin.ext h.symm)
            simp [hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · rw [ha_deg (m + 2) (by omega)]
          exact Finset.sum_eq_zero fun p _ => by
            have hne : m ≠ p.val := by have := p.isLt; omega
            simp [hne]
  have hpoly_sum : ∀ (f : Polynomial ℝ) (deg : ℕ), deg ≤ L - 1 → (∀ m, deg ≤ m → f.coeff m = 0) →
      Polynomial.C (f.coeff 0) * Polynomial.X +
        ∑ p : Fin (L - 2), Polynomial.C (f.coeff (p.val + 1)) * Polynomial.X ^ (p.val + 2) =
      Polynomial.X * f := by
    intro f deg hdeg_le hdeg
    ext m
    rw [Polynomial.coeff_add, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X]
    rcases m with _ | m
    · simp
    · rw [Polynomial.coeff_X_mul]
      rcases m with _ | m
      · simp
      · simp only [show m + 2 ≠ 1 by omega, ↓reduceIte, zero_add]
        by_cases hm : m < L - 2
        · rw [Finset.sum_eq_single (⟨m, hm⟩ : Fin (L - 2))]
          · simp
          · intro p _ hp
            have hne : m ≠ p.val := fun h => hp (Fin.ext h.symm)
            simp [hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · rw [hdeg (m + 1) (by omega)]
          exact Finset.sum_eq_zero fun p _ => by
            have hne : m ≠ p.val := by have := p.isLt; omega
            simp [hne]
  -- Case split on r: r = 0, r = R + 1, or 1 ≤ r ≤ R
  have hP_entry : P r c =
      (if r = c then 1 else 0) -
      Polynomial.X * Polynomial.C (if c.val = 0 then
        if h1 : 1 ≤ r.val ∧ r.val ≤ R then (vs ⟨r.val - 1, by omega⟩).coeff 0
        else if r.val = R + 1 then v0.coeff 0
        else 0
      else 0) := by
    simp [P, M, A, charMatRecipGen, subdivMatTyped, Matrix.one_apply]
  rw [hP_entry]
  dsimp only [bidiagIB]
  by_cases hr0 : r.val = 0
  · have hnot_mid : ¬ (1 ≤ r.val ∧ r.val ≤ R) := by omega
    have hnot_R : r.val ≠ R + 1 := by omega
    have hY0 : ∑ p : Fin (L - 2), Polynomial.C (A (Sum.inl r) (Sum.inr (Sum.inl p))) * Polynomial.X ^ (p.val + 2) = a := by
      convert ha_sum using 2 with p
      simp [A, subdivMatTyped, hr0]
    simp only [hnot_mid, hnot_R, ↓reduceDIte, ↓reduceIte, false_and]
    by_cases hc0 : c.val = 0
    · have hrc : r = c := Fin.ext (by omega)
      have hc1 : c.val ≠ 1 := by omega
      simp only [hc1, and_false, ↓reduceIte]
      simp only [hr0, hc0, ↓reduceDIte, ↓reduceIte, map_zero, mul_zero, sub_zero, add_zero]
      rw [hY0]; simp [hrc]
    · have hne : r ≠ c := fun h => hc0 (by rw [← h, hr0])
      by_cases hc1 : c.val = 1
      · simp [hc1, hr0, hne]
      · simp [hc0, hc1, hr0, hne]
  · by_cases hrR : r.val = R + 1
    · have hnot_mid : ¬ (1 ≤ r.val ∧ r.val ≤ R) := by omega
      have hYR : ∑ p : Fin (L - 2), Polynomial.C (A (Sum.inl r) (Sum.inr (Sum.inl p))) * Polynomial.X ^ (p.val + 2) =
          ∑ p : Fin (L - 2), Polynomial.C (v0.coeff (p.val + 1)) * Polynomial.X ^ (p.val + 2) := by
        refine Finset.sum_congr rfl fun p _ => by simp [A, subdivMatTyped, hr0, hnot_mid]
      simp only [hnot_mid, hr0, ↓reduceDIte, ↓reduceIte, false_and]
      by_cases hc0 : c.val = 0
      · have hne : r ≠ c := fun h => hr0 (by rw [h, hc0])
        have hcR : c.val ≠ R + 1 := by omega
        simp only [hcR, and_false, ↓reduceIte]
        simp only [hrR, hc0, hne, ↓reduceDIte, ↓reduceIte, add_zero, zero_sub]
        rw [hYR]
        have hv0 := hpoly_sum v0 dStar hdStar_le hv0_deg
        linear_combination -hv0
      · by_cases hcR : c.val = R + 1
        · have hrc : r = c := Fin.ext (by omega)
          simp [hcR, hrc]
        · have hne : r ≠ c := fun h => hcR (by rw [← h, hrR])
          simp [hc0, hrR, hcR, hne]
    · have hr_mid : 1 ≤ r.val ∧ r.val ≤ R := by omega
      have hYj : ∑ p : Fin (L - 2), Polynomial.C (A (Sum.inl r) (Sum.inr (Sum.inl p))) * Polynomial.X ^ (p.val + 2) =
          ∑ p : Fin (L - 2), Polynomial.C ((vs ⟨r.val - 1, by omega⟩).coeff (p.val + 1)) * Polynomial.X ^ (p.val + 2) := by
        refine Finset.sum_congr rfl fun p _ => by simp [A, subdivMatTyped, hr0, hr_mid]
      simp only [hr_mid, and_self, hr0, hrR, ↓reduceDIte, ↓reduceIte, false_and]
      by_cases hc0 : c.val = 0
      · have hne : r ≠ c := fun h => hr0 (by rw [h, hc0])
        have hcr : c.val ≠ r.val := by omega
        have hcr1 : c.val ≠ r.val + 1 := by omega
        simp only [hcr, hcr1, ↓reduceIte]
        simp only [hc0, hne, ↓reduceIte, add_zero, zero_sub]
        rw [hYj]
        have hvj := hpoly_sum (vs ⟨r.val - 1, by omega⟩) (ks ⟨r.val - 1, by omega⟩)
          (le_trans (hks_le _) hdStar_le) (hvs_deg _)
        linear_combination -hvj
      · by_cases hcr : c.val = r.val
        · have hrc : r = c := Fin.ext hcr.symm
          have hc0' : c ≠ 0 := fun h => hc0 (by rw [h]; rfl)
          simp [hc0', hcr, hrc]
        · by_cases hcr1 : c.val = r.val + 1
          · have hne : r ≠ c := fun h => hcr (by rw [h])
            simp [hcr1, hne]
          · have hne : r ≠ c := fun h => hcr (by rw [h])
            simp [hc0, hcr, hcr1, hne]

/-! ### Part 4: Explicit `SubdivV ≃ Fin D` indexing, NNZ count, and exact bitmask soundness -/

/-- Prefix offset of `Z`-chain `j` (`∑_{i < j} (ks i - 1)`). -/
def zOffset {R : ℕ} (ks : Fin R → ℕ) (j : Fin R) : ℕ :=
  ∑ i : Fin R, if i.val < j.val then ks i - 1 else 0

/-- Exact `Nat` index of a vertex in `SubdivV R L dStar ks` (matching `matrix_C1..C4.json`!). -/
def subdivToNat {R : ℕ} (L dStar : ℕ) (ks : Fin R → ℕ) : SubdivV R L dStar ks → ℕ
  | Sum.inl r => r.val
  | Sum.inr (Sum.inl p) => (R + 2) + p.val
  | Sum.inr (Sum.inr (Sum.inl p)) => (R + L) + p.val
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨j, p⟩))) => (R + 2 * L - 2) + zOffset ks j + p.val
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr p))) => ((∑ j : Fin R, ks j) + 2 * L - 2) + p.val

private lemma zOffset_lt_sum {R : ℕ} (ks : Fin R → ℕ) (_hks : ∀ j, 2 ≤ ks j) (j : Fin R)
    (p : Fin (ks j - 1)) :
    zOffset ks j + p.val < ∑ i : Fin R, (ks i - 1) := by
  unfold zOffset
  have hle : (∑ i : Fin R, if i.val < j.val then ks i - 1 else 0) + (ks j - 1) ≤
      ∑ i : Fin R, (ks i - 1) := by
    rw [← Finset.add_sum_erase (s := Finset.univ) (a := j) (f := fun i : Fin R => ks i - 1) (Finset.mem_univ j)]
    have hsplit : ∑ i : Fin R, (if i.val < j.val then ks i - 1 else 0) =
        ∑ i ∈ Finset.univ.erase j, (if i.val < j.val then ks i - 1 else 0) := by
      rw [← Finset.add_sum_erase (s := Finset.univ) (a := j) (f := fun i : Fin R => if i.val < j.val then ks i - 1 else 0) (Finset.mem_univ j)]
      simp
    rw [hsplit, add_comm]
    refine Nat.add_le_add_left (Finset.sum_le_sum fun i _ => ?_) _
    split_ifs <;> omega
  omega

private lemma sum_ks_sub_one {R : ℕ} (ks : Fin R → ℕ) (hks : ∀ j, 2 ≤ ks j) :
    R + ∑ i : Fin R, (ks i - 1) = ∑ i : Fin R, ks i := by
  have h1 : ∑ i : Fin R, (1 + (ks i - 1)) = ∑ i : Fin R, ks i :=
    Finset.sum_congr rfl fun i _ => by have := hks i; omega
  rw [Finset.sum_add_distrib] at h1
  simpa using h1

private lemma subdivToNat_lt {R : ℕ} (L dStar : ℕ) (_hL : 3 ≤ L) (_hdStar : 2 ≤ dStar)
    (ks : Fin R → ℕ) (hks : ∀ j, 2 ≤ ks j) (v : SubdivV R L dStar ks) :
    subdivToNat L dStar ks v < (∑ j : Fin R, ks j) + 2 * L + dStar - 3 := by
  have hS := sum_ks_sub_one ks hks
  have hSR : R ≤ ∑ j : Fin R, ks j := by omega
  rcases v with r | p | p | ⟨j, p⟩ | p
  · simp only [subdivToNat]; omega
  · simp only [subdivToNat]; omega
  · simp only [subdivToNat]; omega
  · simp only [subdivToNat]
    have hlt := zOffset_lt_sum ks hks j p
    omega
  · simp only [subdivToNat]; omega

private lemma subdivToNat_injective {R : ℕ} (L dStar : ℕ) (_hL : 3 ≤ L)
    (ks : Fin R → ℕ) (hks : ∀ j, 2 ≤ ks j) :
    Function.Injective (subdivToNat L dStar ks) := by
  have hS := sum_ks_sub_one ks hks
  have hz_ord : ∀ (j₁ j₂ : Fin R) (p₁ : Fin (ks j₁ - 1)) (p₂ : Fin (ks j₂ - 1)),
      j₁.val < j₂.val → zOffset ks j₁ + p₁.val < zOffset ks j₂ := by
    intro j₁ j₂ p₁ p₂ hlt
    have hle : zOffset ks j₁ + (ks j₁ - 1) ≤ zOffset ks j₂ := by
      unfold zOffset
      rw [← Finset.add_sum_erase (s := Finset.univ) (a := j₁) (f := fun i => if i.val < j₂.val then ks i - 1 else 0) (Finset.mem_univ j₁)]
      simp only [hlt, ↓reduceIte]
      rw [add_comm (ks j₁ - 1)]
      refine Nat.add_le_add_right ?_ _
      rw [← Finset.add_sum_erase (s := Finset.univ) (a := j₁) (f := fun i => if i.val < j₁.val then ks i - 1 else 0) (Finset.mem_univ j₁)]
      simp only [lt_irrefl, ↓reduceIte, zero_add]
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs <;> omega
    omega
  intro x y hxy
  rcases x with r | p | p | ⟨j, p⟩ | p <;> rcases y with r' | q | q | ⟨j', q⟩ | q
  all_goals simp only [subdivToNat] at hxy
  · congr 1; ext; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; have := zOffset_lt_sum ks hks j' q; omega
  · exfalso; omega
  · exfalso; omega
  · congr 1; congr 1; ext; omega
  · exfalso; omega
  · exfalso; have := zOffset_lt_sum ks hks j' q; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · congr 1; congr 1; congr 1; ext; omega
  · exfalso; have := zOffset_lt_sum ks hks j' q; omega
  · exfalso; omega
  · exfalso; have := zOffset_lt_sum ks hks j p; omega
  · exfalso; have := zOffset_lt_sum ks hks j p; omega
  · exfalso; have := zOffset_lt_sum ks hks j p; omega
  · by_cases hjj : j = j'
    · subst hjj
      have hpq : p = q := Fin.ext (by omega)
      subst hpq; rfl
    · rcases lt_or_gt_of_ne (fun h => hjj (Fin.ext h)) with hlt | hgt
      · have := hz_ord j j' p q hlt; omega
      · have := hz_ord j' j q p hgt; omega
  · exfalso; have := zOffset_lt_sum ks hks j p; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; have := zOffset_lt_sum ks hks j' q; omega
  · congr 1; congr 1; congr 1; congr 1; ext; omega

/-- Explicit equivalence `SubdivV R L dStar ks ≃ Fin D` matching `matrix_C1..C4.json` indices. -/
noncomputable def subdivEquiv {R : ℕ} (L dStar : ℕ) (hL : 3 ≤ L) (hdStar : 2 ≤ dStar)
    (ks : Fin R → ℕ) (hks : ∀ j, 2 ≤ ks j) :
    SubdivV R L dStar ks ≃ Fin ((∑ j : Fin R, ks j) + 2 * L + dStar - 3) := by
  let f : SubdivV R L dStar ks → Fin ((∑ j : Fin R, ks j) + 2 * L + dStar - 3) :=
    fun v => ⟨subdivToNat L dStar ks v, subdivToNat_lt L dStar hL hdStar ks hks v⟩
  have hfinj : Function.Injective f := fun x y h =>
    subdivToNat_injective L dStar hL ks hks (congrArg Fin.val h)
  have hcard : Fintype.card (SubdivV R L dStar ks) =
      Fintype.card (Fin ((∑ j : Fin R, ks j) + 2 * L + dStar - 3)) := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]
    have hS := sum_ks_sub_one ks hks
    omega
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard⟩)

/-- Concrete `D × D` subdivision matrix on `Fin D`. -/
noncomputable def subdivMat {R : ℕ} (L dStar : ℕ) (hL : 3 ≤ L) (hdStar : 2 ≤ dStar)
    (ks : Fin R → ℕ) (hks : ∀ j, 2 ≤ ks j) (ws : Fin R → ℝ)
    (a : Polynomial ℝ) (vs : Fin R → Polynomial ℝ) (v0 d0 : Polynomial ℝ) :
    Matrix (Fin ((∑ j : Fin R, ks j) + 2 * L + dStar - 3))
           (Fin ((∑ j : Fin R, ks j) + 2 * L + dStar - 3)) ℝ :=
  (subdivMatTyped L dStar ks ws a vs v0 d0).reindex
    (subdivEquiv L dStar hL hdStar ks hks) (subdivEquiv L dStar hL hdStar ks hks)

/-- Exact determinant of `subdivMat` equals `det(bidiagIB L ks ws a vs v0 d0)`. -/
theorem subdivMat_det_eq_bidiagIB_det {R : ℕ} (L dStar : ℕ)
    (hL : 3 ≤ L) (hdStar : 2 ≤ dStar) (hdStar_le : dStar ≤ L - 1)
    (ks : Fin R → ℕ) (ws : Fin R → ℝ)
    (hks : ∀ j : Fin R, 2 ≤ ks j) (hks_le : ∀ j : Fin R, ks j ≤ dStar)
    (a : Polynomial ℝ) (vs : Fin R → Polynomial ℝ) (v0 d0 : Polynomial ℝ)
    (ha_0 : a.coeff 0 = 0) (ha_1 : a.coeff 1 = 0) (ha_deg : ∀ m, L ≤ m → a.coeff m = 0)
    (hvs_deg : ∀ j m, ks j ≤ m → (vs j).coeff m = 0)
    (hv0_deg : ∀ m, dStar ≤ m → v0.coeff m = 0)
    (hd0_0 : d0.coeff 0 = 0) (hd0_1 : d0.coeff 1 = 0) (hd0_deg : ∀ m, dStar < m → d0.coeff m = 0) :
    (charMatRecip (subdivMat L dStar hL hdStar ks hks ws a vs v0 d0)).det =
      (bidiagIB L ks ws a vs v0 d0).det := by
  let e := subdivEquiv L dStar hL hdStar ks hks
  have hre : charMatRecip (subdivMat L dStar hL hdStar ks hks ws a vs v0 d0) =
      (charMatRecipGen (subdivMatTyped L dStar ks ws a vs v0 d0)).reindex e e := by
    refine Matrix.ext fun i j => ?_
    simp only [charMatRecip, charMatRecipGen, subdivMat, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      EmbeddingLike.apply_eq_iff_eq]
    rfl
  rw [hre, Matrix.det_reindex_self]
  exact subdivMatTyped_det_eq_bidiagIB_det L dStar hL hdStar hdStar_le ks ws hks hks_le a vs v0 d0
    ha_0 ha_1 ha_deg hvs_deg hv0_deg hd0_0 hd0_1 hd0_deg

/-- Nonnegativity & ring membership for `subdivMat`. -/
theorem subdivMat_overRNonneg (S : Subring ℝ) {R : ℕ} (L dStar : ℕ)
    (hL : 3 ≤ L) (hdStar : 2 ≤ dStar) (ks : Fin R → ℕ) (hks : ∀ j, 2 ≤ ks j)
    (ws : Fin R → ℝ) (a : Polynomial ℝ) (vs : Fin R → Polynomial ℝ) (v0 d0 : Polynomial ℝ)
    (hws : ∀ j, RNonneg S (ws j)) (ha : ∀ m, RNonneg S (a.coeff m))
    (hvs : ∀ j m, RNonneg S ((vs j).coeff m)) (hv0 : ∀ m, RNonneg S (v0.coeff m))
    (hd0 : ∀ m, RNonneg S (d0.coeff m)) :
    MatrixOverRNonneg S (subdivMat L dStar hL hdStar ks hks ws a vs v0 d0) := by
  have h0 : RNonneg S 0 := ⟨S.zero_mem, le_rfl⟩
  have h1 : RNonneg S 1 := ⟨S.one_mem, by norm_num⟩
  intro i j
  dsimp only [subdivMat, Matrix.reindex_apply, Matrix.submatrix_apply]
  generalize (subdivEquiv L dStar hL hdStar ks hks).symm i = x
  generalize (subdivEquiv L dStar hL hdStar ks hks).symm j = y
  rcases x with r | p | p | ⟨jj, p⟩ | p <;> rcases y with c | q | q | ⟨jj', q⟩ | q <;>
  · dsimp only [subdivMatTyped]
    try split_ifs
    all_goals first | exact h0 | exact h1 | exact hws _ | exact ha _ | exact hvs _ _ | exact hv0 _ | exact hd0 _

/-- Exact support bitmask lemmas for `buildAdjMask` and `buildRevAdjMask`. -/
lemma buildAdjMask_size (D : ℕ) (edges : List (ℕ × ℕ)) :
    (buildAdjMask D edges).size = D := by
  unfold buildAdjMask
  suffices ∀ (es : List (ℕ × ℕ)) (acc : Array ℕ), acc.size = D →
      (es.foldl (fun arr (u, v) => if h : u < arr.size then arr.set u (arr[u] ||| (1 <<< v)) h else arr) acc).size = D by
    exact this edges (Array.replicate D 0) Array.size_replicate
  intro es
  induction es with
  | nil => intro acc h; exact h
  | cons e tl ih =>
    intro acc h
    rcases e with ⟨u, v⟩
    dsimp only [List.foldl_cons]
    split_ifs with hu
    · exact ih _ (by simp [h])
    · exact ih _ h

lemma buildRevAdjMask_size (D : ℕ) (edges : List (ℕ × ℕ)) :
    (buildRevAdjMask D edges).size = D :=
  buildAdjMask_size D (edges.map Prod.swap)

private lemma buildAdjMask_foldl_bit (D : ℕ) (es : List (ℕ × ℕ)) (acc : Array ℕ) (hsz : acc.size = D)
    (u v : Fin D) :
    ((((es.foldl (fun arr (a, b) => if h : a < arr.size then arr.set a (arr[a] ||| (1 <<< b)) h else arr) acc).getD u.val 0) >>> v.val) &&& 1 = 1) ↔
      (((acc.getD u.val 0) >>> v.val) &&& 1 = 1) ∨ (u.val, v.val) ∈ es := by
  induction es generalizing acc with
  | nil => simp
  | cons e tl ih =>
    rcases e with ⟨a, b⟩
    dsimp only [List.foldl_cons]
    by_cases ha : a < acc.size
    · simp only [ha, ↓reduceDIte]
      have hsz' : (acc.set a (acc[a] ||| (1 <<< b)) ha).size = D := by simp [hsz]
      rw [ih _ hsz']
      have hget : (acc.set a (acc[a] ||| (1 <<< b)) ha).getD u.val 0 =
          if a = u.val then (acc.getD u.val 0) ||| (1 <<< b) else acc.getD u.val 0 := by
        have hlt_u : u.val < acc.size := by omega
        have hlt_s : u.val < (acc.set a (acc[a] ||| (1 <<< b)) ha).size := by simp; omega
        by_cases hau : a = u.val
        · subst hau
          simp [Array.getD, hlt_u]
        · simp [Array.getD, hlt_u, hau]
      rw [hget]
      by_cases hau : a = u.val
      · simp only [hau, ↓reduceIte, testBit_or_iff, testBit_shiftLeft_one, List.mem_cons]
        constructor
        · rintro ((h1 | h2) | h3)
          · exact Or.inl h1
          · exact Or.inr (Or.inl (by rw [h2]))
          · exact Or.inr (Or.inr h3)
        · rintro (h1 | (h2 | h3))
          · exact Or.inl (Or.inl h1)
          · exact Or.inl (Or.inr (congrArg Prod.snd h2).symm)
          · exact Or.inr h3
      · simp only [hau, ↓reduceIte, List.mem_cons]
        constructor
        · rintro (h1 | h2)
          · exact Or.inl h1
          · exact Or.inr (Or.inr h2)
        · rintro (h1 | (h2 | h3))
          · exact Or.inl h1
          · exact (hau (congrArg Prod.fst h2).symm).elim
          · exact Or.inr h3
    · simp only [ha, ↓reduceDIte]
      rw [ih acc hsz]
      simp only [List.mem_cons]
      have hne : (u.val, v.val) ≠ (a, b) := fun h => ha (by
        have h1 : u.val = a := congrArg Prod.fst h
        omega)
      simp [hne]

lemma buildAdjMask_bit_one_iff (D : ℕ) (edges : List (ℕ × ℕ)) (u v : Fin D) :
    ((((buildAdjMask D edges)[u.val]'(by rw [buildAdjMask_size]; exact u.isLt)) >>> v.val) &&& 1 = 1) ↔
      (u.val, v.val) ∈ edges := by
  have hu : u.val < (buildAdjMask D edges).size := by rw [buildAdjMask_size]; exact u.isLt
  have h := buildAdjMask_foldl_bit D edges (Array.replicate D 0) Array.size_replicate u v
  have hget : (buildAdjMask D edges).getD u.val 0 = (buildAdjMask D edges)[u.val]'hu := by
    simp [Array.getD, hu]
  have h0 : ((Array.replicate D 0).getD u.val 0) = 0 := by simp [Array.getD, u.isLt]
  rw [← hget]
  unfold buildAdjMask
  rw [h, h0]
  simp

lemma buildRevAdjMask_bit_one_iff (D : ℕ) (edges : List (ℕ × ℕ)) (v u : Fin D) :
    ((((buildRevAdjMask D edges)[v.val]'(by rw [buildRevAdjMask_size]; exact v.isLt)) >>> u.val) &&& 1 = 1) ↔
      (u.val, v.val) ∈ edges := by
  have h := buildAdjMask_bit_one_iff D (edges.map Prod.swap) v u
  have hmem : (v.val, u.val) ∈ edges.map Prod.swap ↔ (u.val, v.val) ∈ edges := by
    simp only [List.mem_map]
    constructor
    · rintro ⟨⟨a, b⟩, hab, heq⟩
      simp only [Prod.swap_prod_mk, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩; exact hab
    · intro h'; exact ⟨(u.val, v.val), h', rfl⟩
  exact h.trans hmem

/-- Exact computable edge list of `subdivMat` given boolean positivity masks `aPos` (for `a_{p+2}`)
and `d0Pos` (for `d_{0, p+2}`), assuming `ws > 0`, `vs_j` positive on `[0, ks j - 1]`, `v0` positive on `[0, dStar - 1]`. -/
def subdivEdgeList {R : ℕ} (L dStar : ℕ) (ks : Fin R → ℕ)
    (aPos : Fin (L - 2) → Bool) (d0Pos : Fin (dStar - 1) → Bool) : List (ℕ × ℕ) :=
  let yStart := R + 2
  let xStart := R + L
  let zStart := R + 2 * L - 2
  let uStart := (∑ j : Fin R, ks j) + 2 * L - 2
  -- 1. V0 -> V0: (j+1, 0) for j : Fin R, and (R+1, 0)
  let e_v0v0 : List (ℕ × ℕ) :=
    (List.finRange R).map (fun j => (j.val + 1, 0)) ++ [(R + 1, 0)]
  -- 2. V0 -> Y: (0, yStart + p) where aPos p, (j+1, yStart + p) for p < ks j - 1, (R+1, yStart + p) for p < dStar - 1
  let e_0y : List (ℕ × ℕ) :=
    ((List.finRange (L - 2)).filter aPos).map (fun p => (0, yStart + p.val))
  let e_jy : List (ℕ × ℕ) :=
    (List.finRange R).flatMap fun j =>
      (List.finRange (ks j - 1)).map (fun p => (j.val + 1, yStart + p.val))
  let e_R1y : List (ℕ × ℕ) :=
    (List.finRange (dStar - 1)).map (fun p => (R + 1, yStart + p.val))
  -- 3. V0 -> X: (0, xStart)
  let e_0x : List (ℕ × ℕ) := [(0, xStart)]
  -- 4. V0 -> Z: (j+1, zStart + zOffset ks j)
  let e_jZ : List (ℕ × ℕ) :=
    (List.finRange R).map (fun j => (j.val + 1, zStart + zOffset ks j))
  -- 5. V0 -> U: (R+1, uStart + p) where d0Pos p
  let e_R1u : List (ℕ × ℕ) :=
    ((List.finRange (dStar - 1)).filter d0Pos).map (fun p => (R + 1, uStart + p.val))
  -- 6. Y -> V0 and Y -> Y
  let e_Y : List (ℕ × ℕ) :=
    (yStart, 0) :: (List.finRange (L - 3)).map (fun q => (yStart + q.val + 1, yStart + q.val))
  -- 7. X -> V0 and X -> X
  let e_X : List (ℕ × ℕ) :=
    (xStart + (L - 3), 1) :: (List.finRange (L - 3)).map (fun p => (xStart + p.val, xStart + p.val + 1))
  -- 8. Z -> V0 and Z -> Z
  let e_Z : List (ℕ × ℕ) :=
    (List.finRange R).flatMap fun j =>
      let base := zStart + zOffset ks j
      let last := base + (ks j - 2)
      (last, j.val + 1) :: (last, j.val + 2) ::
        (List.finRange (ks j - 2)).map (fun p => (base + p.val, base + p.val + 1))
  -- 9. U -> V0 and U -> U
  let e_U : List (ℕ × ℕ) :=
    (uStart, R + 1) :: (List.finRange (dStar - 2)).map (fun q => (uStart + q.val + 1, uStart + q.val))
  e_v0v0 ++ e_0y ++ e_jy ++ e_R1y ++ e_0x ++ e_jZ ++ e_R1u ++ e_Y ++ e_X ++ e_Z ++ e_U

/-- Exact support equivalence: `(u, v) ∈ subdivEdgeList ↔ 0 < subdivMat u v` (and `subdivMat u v ≠ 0`). -/
theorem subdivMat_pos_iff_mem_edgeList {R : ℕ} (L dStar : ℕ)
    (hL : 3 ≤ L) (hdStar : 2 ≤ dStar) (hdStar_le : dStar ≤ L - 1)
    (ks : Fin R → ℕ) (hks : ∀ j, 2 ≤ ks j) (hks_le : ∀ j, ks j ≤ dStar)
    (ws : Fin R → ℝ) (hws_pos : ∀ j, 0 < ws j)
    (a : Polynomial ℝ) (aPos : Fin (L - 2) → Bool)
    (ha_pos : ∀ p : Fin (L - 2), (aPos p = true → 0 < a.coeff (p.val + 2)) ∧ (aPos p = false → a.coeff (p.val + 2) = 0))
    (vs : Fin R → Polynomial ℝ)
    (hvs_pos : ∀ j : Fin R, ∀ m : ℕ, m < ks j → 0 < (vs j).coeff m)
    (hvs_deg : ∀ j : Fin R, ∀ m : ℕ, ks j ≤ m → (vs j).coeff m = 0)
    (v0 : Polynomial ℝ)
    (hv0_pos : ∀ m : ℕ, m < dStar → 0 < v0.coeff m)
    (hv0_deg : ∀ m : ℕ, dStar ≤ m → v0.coeff m = 0)
    (d0 : Polynomial ℝ) (d0Pos : Fin (dStar - 1) → Bool)
    (hd0_pos : ∀ p : Fin (dStar - 1), (d0Pos p = true → 0 < d0.coeff (p.val + 2)) ∧ (d0Pos p = false → d0.coeff (p.val + 2) = 0)) :
    let A := subdivMat L dStar hL hdStar ks hks ws a vs v0 d0
    let edges := subdivEdgeList L dStar ks aPos d0Pos
    (∀ u v, 0 ≤ A u v) ∧
    (∀ u v, 0 < A u v ↔ (u.val, v.val) ∈ edges) ∧
    (∀ u v, A u v ≠ 0 ↔ (u.val, v.val) ∈ edges) := by
  dsimp only
  set e := subdivEquiv L dStar hL hdStar ks hks
  set AT := subdivMatTyped L dStar ks ws a vs v0 d0
  set A := subdivMat L dStar hL hdStar ks hks ws a vs v0 d0
  set edges := subdivEdgeList L dStar ks aPos d0Pos
  have ha_nn : ∀ q : Fin (L - 2), 0 ≤ a.coeff (q.val + 2) := fun q => by
    cases h : aPos q; rw [(ha_pos q).2 h]; exact ((ha_pos q).1 h).le
  have hd0_nn : ∀ q : Fin (dStar - 1), 0 ≤ d0.coeff (q.val + 2) := fun q => by
    cases h : d0Pos q; rw [(hd0_pos q).2 h]; exact ((hd0_pos q).1 h).le
  have hvs_nn : ∀ (j : Fin R) (m : ℕ), 0 ≤ (vs j).coeff m := fun j m => by
    by_cases hm : m < ks j; exact (hvs_pos j m hm).le; rw [hvs_deg j m (by omega)]
  have hv0_nn : ∀ m : ℕ, 0 ≤ v0.coeff m := fun m => by
    by_cases hm : m < dStar; exact (hv0_pos m hm).le; rw [hv0_deg m (by omega)]
  have hAT_nn : ∀ x y, 0 ≤ AT x y := by
    intro x y
    rcases x with r | p | p | ⟨jj, p⟩ | p <;> rcases y with c | q | q | ⟨jj', q⟩ | q <;>
    · dsimp only [AT, subdivMatTyped]
      repeat split_ifs
      all_goals first
        | exact le_rfl
        | exact zero_le_one
        | exact (hws_pos _).le
        | exact ha_nn _
        | exact hd0_nn _
        | exact hvs_nn _ _
        | exact hv0_nn _
  have hA_nn : ∀ u v, 0 ≤ A u v := fun u v => hAT_nn (e.symm u) (e.symm v)
  have hval_e : ∀ x : SubdivV R L dStar ks, (e x).val = subdivToNat L dStar ks x := fun _ => rfl
  have hval_symm : ∀ u, subdivToNat L dStar ks (e.symm u) = u.val := fun u => by
    rw [← hval_e (e.symm u), e.apply_symm_apply]
  have h_typed_iff : ∀ x y : SubdivV R L dStar ks,
      0 < AT x y ↔ (subdivToNat L dStar ks x, subdivToNat L dStar ks y) ∈ edges := by
    intro x y
    constructor
    · -- Forward: 0 < AT x y → (subdivToNat x, subdivToNat y) ∈ edges
      intro hpos
      dsimp only [edges, subdivEdgeList]
      simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_filter, List.mem_flatMap,
        List.mem_finRange, true_and, List.not_mem_nil, or_false]
      rcases x with r | p | p | ⟨j, p⟩ | p <;> rcases y with c | q | q | ⟨j', q⟩ | q
      · -- V0 -> V0
        dsimp only [AT, subdivMatTyped] at hpos
        by_cases hc0 : c.val = 0
        · simp only [hc0, ↓reduceIte] at hpos
          by_cases hr1 : 1 ≤ r.val ∧ r.val ≤ R
          · left; left; left; left; left; left; left; left; left; left; left
            refine ⟨⟨r.val - 1, by omega⟩, Prod.ext ?_ ?_⟩ <;> simp [subdivToNat]; omega; exact hc0.symm
          · simp only [hr1, ↓reduceDIte] at hpos
            by_cases hrR : r.val = R + 1
            · left; left; left; left; left; left; left; left; left; left; right
              exact Prod.ext (by simp [subdivToNat, hrR]) (by simp [subdivToNat, hc0])
            · simp [hrR] at hpos
        · simp [hc0] at hpos
      · -- V0 -> Y
        dsimp only [AT, subdivMatTyped] at hpos
        by_cases hr0 : r.val = 0
        · simp only [hr0, ↓reduceIte] at hpos
          have ha_t : aPos q = true := by
            cases h : aPos q
            · rw [(ha_pos q).2 h] at hpos; linarith
            · rfl
          left; left; left; left; left; left; left; left; left; right
          exact ⟨q, ha_t, Prod.ext (by simp [subdivToNat, hr0]) (by simp [subdivToNat])⟩
        · simp only [hr0, ↓reduceIte] at hpos
          by_cases hr1 : 1 ≤ r.val ∧ r.val ≤ R
          · simp only [hr1, and_self, ↓reduceDIte] at hpos
            set j : Fin R := ⟨r.val - 1, by omega⟩
            have hq_lt : q.val < ks j - 1 := by
              by_contra hge
              rw [hvs_deg j (q.val + 1) (by omega)] at hpos; linarith
            left; left; left; left; left; left; left; left; right
            exact ⟨j, ⟨q.val, hq_lt⟩, Prod.ext (by simp [subdivToNat, j]; omega) (by simp [subdivToNat])⟩
          · simp only [hr1, ↓reduceDIte] at hpos
            have hrR : r.val = R + 1 := by omega
            have hq_lt : q.val < dStar - 1 := by
              by_contra hge
              rw [hv0_deg (q.val + 1) (by omega)] at hpos; linarith
            left; left; left; left; left; left; left; right
            exact ⟨⟨q.val, hq_lt⟩, Prod.ext (by simp [subdivToNat, hrR]) (by simp [subdivToNat])⟩
      · -- V0 -> X
        dsimp only [AT, subdivMatTyped] at hpos
        split_ifs at hpos with h
        · left; left; left; left; left; left; right
          exact Prod.ext (by simp [subdivToNat, h.1]) (by simp [subdivToNat, h.2])
        · linarith
      · -- V0 -> Z
        dsimp only [AT, subdivMatTyped] at hpos
        split_ifs at hpos with h
        · left; left; left; left; left; right
          exact ⟨j', Prod.ext (by simp [subdivToNat, h.1]) (by simp [subdivToNat, h.2])⟩
        · linarith
      · -- V0 -> U
        dsimp only [AT, subdivMatTyped] at hpos
        split_ifs at hpos with hrR
        · have hd_t : d0Pos q = true := by
            cases h : d0Pos q
            · rw [(hd0_pos q).2 h] at hpos; linarith
            · rfl
          left; left; left; left; right
          exact ⟨q, hd_t, Prod.ext (by simp [subdivToNat, hrR]) (by simp [subdivToNat])⟩
        · linarith
      · -- Y -> V0
        dsimp only [AT, subdivMatTyped] at hpos
        split_ifs at hpos with h
        · left; left; left; right; left
          exact Prod.ext (by simp [subdivToNat, h.1]) (by simp [subdivToNat, h.2])
        · linarith
      · -- Y -> Y
        dsimp only [AT, subdivMatTyped] at hpos
        split_ifs at hpos with h
        · left; left; left; right; right
          exact ⟨⟨q.val, by omega⟩, Prod.ext (by simp [subdivToNat, h]; omega) (by simp [subdivToNat])⟩
        · linarith
      · simp [AT, subdivMatTyped] at hpos
      · simp [AT, subdivMatTyped] at hpos
      · simp [AT, subdivMatTyped] at hpos
      · -- X -> V0
        dsimp only [AT, subdivMatTyped] at hpos
        split_ifs at hpos with h
        · left; left; right; left
          exact Prod.ext (by simp [subdivToNat]; omega) (by simp [subdivToNat, h.2])
        · linarith
      · simp [AT, subdivMatTyped] at hpos
      · -- X -> X
        dsimp only [AT, subdivMatTyped] at hpos
        split_ifs at hpos with h
        · left; left; right; right
          exact ⟨⟨p.val, by omega⟩, Prod.ext (by simp [subdivToNat]) (by simp [subdivToNat]; omega)⟩
        · linarith
      · simp [AT, subdivMatTyped] at hpos
      · simp [AT, subdivMatTyped] at hpos
      · -- Z -> V0
        dsimp only [AT, subdivMatTyped] at hpos
        split_ifs at hpos with h1 h2 h3
        · left; right
          refine ⟨j, Or.inl (Prod.ext ?_ ?_)⟩
          · simp [subdivToNat]; omega
          · simp [subdivToNat, h2]
        · left; right
          refine ⟨j, Or.inr (Or.inl (Prod.ext ?_ ?_))⟩
          · simp [subdivToNat]; omega
          · simp [subdivToNat, h3]
        · linarith
        · linarith
      · simp [AT, subdivMatTyped] at hpos
      · simp [AT, subdivMatTyped] at hpos
      · -- Z -> Z
        dsimp only [AT, subdivMatTyped] at hpos
        split_ifs at hpos with h
        · rcases h with ⟨rfl, hpq⟩
          left; right
          refine ⟨j, Or.inr (Or.inr ⟨⟨p.val, by omega⟩, Prod.ext ?_ ?_⟩)⟩
          · simp [subdivToNat]
          · simp [subdivToNat]; omega
        · linarith
      · simp [AT, subdivMatTyped] at hpos
      · -- U -> V0
        dsimp only [AT, subdivMatTyped] at hpos
        split_ifs at hpos with h
        · right; left
          exact Prod.ext (by simp [subdivToNat, h.1]) (by simp [subdivToNat, h.2])
        · linarith
      · simp [AT, subdivMatTyped] at hpos
      · simp [AT, subdivMatTyped] at hpos
      · simp [AT, subdivMatTyped] at hpos
      · -- U -> U
        dsimp only [AT, subdivMatTyped] at hpos
        split_ifs at hpos with h
        · right; right
          exact ⟨⟨q.val, by omega⟩, Prod.ext (by simp [subdivToNat, h]; omega) (by simp [subdivToNat])⟩
        · linarith
    · -- Backward: (subdivToNat x, subdivToNat y) ∈ edges → 0 < AT x y (via subdivToNat_injective!)
      intro hmem
      suffices h_all : ∀ p ∈ edges,
          ∃ x' y' : SubdivV R L dStar ks,
            p = (subdivToNat L dStar ks x', subdivToNat L dStar ks y') ∧ 0 < AT x' y' by
        obtain ⟨x', y', heq, hpos'⟩ := h_all _ hmem
        have hx : x = x' := subdivToNat_injective L dStar hL ks hks (congrArg Prod.fst heq)
        have hy : y = y' := subdivToNat_injective L dStar hL ks hks (congrArg Prod.snd heq)
        rw [hx, hy]; exact hpos'
      intro p hp
      dsimp only [edges, subdivEdgeList] at hp
      simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_filter, List.mem_flatMap,
        List.mem_finRange, true_and, List.not_mem_nil, or_false] at hp
      rcases hp with ((((((((((⟨j, rfl⟩ | rfl) | ⟨q, hq, rfl⟩) | ⟨j, q, rfl⟩) | ⟨q, rfl⟩) | rfl) | ⟨j, rfl⟩) | ⟨q, hq, rfl⟩) | (rfl | ⟨q, rfl⟩)) | (rfl | ⟨q, rfl⟩)) | ⟨j, (rfl | rfl | ⟨q, rfl⟩)⟩) | (rfl | ⟨q, rfl⟩)
      · -- (j+1, 0)
        refine ⟨Sum.inl ⟨j.val + 1, by omega⟩, Sum.inl ⟨0, by omega⟩, by simp [subdivToNat], ?_⟩
        simp only [AT, subdivMatTyped, show 1 ≤ j.val + 1 ∧ j.val + 1 ≤ R by omega, ↓reduceIte, Nat.add_sub_cancel]
        exact hvs_pos j 0 (by have := hks j; omega)
      · -- (R+1, 0)
        refine ⟨Sum.inl ⟨R + 1, by omega⟩, Sum.inl ⟨0, by omega⟩, by simp [subdivToNat], ?_⟩
        simp only [AT, subdivMatTyped, show ¬ (1 ≤ R + 1 ∧ R + 1 ≤ R) by omega, ↓reduceDIte, ↓reduceIte]
        exact hv0_pos 0 (by omega)
      · -- (0, yStart + q)
        refine ⟨Sum.inl ⟨0, by omega⟩, Sum.inr (Sum.inl q), by simp [subdivToNat], ?_⟩
        simp only [AT, subdivMatTyped, ↓reduceIte]
        exact (ha_pos q).1 hq
      · -- (j+1, yStart + q)
        have hq_lt : q.val < L - 2 := by have := hks_le j; omega
        refine ⟨Sum.inl ⟨j.val + 1, by omega⟩, Sum.inr (Sum.inl ⟨q.val, hq_lt⟩), by simp [subdivToNat], ?_⟩
        simp only [AT, subdivMatTyped, show j.val + 1 ≠ 0 by omega, show 1 ≤ j.val + 1 ∧ j.val + 1 ≤ R by omega,
          ↓reduceIte, Nat.add_sub_cancel]
        exact hvs_pos j (q.val + 1) (by omega)
      · -- (R+1, yStart + q)
        have hq_lt : q.val < L - 2 := by omega
        refine ⟨Sum.inl ⟨R + 1, by omega⟩, Sum.inr (Sum.inl ⟨q.val, hq_lt⟩), by simp [subdivToNat], ?_⟩
        simp only [AT, subdivMatTyped, show R + 1 ≠ 0 by omega, show ¬ (1 ≤ R + 1 ∧ R + 1 ≤ R) by omega,
          ↓reduceDIte, ↓reduceIte]
        exact hv0_pos (q.val + 1) (by omega)
      · -- (0, xStart)
        refine ⟨Sum.inl ⟨0, by omega⟩, Sum.inr (Sum.inr (Sum.inl ⟨0, by omega⟩)), by simp [subdivToNat], ?_⟩
        simp [AT, subdivMatTyped]
      · -- (j+1, zStart + zOffset j)
        have hkj := hks j
        refine ⟨Sum.inl ⟨j.val + 1, by omega⟩, Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨j, ⟨0, by omega⟩⟩))),
          by simp [subdivToNat], ?_⟩
        simp [AT, subdivMatTyped]
      · -- (R+1, uStart + q)
        refine ⟨Sum.inl ⟨R + 1, by omega⟩, Sum.inr (Sum.inr (Sum.inr (Sum.inr q))), by simp [subdivToNat], ?_⟩
        simp only [AT, subdivMatTyped, ↓reduceIte]
        exact (hd0_pos q).1 hq
      · -- (yStart, 0)
        refine ⟨Sum.inr (Sum.inl ⟨0, by omega⟩), Sum.inl ⟨0, by omega⟩, by simp [subdivToNat], ?_⟩
        simp [AT, subdivMatTyped]
      · -- (yStart + q + 1, yStart + q)
        refine ⟨Sum.inr (Sum.inl ⟨q.val + 1, by omega⟩), Sum.inr (Sum.inl ⟨q.val, by omega⟩),
          by simp [subdivToNat, add_assoc], ?_⟩
        simp [AT, subdivMatTyped]
      · -- (xStart + L - 3, 1)
        refine ⟨Sum.inr (Sum.inr (Sum.inl ⟨L - 3, by omega⟩)), Sum.inl ⟨1, by omega⟩, by simp [subdivToNat], ?_⟩
        simp [AT, subdivMatTyped, show L - 3 + 1 = L - 2 by omega]
      · -- (xStart + q, xStart + q + 1)
        refine ⟨Sum.inr (Sum.inr (Sum.inl ⟨q.val, by omega⟩)), Sum.inr (Sum.inr (Sum.inl ⟨q.val + 1, by omega⟩)),
          by simp [subdivToNat, add_assoc], ?_⟩
        simp [AT, subdivMatTyped]
      · -- (z_last, j+1)
        have hkj := hks j
        refine ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨j, ⟨ks j - 2, by omega⟩⟩))), Sum.inl ⟨j.val + 1, by omega⟩,
          by simp [subdivToNat], ?_⟩
        simp only [AT, subdivMatTyped, show ks j - 2 + 1 = ks j - 1 by omega, ↓reduceIte]
        exact hws_pos j
      · -- (z_last, j+2)
        have hkj := hks j
        refine ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨j, ⟨ks j - 2, by omega⟩⟩))), Sum.inl ⟨j.val + 2, by omega⟩,
          by simp [subdivToNat], ?_⟩
        simp [AT, subdivMatTyped, show ks j - 2 + 1 = ks j - 1 by omega]
      · -- (z_q, z_{q+1})
        have hkj := hks j
        refine ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨j, ⟨q.val, by omega⟩⟩))),
          Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨j, ⟨q.val + 1, by omega⟩⟩))),
          by simp [subdivToNat, add_assoc], ?_⟩
        simp [AT, subdivMatTyped]
      · -- (uStart, R+1)
        refine ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨0, by omega⟩))), Sum.inl ⟨R + 1, by omega⟩,
          by simp [subdivToNat], ?_⟩
        simp [AT, subdivMatTyped]
      · -- (uStart + q + 1, uStart + q)
        refine ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨q.val + 1, by omega⟩))),
          Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨q.val, by omega⟩))),
          by simp [subdivToNat, add_assoc], ?_⟩
        simp [AT, subdivMatTyped]
  have hpos_iff : ∀ u v, 0 < A u v ↔ (u.val, v.val) ∈ edges := by
    intro u v
    have h := h_typed_iff (e.symm u) (e.symm v)
    rwa [hval_symm u, hval_symm v] at h
  have hne_iff : ∀ u v, A u v ≠ 0 ↔ (u.val, v.val) ∈ edges := by
    intro u v
    rw [← hpos_iff u v]
    exact ⟨fun hne => lt_of_le_of_ne (hA_nn u v) hne.symm, ne_of_gt⟩
  exact ⟨hA_nn, hpos_iff, hne_iff⟩

/-- Exact `matrixNnz` from a duplicate-free edge list matching `A u v ≠ 0`. -/
theorem matrixNnz_eq_of_edgeList {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ)
    (edges : List (ℕ × ℕ))
    (h_iff : ∀ u v : Fin D, A u v ≠ 0 ↔ (u.val, v.val) ∈ edges)
    (h_bounds : ∀ p ∈ edges, p.1 < D ∧ p.2 < D)
    (h_nodup : edges.Nodup) :
    matrixNnz A = edges.length := by
  unfold matrixNnz
  have hbij : (Finset.univ.filter (fun p : Fin D × Fin D => A p.1 p.2 ≠ 0)).card =
      edges.toFinset.card := by
    refine Finset.card_bij (fun p _ => (p.1.val, p.2.val)) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp
      exact List.mem_toFinset.mpr ((h_iff p.1 p.2).mp hp.2)
    · intro p₁ _ p₂ _ h
      exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
    · intro q hq
      have hmem : q ∈ edges := List.mem_toFinset.mp hq
      obtain ⟨h1, h2⟩ := h_bounds q hmem
      refine ⟨(⟨q.1, h1⟩, ⟨q.2, h2⟩), ?_, by ext <;> rfl⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (h_iff ⟨q.1, h1⟩ ⟨q.2, h2⟩).mpr hmem⟩
  convert hbij.trans (List.toFinset_card_of_nodup h_nodup)

/-- Exact bitmask soundness bundle from `hpos_iff` + `hne_iff`: yields `MaskSoundLower` for `adj`,
`MaskSoundLower` for `revAdj` on `Aᵀ`, and upper-bound `hadj_ub` for zero-witness certification. -/
theorem masks_sound_of_edgeList {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ)
    (edges : List (ℕ × ℕ))
    (hpos_iff : ∀ u v : Fin D, 0 < A u v ↔ (u.val, v.val) ∈ edges)
    (hne_iff : ∀ u v : Fin D, A u v ≠ 0 ↔ (u.val, v.val) ∈ edges) :
    MaskSoundLower A (buildAdjMask D edges) ∧
    MaskSoundLower A.transpose (buildRevAdjMask D edges) ∧
    (∀ u v : Fin D,
      ((((buildAdjMask D edges)[u.val]'(by rw [buildAdjMask_size]; exact u.isLt)) >>> v.val) &&& 1) = 0 →
      A u v = 0) := by
  refine ⟨⟨buildAdjMask_size D edges, fun u v hbit => ?_⟩,
          ⟨buildRevAdjMask_size D edges, fun v u hbit => ?_⟩,
          fun u v hbit0 => ?_⟩
  · exact (hpos_iff u v).mpr ((buildAdjMask_bit_one_iff D edges u v).mp hbit)
  · exact (hpos_iff u v).mpr ((buildRevAdjMask_bit_one_iff D edges v u).mp hbit)
  · by_contra hne
    have hmem := (hne_iff u v).mp hne
    have h1 := (buildAdjMask_bit_one_iff D edges u v).mpr hmem
    rw [h1] at hbit0; exact absurd hbit0 (by decide)

end BoyleHandelman.Proofs

