/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import BoyleHandelman.Proofs.Dickman
import all BoyleHandelman.Defs.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

public section

namespace BoyleHandelman.Proofs

open BoyleHandelman

/-! ### Part 1: Elementary density of `R_+` (local helper for JLL witness) -/

lemma rpos_dense_local (R : Subring ℝ) (hR : R ≠ ⊥) :
    ∀ a b : ℝ, 0 < a → a < b → ∃ x : ℝ, RPos R x ∧ a < x ∧ x < b := by
  have hex : ∃ y : ℝ, y ∈ R ∧ 0 < y ∧ y < 1 := by
    have hnot : ¬ ∀ x : ℝ, x ∈ R → ∃ n : ℤ, (n : ℝ) = x := by
      intro hall
      apply hR
      ext x
      constructor
      · intro hx
        obtain ⟨n, rfl⟩ := hall x hx
        exact intCast_mem (⊥ : Subring ℝ) n
      · intro hx
        exact (bot_le : (⊥ : Subring ℝ) ≤ R) hx
    push Not at hnot
    obtain ⟨x, hxR, hnotInt⟩ := hnot
    set y : ℝ := x - (Int.floor x : ℝ)
    have hyR : y ∈ R := R.sub_mem hxR (intCast_mem R _)
    have hy_nn : 0 ≤ y := sub_nonneg.mpr (Int.floor_le x)
    have hy_lt1 : y < 1 := by linarith [Int.lt_floor_add_one x]
    have hy_pos : 0 < y := by
      refine lt_of_le_of_ne hy_nn fun h0 => ?_
      exact hnotInt (Int.floor x) (by linarith)
    exact ⟨y, hyR, hy_pos, hy_lt1⟩
  obtain ⟨y, hyR, hy0, hy1⟩ := hex
  intro a b ha hab
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hab) hy1
  set δ : ℝ := y ^ m
  have hδR : δ ∈ R := R.pow_mem hyR m
  have hδ_pos : 0 < δ := pow_pos hy0 m
  set q : ℕ := Nat.floor (a / δ) + 1
  have hq_gt : a / δ < (q : ℝ) := by
    have := Nat.lt_floor_add_one (a / δ)
    simpa [q, Nat.cast_add, Nat.cast_one] using this
  have hq_le : (q : ℝ) ≤ a / δ + 1 := by
    have := Nat.floor_le (div_nonneg ha.le hδ_pos.le)
    simp only [q, Nat.cast_add, Nat.cast_one]
    linarith
  refine ⟨(q : ℝ) * δ, ⟨R.mul_mem (natCast_mem R q) hδR, by positivity⟩, ?_, ?_⟩
  · exact (div_lt_iff₀ hδ_pos).mp hq_gt
  · have hmul : (q : ℝ) * δ ≤ (a / δ + 1) * δ := mul_le_mul_of_nonneg_right hq_le hδ_pos.le
    have hsimp : (a / δ + 1) * δ = a + δ := by field_simp
    linarith

/-! ### Part 2: Power-trace identity `tr(A^n) = s_n(Λ)` for `HasNonzeroSpectrum A Λ` -/

private lemma fromBlocks_pow_upper {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (A : Matrix α α ℂ) (B : Matrix α β ℂ) (D : Matrix β β ℂ) :
    ∀ n : ℕ, ∃ B' : Matrix α β ℂ,
      (Matrix.fromBlocks A B (0 : Matrix β α ℂ) D) ^ n =
        Matrix.fromBlocks (A ^ n) B' (0 : Matrix β α ℂ) (D ^ n) := by
  intro n
  induction n with
  | zero =>
    refine ⟨0, ?_⟩
    simp [Matrix.fromBlocks_one]
  | succ n ih =>
    obtain ⟨B', hB'⟩ := ih
    refine ⟨A ^ n * B + B' * D, ?_⟩
    rw [pow_succ, hB', Matrix.fromBlocks_multiply]
    simp [pow_succ]

lemma matrix_trace_pow_eq_sum_roots_charpoly :
    ∀ {D : ℕ} (B : Matrix (Fin D) (Fin D) ℂ) (n : ℕ), 1 ≤ n →
      Matrix.trace (B ^ n) = ((Matrix.charpoly B).roots.map (· ^ n)).sum := by
  intro D
  induction D with
  | zero =>
    intro B n _
    simp
  | succ D ih =>
    intro B n hn
    have : Nontrivial (Fin (D + 1) → ℂ) := inferInstance
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Matrix.toLin' B)
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have hv_ne : v ≠ 0 := hv.2
    have hv_eq : B.mulVec v = μ • v := by
      have h := hv.apply_eq_smul
      simpa [Matrix.toLin'_apply] using h
    -- Extend {v} to a basis of Fin (D + 1) → ℂ with b 0 = v
    have hli_s : LinearIndepOn ℂ id ({v} : Set (Fin (D + 1) → ℂ)) := by
      rw [linearIndepOn_iff']
      intro s g hsub hg i hi
      have hi_eq : i = v := Set.mem_singleton_iff.mp (hsub hi)
      subst hi_eq
      have hsum : ∑ x ∈ s, g x • id x = g i • id i := by
        rw [Finset.sum_eq_single i]
        · intro x hx hne; exact (hne (Set.mem_singleton_iff.mp (hsub hx))).elim
        · intro hnot; exact (hnot hi).elim
      rw [hsum] at hg
      dsimp only [id] at hg
      exact (smul_eq_zero.mp hg).resolve_right hv_ne
    let t := hli_s.extend (Set.subset_univ ({v} : Set (Fin (D + 1) → ℂ)))
    let b_t : Module.Basis t ℂ (Fin (D + 1) → ℂ) := Module.Basis.extend hli_s
    have hcard : Fintype.card t = D + 1 := by
      have hfin := Module.finrank_eq_card_basis b_t
      rw [Module.finrank_fin_fun] at hfin
      exact hfin.symm
    have hv_mem_t : v ∈ t := hli_s.subset_extend (Set.subset_univ _) (Set.mem_singleton v)
    let e0 : t ≃ Fin (D + 1) := Fintype.equivFinOfCardEq hcard
    let perm : Equiv.Perm (Fin (D + 1)) := Equiv.swap (e0 ⟨v, hv_mem_t⟩) 0
    let e : Fin (D + 1) ≃ t := (e0.trans perm).symm
    let b : Module.Basis (Fin (D + 1)) ℂ (Fin (D + 1) → ℂ) := b_t.reindex e.symm
    have hb0 : b 0 = v := by
      simp only [b, Module.Basis.reindex_apply, Equiv.symm_symm]
      have he0 : e 0 = ⟨v, hv_mem_t⟩ := by
        dsimp only [e, perm]
        rw [Equiv.symm_apply_eq]
        simp
      rw [he0]
      exact Module.Basis.extend_apply_self hli_s ⟨v, hv_mem_t⟩
    set M : Matrix (Fin (D + 1)) (Fin (D + 1)) ℂ := LinearMap.toMatrix b b (Matrix.toLin' B)
    let bstd := Pi.basisFun ℂ (Fin (D + 1))
    have hP_unit : IsUnit (bstd.toMatrix b).det := by
      have hinv : b.toMatrix bstd * bstd.toMatrix b = 1 := Module.Basis.toMatrix_mul_toMatrix_flip b bstd
      exact isUnit_iff_exists_inv'.mpr ⟨(b.toMatrix bstd).det, by rw [← Matrix.det_mul, hinv, Matrix.det_one]⟩
    have hP_mul : bstd.toMatrix b * M = B * bstd.toMatrix b := by
      have htoB : LinearMap.toMatrix bstd bstd (Matrix.toLin' B) = B := by
        ext i j
        simp [bstd, Matrix.toLin'_apply, Matrix.mulVec_single]
      have hcomp : LinearMap.toMatrix b bstd (LinearMap.id.comp (Matrix.toLin' B)) =
          LinearMap.toMatrix b bstd ((Matrix.toLin' B).comp LinearMap.id) := rfl
      rw [LinearMap.toMatrix_comp b b bstd, LinearMap.toMatrix_comp b bstd bstd, htoB] at hcomp
      simpa [M, Module.Basis.toMatrix_eq_toMatrix_constr] using hcomp
    have hM_sim : M = (bstd.toMatrix b)⁻¹ * B * (bstd.toMatrix b) := by
      have hP_left : (bstd.toMatrix b)⁻¹ * bstd.toMatrix b = 1 := Matrix.nonsing_inv_mul _ hP_unit
      calc
        M = 1 * M := (one_mul M).symm
        _ = (bstd.toMatrix b)⁻¹ * (bstd.toMatrix b * M) := by rw [← mul_assoc, hP_left]
        _ = (bstd.toMatrix b)⁻¹ * B * bstd.toMatrix b := by rw [hP_mul, mul_assoc]
    have hchar_eq : M.charpoly = B.charpoly := by
      rw [hM_sim, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hP_unit,
        Matrix.one_mul]
    have hpow_sim : ∀ m : ℕ, M ^ m = (bstd.toMatrix b)⁻¹ * B ^ m * (bstd.toMatrix b) := by
      intro m
      induction m with
      | zero => simp [Matrix.nonsing_inv_mul _ hP_unit]
      | succ k ihk =>
        rw [pow_succ, pow_succ, ihk, hM_sim]
        have hmul1 : bstd.toMatrix b * (bstd.toMatrix b)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hP_unit
        calc
          (bstd.toMatrix b)⁻¹ * B ^ k * bstd.toMatrix b * ((bstd.toMatrix b)⁻¹ * B * bstd.toMatrix b)
              = (bstd.toMatrix b)⁻¹ * B ^ k * (bstd.toMatrix b * (bstd.toMatrix b)⁻¹) * B * bstd.toMatrix b := by
                simp only [Matrix.mul_assoc]
          _ = (bstd.toMatrix b)⁻¹ * (B ^ k * B) * bstd.toMatrix b := by
                rw [hmul1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have htr_eq : Matrix.trace (M ^ n) = Matrix.trace (B ^ n) := by
      rw [hpow_sim n, Matrix.trace_mul_cycle, Matrix.mul_nonsing_inv _ hP_unit, Matrix.one_mul]
    have hM_col0 : ∀ i : Fin (D + 1), M i 0 = if i = 0 then μ else 0 := by
      intro i
      have h1 : M i 0 = b.repr (Matrix.toLin' B (b 0)) i := by
        simp [M, LinearMap.toMatrix_apply]
      rw [h1, hb0, Matrix.toLin'_apply, hv_eq, map_smul, Finsupp.smul_apply, smul_eq_mul, ← hb0,
        b.repr_self]
      by_cases hi : i = 0
      · subst hi; simp
      · simp [hi]
    let eqv : Fin (D + 1) ≃ Unit ⊕ Fin D :=
      { toFun := Fin.cases (Sum.inl ()) Sum.inr
        invFun := Sum.elim (fun _ => 0) Fin.succ
        left_inv := fun i => Fin.cases rfl (fun _ => rfl) i
        right_inv := fun x => by rcases x with ⟨⟩ | i <;> rfl }
    let U1 : Matrix Unit Unit ℂ := fun _ _ => μ
    let M' : Matrix (Unit ⊕ Fin D) (Unit ⊕ Fin D) ℂ := M.reindex eqv eqv
    let B' : Matrix (Fin D) (Fin D) ℂ := fun i j => M i.succ j.succ
    let row0 : Matrix Unit (Fin D) ℂ := fun _ j => M 0 j.succ
    have hM'_eq : M' = Matrix.fromBlocks U1 row0 (0 : Matrix (Fin D) Unit ℂ) B' := by
      ext x y
      rcases x with ⟨⟩ | i <;> rcases y with ⟨⟩ | j
      · have h0 : eqv.symm (Sum.inl ()) = 0 := by simp [eqv]
        simp [M', U1, Matrix.reindex_apply, Matrix.fromBlocks, h0, hM_col0]
      · have h0 : eqv.symm (Sum.inl ()) = 0 := by simp [eqv]
        have hj : eqv.symm (Sum.inr j) = j.succ := by simp [eqv]
        simp [M', row0, Matrix.reindex_apply, Matrix.fromBlocks, h0, hj]
      · have hi : eqv.symm (Sum.inr i) = i.succ := by simp [eqv]
        have h0 : eqv.symm (Sum.inl ()) = 0 := by simp [eqv]
        simp [M', Matrix.reindex_apply, Matrix.fromBlocks, hi, h0, hM_col0, Fin.succ_ne_zero]
      · have hi : eqv.symm (Sum.inr i) = i.succ := by simp [eqv]
        have hj : eqv.symm (Sum.inr j) = j.succ := by simp [eqv]
        simp [M', B', Matrix.reindex_apply, Matrix.fromBlocks, hi, hj]
    have hchar_M' : M.charpoly = (Polynomial.X - Polynomial.C μ) * B'.charpoly := by
      have hre : M'.charpoly = M.charpoly := Matrix.charpoly_reindex eqv M
      rw [← hre, hM'_eq, Matrix.charpoly_fromBlocks_zero₂₁]
      congr 1
      unfold Matrix.charpoly Matrix.charmatrix
      simp [U1, Matrix.det_unique]
      rfl
    have hpow_M' : M' ^ n = (M ^ n).reindex eqv eqv := by
      simpa [M'] using ((Matrix.reindexAlgEquiv ℂ ℂ eqv).map_pow M n).symm
    obtain ⟨R', hR'⟩ := fromBlocks_pow_upper U1 row0 B' n
    have htr_M' : Matrix.trace (M ^ n) = μ ^ n + Matrix.trace (B' ^ n) := by
      have h1 : Matrix.trace (M' ^ n) = Matrix.trace (M ^ n) := by
        rw [hpow_M']
        unfold Matrix.trace Matrix.diag
        simpa [Matrix.reindex_apply] using Equiv.sum_comp eqv.symm (fun i => (M ^ n) i i)
      have htr_blk : Matrix.trace (Matrix.fromBlocks (U1 ^ n) R' (0 : Matrix (Fin D) Unit ℂ) (B' ^ n)) =
          Matrix.trace (U1 ^ n) + Matrix.trace (B' ^ n) := by
        simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]
      rw [← h1, hM'_eq, hR', htr_blk]
      congr 1
      have hpow_unit : ∀ k : ℕ, (U1 ^ k) () () = μ ^ k := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk => rw [pow_succ, Matrix.mul_apply]; simp [U1, ihk, pow_succ]
      simp [Matrix.trace, hpow_unit]
    -- Combine with IH on B'
    rw [← htr_eq, htr_M', ih B' n hn, ← hchar_eq, hchar_M']
    have hne_fac : (Polynomial.X - Polynomial.C μ) * B'.charpoly ≠ 0 :=
      mul_ne_zero (Polynomial.X_sub_C_ne_zero μ) B'.charpoly_monic.ne_zero
    rw [Polynomial.roots_mul hne_fac, Polynomial.roots_X_sub_C, Multiset.map_add,
      Multiset.sum_add, Multiset.map_singleton, Multiset.sum_singleton]

lemma trace_pow_eq_powerTrace {D k : ℕ} {A : Matrix (Fin D) (Fin D) ℝ} {Λ : Fin k → ℂ}
    (hspec : HasNonzeroSpectrum A Λ) {n : ℕ} (hn : 1 ≤ n) :
    ((Matrix.trace (A ^ n) : ℝ) : ℂ) = powerTrace Λ n := by
  have hmap_pow : (A ^ n).map Complex.ofReal = (A.map Complex.ofReal) ^ n := by
    change (A ^ n).map Complex.ofRealHom = (A.map Complex.ofRealHom) ^ n
    exact (RingHom.mapMatrix Complex.ofRealHom).map_pow A n
  have htr_map : ((Matrix.trace (A ^ n) : ℝ) : ℂ) = Matrix.trace ((A.map Complex.ofReal) ^ n) := by
    rw [← hmap_pow]
    simp [Matrix.trace, Matrix.diag]
  rw [htr_map, matrix_trace_pow_eq_sum_roots_charpoly _ n hn, hspec.2.2]
  have hne : Polynomial.X ^ (D - k) * pPoly Λ ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) ?_
    unfold pPoly
    exact Finset.prod_ne_zero_iff.mpr fun j _ => Polynomial.X_sub_C_ne_zero (Λ j)
  rw [Polynomial.roots_mul hne, Polynomial.roots_X_pow, Multiset.map_add, Multiset.sum_add]
  have hzero_sum : (Multiset.map (fun x : ℂ => x ^ n) ((D - k) • {(0 : ℂ)})).sum = 0 := by
    rw [Multiset.map_nsmul, Multiset.map_singleton, zero_pow (by omega : n ≠ 0),
      Multiset.sum_nsmul, Multiset.sum_singleton, smul_zero]
  rw [hzero_sum, zero_add]
  -- Roots of pPoly Λ = Finset.univ.val.map Λ
  have hroots_p : (pPoly Λ).roots = Finset.univ.val.map Λ := by
    unfold pPoly
    have hprod_roots : ∀ s : Finset (Fin k),
        (∏ j ∈ s, (Polynomial.X - Polynomial.C (Λ j))).roots = s.val.map Λ := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha,
          Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
            (Finset.prod_ne_zero_iff.mpr fun j _ => Polynomial.X_sub_C_ne_zero _)),
          Polynomial.roots_X_sub_C, ih]
        simp [Finset.insert_val_of_notMem ha]
    exact hprod_roots Finset.univ
  rw [hroots_p, Multiset.map_map]
  rfl

/-! ### Part 3: Section 1 trace-floor positivity (`section_1_trace_floor_pos_proved`) -/

lemma traceFloor_le_of_pos {k : ℕ} {Λ : Fin k → ℂ}
    (_hBH_tr : SatisfiesTrace Λ) (hlam_pos : 0 < perronRoot Λ)
    {n : ℕ} (hn : 2 ≤ n) (hpos : 0 < (powerTrace Λ n).re) :
    traceFloor Λ ≤ (powerTrace Λ n).re / (perronRoot Λ) ^ n := by
  unfold traceFloor
  refine csInf_le ?_ ⟨n, hn, hpos, rfl⟩
  refine ⟨0, ?_⟩
  rintro x ⟨m, _, hmpos, rfl⟩
  exact div_nonneg hmpos.le (pow_nonneg hlam_pos.le m)

theorem section_1_trace_floor_pos_proved (R : Subring ℝ) {k : ℕ} (Λ : Fin k → ℂ)
    (hk : 2 ≤ k) (hBH : SatisfiesBH R Λ) :
    0 < spectralGap Λ ∧ spectralGap Λ < 1 ∧ 0 < traceFloor Λ := by
  obtain ⟨h_nz, ⟨i₀, lam₁, hlam₁_pos, hΛi₀, hdom⟩, _, hTr⟩ := hBH
  have hpr : perronRoot Λ = lam₁ := perronRoot_eq_of_perron hlam₁_pos hΛi₀ hdom
  obtain ⟨hρ_pos, hρ_lt, hρ_le, _⟩ := secondaryRadius_spec hk h_nz hlam₁_pos hΛi₀ hdom
  set ρ := secondaryRadius Λ
  set τ := ρ / lam₁
  have hτ_pos : 0 < τ := div_pos hρ_pos hlam₁_pos
  have hτ_lt1 : τ < 1 := (div_lt_one hlam₁_pos).mpr (hpr ▸ hρ_lt)
  have hG_eq : spectralGap Λ = 1 - τ := by unfold spectralGap; rw [hpr]
  have hG_pos : 0 < spectralGap Λ := by rw [hG_eq]; linarith
  have hG_lt1 : spectralGap Λ < 1 := by rw [hG_eq]; linarith
  refine ⟨hG_pos, hG_lt1, ?_⟩
  -- For large n ≥ N₀, s_n / lam₁^n ≥ 1/2 > 0
  have htail_ge : ∀ n : ℕ, 1 ≤ n →
      1 - ((k : ℝ) - 1) * τ ^ n ≤ (powerTrace Λ n).re / lam₁ ^ n := by
    intro n hn
    have hsplit : powerTrace Λ n = (lam₁ : ℂ) ^ n + ∑ j ∈ Finset.univ.erase i₀, (Λ j) ^ n := by
      unfold powerTrace
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hΛi₀]
    have hre : (powerTrace Λ n).re = lam₁ ^ n + (∑ j ∈ Finset.univ.erase i₀, (Λ j) ^ n).re := by
      have := congrArg Complex.re hsplit
      simp only [Complex.add_re, ← Complex.ofReal_pow, Complex.ofReal_re] at this
      exact this
    have hsum_abs : |(∑ j ∈ Finset.univ.erase i₀, (Λ j) ^ n).re| ≤ ((k : ℝ) - 1) * ρ ^ n := by
      calc
        |(∑ j ∈ Finset.univ.erase i₀, (Λ j) ^ n).re|
            ≤ ‖∑ j ∈ Finset.univ.erase i₀, (Λ j) ^ n‖ := Complex.abs_re_le_norm _
        _ ≤ ∑ j ∈ Finset.univ.erase i₀, ‖(Λ j) ^ n‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.univ.erase i₀, ρ ^ n := by
              refine Finset.sum_le_sum fun j hj => ?_
              rw [norm_pow]
              exact pow_le_pow_left₀ (norm_nonneg _) (hρ_le j (Finset.ne_of_mem_erase hj)) n
        _ = ((k - 1 : ℕ) : ℝ) * ρ ^ n := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ((k : ℝ) - 1) * ρ ^ n := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hge : lam₁ ^ n - ((k : ℝ) - 1) * ρ ^ n ≤ (powerTrace Λ n).re := by
      linarith [(abs_le.mp hsum_abs).1]
    rw [le_div_iff₀ (pow_pos hlam₁_pos n)]
    have hmul : (1 - ((k : ℝ) - 1) * τ ^ n) * lam₁ ^ n = lam₁ ^ n - ((k : ℝ) - 1) * ρ ^ n := by
      dsimp only [τ]; rw [div_pow]; field_simp
    linarith
  -- Choose N₀ ≥ 2 so ((k - 1) : ℝ) * τ ^ N₀ ≤ 1 / 2
  have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  obtain ⟨N₁, hN₁⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (2 * ((k : ℝ) - 1)) by positivity) hτ_lt1
  set N₀ : ℕ := max 2 N₁
  have hge_half : ∀ n : ℕ, N₀ ≤ n → (1 / 2 : ℝ) ≤ (powerTrace Λ n).re / lam₁ ^ n := by
    intro n hn
    have hpow_le : τ ^ n ≤ τ ^ N₁ := pow_le_pow_of_le_one hτ_pos.le hτ_lt1.le (le_trans (le_max_right _ _) hn)
    have hmul_le : ((k : ℝ) - 1) * τ ^ n ≤ 1 / 2 := by
      have h1 : ((k : ℝ) - 1) * τ ^ N₁ < 1 / 2 := by
        have := mul_lt_mul_of_pos_left hN₁ hkm1_pos
        have hsimp : ((k : ℝ) - 1) * (1 / (2 * ((k : ℝ) - 1))) = 1 / 2 := by field_simp
        linarith
      have h2 := mul_le_mul_of_nonneg_left hpow_le hkm1_pos.le
      linarith
    linarith [htail_ge n (by omega)]
  -- Set S_+ is nonempty (n = N₀ is in S_+)
  set S_plus : Set ℝ := { x : ℝ | ∃ n : ℕ, 2 ≤ n ∧ 0 < (powerTrace Λ n).re ∧
    x = (powerTrace Λ n).re / (perronRoot Λ) ^ n }
  have hN₀_pos : 0 < (powerTrace Λ N₀).re := by
    have h := hge_half N₀ le_rfl
    have hpos_div : 0 < (powerTrace Λ N₀).re / lam₁ ^ N₀ := by linarith
    by_contra hle
    push Not at hle
    have := div_nonpos_of_nonpos_of_nonneg hle (pow_nonneg hlam₁_pos.le N₀)
    linarith
  have hS_ne : S_plus.Nonempty := ⟨_, N₀, le_max_left 2 N₁, hN₀_pos, rfl⟩
  -- Finite positive minimum over 2 ≤ n < N₀ with s_n > 0
  let finSet : Finset ℕ := (Finset.range N₀).filter (fun n => 2 ≤ n ∧ 0 < (powerTrace Λ n).re)
  let vals : Finset ℝ := insert (1 / 2 : ℝ) (finSet.image fun n => (powerTrace Λ n).re / lam₁ ^ n)
  have hvals_ne : vals.Nonempty := Finset.insert_nonempty _ _
  set m_min : ℝ := vals.inf' hvals_ne id
  have hm_pos : 0 < m_min := by
    rw [Finset.lt_inf'_iff]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx_img
    · norm_num
    · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx_img
      rw [Finset.mem_filter] at hn
      exact div_pos hn.2.2 (pow_pos hlam₁_pos n)
  have hlb : ∀ x ∈ S_plus, m_min ≤ x := by
    rintro x ⟨n, hn2, hnpos, rfl⟩
    rw [hpr]
    by_cases hlt : n < N₀
    · have hmem : (powerTrace Λ n).re / lam₁ ^ n ∈ vals :=
        Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hn2, hnpos⟩, rfl⟩)
      exact Finset.inf'_le id hmem
    · have hhalf : m_min ≤ (1 / 2 : ℝ) := Finset.inf'_le id (Finset.mem_insert_self _ _)
      exact le_trans hhalf (hge_half n (by omega))
  exact lt_of_lt_of_le hm_pos (le_csInf hS_ne hlb)

/-! ### Part 4: JLL inequality and witness family (`jll_inequality_and_witness_proved`) -/

theorem jll_inequality_and_witness_proved :
    (∀ {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ),
      (∀ i j, 0 ≤ A i j) → (Matrix.trace A) ^ 2 ≤ (D : ℝ) * Matrix.trace (A ^ 2)) ∧
    (∀ (R : Subring ℝ), R ≠ ⊥ → ∀ k : ℕ, 3 ≤ k → ∀ ε : ℝ, 0 < ε → ε < 1 / 4 →
      ∃ Λ : Fin k → ℂ,
        SatisfiesBH R Λ ∧
        (1 / 4 : ℝ) ≤ spectralGap Λ ∧
        0 < traceFloor Λ ∧ traceFloor Λ ≤ 2 * ε ∧
        ∀ (D : ℕ) (A : Matrix (Fin D) (Fin D) ℝ),
          (∀ i j, 0 ≤ A i j) → HasNonzeroSpectrum A Λ →
          (traceFloor Λ)⁻¹ ≤ (D : ℝ)) := by
  have hJLL : ∀ {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ),
      (∀ i j, 0 ≤ A i j) → (Matrix.trace A) ^ 2 ≤ (D : ℝ) * Matrix.trace (A ^ 2) := by
    intro D A hA
    have hdiag_le : ∑ i : Fin D, (A i i) ^ 2 ≤ Matrix.trace (A ^ 2) := by
      simp only [Matrix.trace, Matrix.diag, sq, Matrix.mul_apply]
      refine Finset.sum_le_sum fun i _ => ?_
      exact Finset.single_le_sum (fun j _ => mul_nonneg (hA i j) (hA j i)) (Finset.mem_univ i)
    have hcs : (∑ i : Fin D, A i i) ^ 2 ≤ (D : ℝ) * ∑ i : Fin D, (A i i) ^ 2 := by
      have hsq : 0 ≤ ∑ i : Fin D, ∑ j : Fin D, (A i i - A j j) ^ 2 :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
      have hexp : ∑ i : Fin D, ∑ j : Fin D, (A i i - A j j) ^ 2 =
          2 * ((D : ℝ) * ∑ i : Fin D, (A i i) ^ 2) - 2 * (∑ i : Fin D, A i i) ^ 2 := by
        have h1 : ∀ i j : Fin D, (A i i - A j j) ^ 2 = (A i i) ^ 2 + (A j j) ^ 2 - 2 * (A i i * A j j) :=
          fun i j => by ring
        simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
        ring
      linarith
    have hD_nn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
    exact le_trans hcs (mul_le_mul_of_nonneg_left hdiag_le hD_nn)
  refine ⟨hJLL, ?_⟩
  intro R hR k hk ε hε0 hε1
  -- Pick c ∈ R_+ ∩ ((1 - 3ε/2)/2, (1 - ε)/2) and δ ∈ R_+ ∩ (0, min (1/4) (√(ε / (2k))))
  obtain ⟨c, ⟨hcR, hc_pos⟩, hc_lo, hc_hi⟩ :=
    rpos_dense_local R hR ((1 - 3 * ε / 2) / 2) ((1 - ε) / 2) (by linarith) (by linarith)
  set δ_hi : ℝ := min (1 / 4) (Real.sqrt (ε / (2 * (k : ℝ))))
  have hδ_hi_pos : 0 < δ_hi := lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
  obtain ⟨δ, ⟨hδR, hδ_pos⟩, _, hδ_lt⟩ :=
    rpos_dense_local R hR (δ_hi / 2) δ_hi (by linarith) (by linarith)
  have hδ_lt_quarter : δ < 1 / 4 := lt_of_lt_of_le hδ_lt (min_le_left _ _)
  have hδ_sq_lt : δ ^ 2 < ε / (2 * (k : ℝ)) := by
    have h1 : δ < Real.sqrt (ε / (2 * (k : ℝ))) := lt_of_lt_of_le hδ_lt (min_le_right _ _)
    have hsq : δ ^ 2 < (Real.sqrt (ε / (2 * (k : ℝ)))) ^ 2 := pow_lt_pow_left₀ h1 hδ_pos.le (by norm_num)
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have hsc_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc_pos
  have hc_lt_half : c < 1 / 2 := by linarith
  have hsc_lt : Real.sqrt c < 3 / 4 := by
    have hsq : (Real.sqrt c) ^ 2 < (3 / 4 : ℝ) ^ 2 := by rw [Real.sq_sqrt hc_pos.le]; linarith
    nlinarith
  -- Define Λ = (1, i√c, -i√c, δ, ..., δ)
  let Λ : Fin k → ℂ := fun j =>
    if j.val = 0 then 1
    else if j.val = 1 then Complex.I * (Real.sqrt c : ℂ)
    else if j.val = 2 then -(Complex.I * (Real.sqrt c : ℂ))
    else (δ : ℂ)
  have h0 : (⟨0, by omega⟩ : Fin k).val = 0 := rfl
  have h1 : (⟨1, by omega⟩ : Fin k).val = 1 := rfl
  have h2 : (⟨2, by omega⟩ : Fin k).val = 2 := rfl
  -- (1) Nonzero entries
  have h_nz : ∀ j : Fin k, Λ j ≠ 0 := by
    intro j
    dsimp only [Λ]
    split_ifs
    · exact one_ne_zero
    · exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hsc_pos.ne')
    · exact neg_ne_zero.mpr (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hsc_pos.ne'))
    · exact Complex.ofReal_ne_zero.mpr hδ_pos.ne'
  -- (2) Perron condition with i₀ = 0, r = 1
  have hPerron : SatisfiesPerron Λ := by
    refine ⟨⟨0, by omega⟩, 1, by norm_num, ?_, ?_⟩
    · simp [Λ]
    · intro j hj
      have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
      dsimp only [Λ]
      simp only [hj0, ↓reduceIte]
      split_ifs
      · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hsc_pos.le]
        linarith
      · rw [norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hsc_pos.le]
        linarith
      · rw [Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]; linarith
  have hpr : perronRoot Λ = 1 :=
    perronRoot_eq_of_perron (i₀ := ⟨0, by omega⟩) (by norm_num) (by simp [Λ]) (by
      intro j hj
      have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
      dsimp only [Λ]; simp only [hj0, ↓reduceIte]
      split_ifs
      · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hsc_pos.le]; linarith
      · rw [norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hsc_pos.le]; linarith
      · rw [Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]; linarith)
  -- (3) Coefficients condition: pPoly Λ = (X - 1) * (X^2 + c) * (X - δ)^(k - 3)
  have hCoeffs : SatisfiesCoeffs R Λ := by
    -- Build the matching real polynomial pR ∈ R[X]
    set pR : Polynomial ℝ := (Polynomial.X - 1) * (Polynomial.X ^ 2 + Polynomial.C c) *
      (Polynomial.X - Polynomial.C δ) ^ (k - 3)
    have hpR_in_R : ∀ m : ℕ, pR.coeff m ∈ R := by
      have hmem_mul : ∀ f g : Polynomial ℝ,
          (∀ m, f.coeff m ∈ R) → (∀ m, g.coeff m ∈ R) → ∀ m, (f * g).coeff m ∈ R := by
        intro f g hf hg m
        rw [Polynomial.coeff_mul]
        exact R.sum_mem fun p _ => R.mul_mem (hf p.1) (hg p.2)
      have hmem_pow : ∀ (f : Polynomial ℝ) (n : ℕ),
          (∀ m, f.coeff m ∈ R) → ∀ m, (f ^ n).coeff m ∈ R := by
        intro f n hf
        induction n with
        | zero => intro m; rcases m with _ | m <;> simp [Polynomial.coeff_one, R.one_mem, R.zero_mem]
        | succ n ihn => rw [pow_succ]; exact hmem_mul _ _ ihn hf
      have h1 : ∀ m, (Polynomial.X - 1 : Polynomial ℝ).coeff m ∈ R := by
        intro m; rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_one]
        split_ifs <;> first | exact R.sub_mem R.one_mem R.zero_mem | exact R.sub_mem R.zero_mem R.one_mem | exact R.sub_mem R.zero_mem R.zero_mem | exact R.sub_mem R.one_mem R.one_mem
      have h2 : ∀ m, (Polynomial.X ^ 2 + Polynomial.C c : Polynomial ℝ).coeff m ∈ R := by
        intro m; rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C]
        split_ifs <;> first | exact R.add_mem R.one_mem hcR | exact R.add_mem R.one_mem R.zero_mem | exact R.add_mem R.zero_mem hcR | exact R.add_mem R.zero_mem R.zero_mem
      have h3 : ∀ m, (Polynomial.X - Polynomial.C δ : Polynomial ℝ).coeff m ∈ R := by
        intro m; rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
        split_ifs <;> first | exact R.sub_mem R.one_mem hδR | exact R.sub_mem R.one_mem R.zero_mem | exact R.sub_mem R.zero_mem hδR | exact R.sub_mem R.zero_mem R.zero_mem
      exact hmem_mul _ _ (hmem_mul _ _ h1 h2) (hmem_pow _ _ h3)
    have hp_eq : pPoly Λ = pR.map Complex.ofRealHom := by
      unfold pPoly
      -- Factor out indices 0, 1, 2 from Finset.univ
      set j0 : Fin k := ⟨0, by omega⟩
      set j1 : Fin k := ⟨1, by omega⟩
      set j2 : Fin k := ⟨2, by omega⟩
      have h01 : j1 ≠ j0 := by intro h; have := congrArg Fin.val h; omega
      have h02 : j2 ≠ j0 := by intro h; have := congrArg Fin.val h; omega
      have h12 : j2 ≠ j1 := by intro h; have := congrArg Fin.val h; omega
      have hs1 := (Finset.mul_prod_erase Finset.univ (fun j : Fin k => Polynomial.X - Polynomial.C (Λ j)) (Finset.mem_univ j0)).symm
      have hs2 := (Finset.mul_prod_erase (Finset.univ.erase j0) (fun j : Fin k => Polynomial.X - Polynomial.C (Λ j))
        (Finset.mem_erase.mpr ⟨h01, Finset.mem_univ j1⟩)).symm
      have hs3 := (Finset.mul_prod_erase ((Finset.univ.erase j0).erase j1) (fun j : Fin k => Polynomial.X - Polynomial.C (Λ j))
        (Finset.mem_erase.mpr ⟨h12, Finset.mem_erase.mpr ⟨h02, Finset.mem_univ j2⟩⟩)).symm
      rw [hs1, hs2, hs3]
      have hrest :
          ∏ j ∈ ((Finset.univ.erase j0).erase j1).erase j2, (Polynomial.X - Polynomial.C (Λ j)) =
            (Polynomial.X - Polynomial.C (δ : ℂ)) ^ (k - 3) := by
        have hcongr :
            ∏ j ∈ ((Finset.univ.erase j0).erase j1).erase j2, (Polynomial.X - Polynomial.C (Λ j)) =
              ∏ _j ∈ ((Finset.univ.erase j0).erase j1).erase j2, (Polynomial.X - Polynomial.C (δ : ℂ)) := by
          refine Finset.prod_congr rfl fun j hj => ?_
          rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase] at hj
          have hj0' : j.val ≠ 0 := fun h => hj.2.2.1 (Fin.ext h)
          have hj1' : j.val ≠ 1 := fun h => hj.2.1 (Fin.ext h)
          have hj2' : j.val ≠ 2 := fun h => hj.1 (Fin.ext h)
          simp [Λ, hj0', hj1', hj2']
        rw [hcongr, Finset.prod_const]
        congr 1
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h12, Finset.mem_erase.mpr ⟨h02, Finset.mem_univ j2⟩⟩),
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h01, Finset.mem_univ j1⟩),
          Finset.card_erase_of_mem (Finset.mem_univ j0), Finset.card_univ, Fintype.card_fin]
        omega
      rw [hrest]
      have hfac0 : Polynomial.X - Polynomial.C (Λ j0) = Polynomial.X - 1 := by simp [Λ, j0]
      have hfac12 : (Polynomial.X - Polynomial.C (Λ j1)) * (Polynomial.X - Polynomial.C (Λ j2)) =
          Polynomial.X ^ 2 + Polynomial.C (c : ℂ) := by
        have hΛ1 : Λ j1 = Complex.I * (Real.sqrt c : ℂ) := by simp [Λ, j1]
        have hΛ2 : Λ j2 = -(Complex.I * (Real.sqrt c : ℂ)) := by simp [Λ, j2]
        rw [hΛ1, hΛ2]
        have hsq : (Complex.I * (Real.sqrt c : ℂ)) ^ 2 = -(c : ℂ) := by
          rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt hc_pos.le]; ring
        calc
          (Polynomial.X - Polynomial.C (Complex.I * ↑√c)) * (Polynomial.X - Polynomial.C (-(Complex.I * ↑√c)))
              = Polynomial.X ^ 2 - Polynomial.C ((Complex.I * (Real.sqrt c : ℂ)) ^ 2) := by
                rw [map_neg, map_pow]; ring
          _ = Polynomial.X ^ 2 + Polynomial.C (c : ℂ) := by rw [hsq, map_neg]; ring
      rw [hfac0]
      calc
        (Polynomial.X - 1) *
            ((Polynomial.X - Polynomial.C (Λ j1)) *
              ((Polynomial.X - Polynomial.C (Λ j2)) * (Polynomial.X - Polynomial.C (δ : ℂ)) ^ (k - 3)))
            = (Polynomial.X - 1) * ((Polynomial.X - Polynomial.C (Λ j1)) * (Polynomial.X - Polynomial.C (Λ j2))) *
                (Polynomial.X - Polynomial.C (δ : ℂ)) ^ (k - 3) := by ring
        _ = (Polynomial.X - 1) * (Polynomial.X ^ 2 + Polynomial.C (c : ℂ)) *
              (Polynomial.X - Polynomial.C (δ : ℂ)) ^ (k - 3) := by rw [hfac12]
        _ = pR.map Complex.ofRealHom := by
              simp [pR, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow]
    intro n
    refine ⟨pR.coeff n, hpR_in_R n, ?_⟩
    rw [hp_eq, Polynomial.coeff_map]; rfl
  -- (4) Exact power traces s_n(Λ)
  have htrace_eq : ∀ n : ℕ, 1 ≤ n →
      powerTrace Λ n = ((1 + (if Even n then 2 * (-c) ^ (n / 2) else 0) + ((k - 3 : ℕ) : ℝ) * δ ^ n : ℝ) : ℂ) := by
    intro n hn
    unfold powerTrace
    set j0 : Fin k := ⟨0, by omega⟩
    set j1 : Fin k := ⟨1, by omega⟩
    set j2 : Fin k := ⟨2, by omega⟩
    have h01 : j1 ≠ j0 := by intro h; have := congrArg Fin.val h; omega
    have h02 : j2 ≠ j0 := by intro h; have := congrArg Fin.val h; omega
    have h12 : j2 ≠ j1 := by intro h; have := congrArg Fin.val h; omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01, Finset.mem_univ j1⟩),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h12, Finset.mem_erase.mpr ⟨h02, Finset.mem_univ j2⟩⟩)]
    have hrest : ∑ j ∈ ((Finset.univ.erase j0).erase j1).erase j2, (Λ j) ^ n =
        (((k - 3 : ℕ) : ℝ) * δ ^ n : ℂ) := by
      have hcongr : ∑ j ∈ ((Finset.univ.erase j0).erase j1).erase j2, (Λ j) ^ n =
          ∑ _j ∈ ((Finset.univ.erase j0).erase j1).erase j2, (δ : ℂ) ^ n := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase] at hj
        have hj0' : j.val ≠ 0 := fun h => hj.2.2.1 (Fin.ext h)
        have hj1' : j.val ≠ 1 := fun h => hj.2.1 (Fin.ext h)
        have hj2' : j.val ≠ 2 := fun h => hj.1 (Fin.ext h)
        simp [Λ, hj0', hj1', hj2']
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      have hcard : (((Finset.univ.erase j0).erase j1).erase j2).card = k - 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h12, Finset.mem_erase.mpr ⟨h02, Finset.mem_univ j2⟩⟩),
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h01, Finset.mem_univ j1⟩),
          Finset.card_erase_of_mem (Finset.mem_univ j0), Finset.card_univ, Fintype.card_fin]
        omega
      rw [hcard]; push_cast; rfl
    have h0_pow : (Λ j0) ^ n = 1 := by simp [Λ, j0]
    have h12_pow : (Λ j1) ^ n + (Λ j2) ^ n =
        ((if Even n then 2 * (-c) ^ (n / 2) else 0 : ℝ) : ℂ) := by
      have hΛ1 : Λ j1 = Complex.I * (Real.sqrt c : ℂ) := by simp [Λ, j1]
      have hΛ2 : Λ j2 = -(Complex.I * (Real.sqrt c : ℂ)) := by simp [Λ, j2]
      rw [hΛ1, hΛ2]
      rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hev : Even (m + m) := ⟨m, rfl⟩
        have hdiv : (m + m) / 2 = m := by omega
        have hneg : (-(Complex.I * (Real.sqrt c : ℂ))) ^ (m + m) = (Complex.I * (Real.sqrt c : ℂ)) ^ (m + m) := by
          rw [show m + m = 2 * m by omega, pow_mul, neg_sq, ← pow_mul]
        have hsq : (Complex.I * (Real.sqrt c : ℂ)) ^ (m + m) = ((-c : ℝ) : ℂ) ^ m := by
          rw [show m + m = 2 * m by omega, pow_mul, mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
            Real.sq_sqrt hc_pos.le]
          simp
        simp only [hev, ↓reduceIte, hdiv, hneg, hsq]
        push_cast; ring
      · have hnot : ¬ Even (2 * m + 1) := by intro ⟨q, hq⟩; omega
        simp only [hnot, ↓reduceIte, neg_pow, Odd.neg_one_pow ⟨m, rfl⟩]
        simp
    rw [h0_pow, hrest]
    have hrearr : (1 : ℂ) + ((Λ j1) ^ n + ((Λ j2) ^ n + (((k - 3 : ℕ) : ℝ) * δ ^ n : ℂ))) =
        1 + ((Λ j1) ^ n + (Λ j2) ^ n) + (((k - 3 : ℕ) : ℝ) * δ ^ n : ℂ) := by ring
    rw [hrearr, h12_pow]
    push_cast; ring
  have htrace_pos : ∀ n : ℕ, 1 ≤ n →
      0 < 1 + (if Even n then 2 * (-c) ^ (n / 2) else 0) + ((k - 3 : ℕ) : ℝ) * δ ^ n := by
    intro n hn
    have hδt : 0 ≤ ((k - 3 : ℕ) : ℝ) * δ ^ n := by positivity
    by_cases hev : Even n
    · simp only [hev, ↓reduceIte]
      have hhalf : 1 ≤ n / 2 := by obtain ⟨m, hm⟩ := hev; omega
      rcases eq_or_lt_of_le hhalf with h1 | hgt
      · rw [← h1, pow_one]; linarith
      · have habs : |(-c) ^ (n / 2)| ≤ c ^ 2 := by
          rw [abs_pow, abs_neg, abs_of_pos hc_pos]
          exact pow_le_pow_of_le_one hc_pos.le (by linarith) (by omega)
        have hge := (abs_le.mp habs).1
        have hc2 : c ^ 2 < 1 / 4 := by nlinarith
        linarith
    · simp only [hev, ↓reduceIte, add_zero]; linarith
  have hTrace : SatisfiesTrace Λ := by
    refine ⟨?_, ?_⟩
    · intro n hn
      exact ⟨_, (htrace_pos n hn).le, htrace_eq n hn⟩
    · intro n m hn hm _
      exact ⟨_, htrace_pos (n * m) (Nat.mul_pos hn hm), htrace_eq (n * m) (Nat.mul_pos hn hm)⟩
  have hBH : SatisfiesBH R Λ := ⟨h_nz, hPerron, hCoeffs, hTrace⟩
  -- Spectral gap ≥ 1/4
  have hG_ge : (1 / 4 : ℝ) ≤ spectralGap Λ := by
    obtain ⟨_, _, _, ⟨jmax, hjmax_ne, hjmax_eq⟩⟩ :=
      secondaryRadius_spec (by omega : 2 ≤ k) h_nz (i₀ := ⟨0, by omega⟩) (r := 1) (by norm_num) (by simp [Λ]) (by
        intro j hj
        have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
        dsimp only [Λ]; simp only [hj0, ↓reduceIte]
        split_ifs
        · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hsc_pos.le]; linarith
        · rw [norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hsc_pos.le]; linarith
        · rw [Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]; linarith)
    have hρ_le_34 : secondaryRadius Λ ≤ 3 / 4 := by
      rw [← hjmax_eq]
      have hj0 : jmax.val ≠ 0 := fun h => hjmax_ne (Fin.ext h)
      dsimp only [Λ]; simp only [hj0, ↓reduceIte]
      split_ifs
      · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hsc_pos.le]; linarith
      · rw [norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hsc_pos.le]; linarith
      · rw [Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]; linarith
    unfold spectralGap; rw [hpr, div_one]; linarith
  -- Exact trace floor: traceFloor Λ = s_2 = (1 - 2c) + (k - 3) δ^2 ∈ (ε, 2ε]
  set s2 : ℝ := 1 - 2 * c + ((k - 3 : ℕ) : ℝ) * δ ^ 2
  have hs2_eq : (powerTrace Λ 2).re = s2 := by
    have h := congrArg Complex.re (htrace_eq 2 (by norm_num))
    simp only [Complex.ofReal_re, show Even 2 from ⟨1, rfl⟩, ↓reduceIte] at h
    norm_num at h
    dsimp only [s2]; linarith
  have hs2_pos : 0 < s2 := by
    have h := htrace_pos 2 (by norm_num)
    simp only [show Even 2 from ⟨1, rfl⟩, ↓reduceIte] at h
    norm_num at h
    dsimp only [s2]; linarith
  have hs2_le : s2 ≤ 2 * ε := by
    have hδ_term : ((k - 3 : ℕ) : ℝ) * δ ^ 2 ≤ ε / 2 := by
      have hk3 : ((k - 3 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : k - 3 ≤ k)
      have h1 : ((k - 3 : ℕ) : ℝ) * δ ^ 2 ≤ (k : ℝ) * (ε / (2 * (k : ℝ))) :=
        mul_le_mul hk3 hδ_sq_lt.le (by positivity) (by positivity)
      have h2 : (k : ℝ) * (ε / (2 * (k : ℝ))) = ε / 2 := by field_simp
      linarith
    dsimp only [s2]; linarith
  have hM_eq_s2 : traceFloor Λ = s2 := by
    refine le_antisymm ?_ ?_
    · have hle := traceFloor_le_of_pos hTrace (by rw [hpr]; norm_num) (n := 2) le_rfl (by rw [hs2_eq]; exact hs2_pos)
      rwa [hpr, one_pow, div_one, hs2_eq] at hle
    · unfold traceFloor
      refine le_csInf ⟨s2, 2, le_rfl, by rw [hs2_eq]; exact hs2_pos, by rw [hpr, one_pow, div_one, hs2_eq]⟩ ?_
      rintro x ⟨n, hn2, _, rfl⟩
      rw [hpr, one_pow, div_one]
      have hre := congrArg Complex.re (htrace_eq n (by omega))
      simp only [Complex.ofReal_re] at hre
      rw [hre]
      have hs2_lt_half : s2 < 1 / 2 := by linarith
      by_cases hev : Even n
      · simp only [hev, ↓reduceIte]
        have hhalf : 1 ≤ n / 2 := by obtain ⟨m, hm⟩ := hev; omega
        rcases eq_or_lt_of_le hhalf with h1 | hgt
        · have hn_eq : n = 2 := by obtain ⟨m, hm⟩ := hev; omega
          subst hn_eq; norm_num; dsimp only [s2]; linarith
        · have habs : |(-c) ^ (n / 2)| ≤ c ^ 2 := by
            rw [abs_pow, abs_neg, abs_of_pos hc_pos]
            exact pow_le_pow_of_le_one hc_pos.le (by linarith) (by omega)
          have hge := (abs_le.mp habs).1
          have hc2 : c ^ 2 < 1 / 4 := by nlinarith
          have hδ_nn : 0 ≤ ((k - 3 : ℕ) : ℝ) * δ ^ n := by positivity
          linarith
      · simp only [hev, ↓reduceIte, add_zero]
        have hδ_nn : 0 ≤ ((k - 3 : ℕ) : ℝ) * δ ^ n := by positivity
        linarith
  refine ⟨Λ, hBH, hG_ge, by rw [hM_eq_s2]; exact hs2_pos, by rw [hM_eq_s2]; exact hs2_le, ?_⟩
  -- JLL lower bound for any nonnegative realization A of Λ
  intro D A hA hspec
  have htr1 : Matrix.trace A = (powerTrace Λ 1).re := by
    have h := congrArg Complex.re (trace_pow_eq_powerTrace hspec (n := 1) le_rfl)
    simpa [pow_one] using h
  have htr2 : Matrix.trace (A ^ 2) = (powerTrace Λ 2).re := by
    have h := congrArg Complex.re (trace_pow_eq_powerTrace hspec (n := 2) (by norm_num))
    simpa using h
  have hs1_ge1 : (1 : ℝ) ≤ Matrix.trace A := by
    rw [htr1]
    have h := congrArg Complex.re (htrace_eq 1 le_rfl)
    simp only [Complex.ofReal_re, show ¬ Even 1 by decide, ↓reduceIte, add_zero, pow_one] at h
    have hδ_nn : 0 ≤ ((k - 3 : ℕ) : ℝ) * δ := by positivity
    linarith
  have hsq : (1 : ℝ) ≤ (Matrix.trace A) ^ 2 := by nlinarith
  have hjll := hJLL A hA
  rw [htr2, hs2_eq] at hjll
  rw [hM_eq_s2, inv_le_iff_one_le_mul₀' hs2_pos]
  linarith

/-! ### Part 5: Universal trace scaling exponent `ν_*(k) = 1` (parameterized on Theorem 2) -/

theorem theorem_2_trace_scaling_exponent_eq_one_of (R : Subring ℝ) (hR : R ≠ ⊥)
    (k : ℕ) (hk : 3 ≤ k)
    (hthm2 : ∀ (Λ : Fin k → ℂ), SatisfiesBH R Λ →
      ∃ (D : ℕ) (A : Matrix (Fin D) (Fin D) ℝ),
        MatrixOverRNonneg R A ∧ IsPrimitive A ∧ HasNonzeroSpectrum A Λ ∧
        (D : ℝ) ≤
          (22 * (k : ℝ) ^ 2 / (traceFloor Λ * (spectralGap Λ) ^ 2)) *
            (Real.log (21000 * (k : ℝ) / spectralGap Λ)) ^ 2 +
          (4.2e8 : ℝ) * ((k : ℝ) / spectralGap Λ) ^ (2.56 : ℝ) *
            (Real.log (21000 * (k : ℝ) / spectralGap Λ)) ^ 2) :
    sInf { ν : ℝ | ValidTraceExponent R k ν } = 1 := by
  -- Show 1 ∈ S and ∀ ν ∈ S, 1 ≤ ν (so IsLeast S 1)
  have h1_mem : ValidTraceExponent R k 1 := by
    intro G₀ hG0 hG1
    set L0 : ℝ := Real.log (21000 * (k : ℝ) / G₀)
    have hL0_pos : 0 < L0 := by
      refine Real.log_pos ?_
      rw [one_lt_div hG0]
      have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    set C : ℝ := (22 * (k : ℝ) ^ 2 / G₀ ^ 2) * L0 ^ 2 +
      (4.2e8 : ℝ) * ((k : ℝ) / G₀) ^ (2.56 : ℝ) * L0 ^ 2 * (k : ℝ)
    have hC_pos : 0 < C := by positivity
    refine ⟨C, hC_pos, ?_⟩
    intro Λ hBH hG_le
    obtain ⟨hG_pos, hG_lt1, hM_pos⟩ := section_1_trace_floor_pos_proved R Λ (by omega) hBH
    obtain ⟨D, A, hAR, hAprim, hAspec, hD_le⟩ := hthm2 Λ hBH
    refine ⟨D, A, hAR, hAprim, hAspec, ?_⟩
    -- Note traceFloor Λ ≤ k (since s_n / lam₁^n ≤ k for all n ≥ 2)
    have hM_le_k : traceFloor Λ ≤ (k : ℝ) := by
      obtain ⟨h_nz, ⟨i₀, lam₁, hlam₁_pos, hΛi₀, hdom⟩, _, hTr⟩ := hBH
      have hpr : perronRoot Λ = lam₁ := perronRoot_eq_of_perron hlam₁_pos hΛi₀ hdom
      -- Pick any n ≥ 2 with s_n > 0 (exists since traceFloor > 0, or via sInf_le on any n)
      -- Even simpler: since 0 < traceFloor Λ = sInf S_+, S_+ is nonempty!
      have hS_ne : { x : ℝ | ∃ n : ℕ, 2 ≤ n ∧ 0 < (powerTrace Λ n).re ∧
          x = (powerTrace Λ n).re / (perronRoot Λ) ^ n }.Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        have : traceFloor Λ = 0 := by unfold traceFloor; rw [hemp, Real.sInf_empty]
        linarith
      obtain ⟨x, n, hn2, hn_pos, rfl⟩ := hS_ne
      have hle := traceFloor_le_of_pos hTr (by rw [hpr]; exact hlam₁_pos) hn2 hn_pos
      have hsn_le : (powerTrace Λ n).re ≤ (k : ℝ) * lam₁ ^ n := by
        calc
          (powerTrace Λ n).re ≤ ‖powerTrace Λ n‖ := Complex.re_le_norm _
          _ ≤ ∑ j : Fin k, ‖(Λ j) ^ n‖ := norm_sum_le _ _
          _ ≤ ∑ _j : Fin k, lam₁ ^ n := by
                refine Finset.sum_le_sum fun j _ => ?_
                rw [norm_pow]
                have hnorm_le : ‖Λ j‖ ≤ lam₁ := by
                  by_cases hj : j = i₀
                  · rw [hj, hΛi₀, Complex.norm_real, Real.norm_of_nonneg hlam₁_pos.le]
                  · exact (hdom j hj).le
                exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le n
          _ = (k : ℝ) * lam₁ ^ n := by simp
      rw [hpr] at hle
      exact le_trans hle ((div_le_iff₀ (pow_pos hlam₁_pos n)).mpr hsn_le)
    have hlog_le : Real.log (21000 * (k : ℝ) / spectralGap Λ) ≤ L0 :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by positivity) hG0 hG_le)
    have hlog_pos : 0 < Real.log (21000 * (k : ℝ) / spectralGap Λ) := by
      refine Real.log_pos ?_
      rw [one_lt_div hG_pos]
      have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hlog_sq_le : (Real.log (21000 * (k : ℝ) / spectralGap Λ)) ^ 2 ≤ L0 ^ 2 :=
      pow_le_pow_left₀ hlog_pos.le hlog_le 2
    have hG_sq_le : G₀ ^ 2 ≤ (spectralGap Λ) ^ 2 := pow_le_pow_left₀ hG0.le hG_le 2
    have hratio_le : ((k : ℝ) / spectralGap Λ) ^ (2.56 : ℝ) ≤ ((k : ℝ) / G₀) ^ (2.56 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left (by positivity) hG0 hG_le) (by norm_num)
    have hinv_eq : (traceFloor Λ) ^ (-(1 : ℝ)) = (traceFloor Λ)⁻¹ := Real.rpow_neg_one (traceFloor Λ)
    rw [hinv_eq]
    have hterm1 :
        (22 * (k : ℝ) ^ 2 / (traceFloor Λ * (spectralGap Λ) ^ 2)) *
            (Real.log (21000 * (k : ℝ) / spectralGap Λ)) ^ 2 ≤
          ((22 * (k : ℝ) ^ 2 / G₀ ^ 2) * L0 ^ 2) * (traceFloor Λ)⁻¹ := by
      have h1 : 22 * (k : ℝ) ^ 2 / (traceFloor Λ * (spectralGap Λ) ^ 2) =
          (22 * (k : ℝ) ^ 2 / (spectralGap Λ) ^ 2) * (traceFloor Λ)⁻¹ := by ring
      rw [h1]
      have h2 : 22 * (k : ℝ) ^ 2 / (spectralGap Λ) ^ 2 ≤ 22 * (k : ℝ) ^ 2 / G₀ ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hG_sq_le
      have h3 := mul_le_mul h2 hlog_sq_le (by positivity) (by positivity)
      have h4 := mul_le_mul_of_nonneg_right h3 (inv_pos.mpr hM_pos).le
      linarith
    have hterm2 :
        (4.2e8 : ℝ) * ((k : ℝ) / spectralGap Λ) ^ (2.56 : ℝ) *
            (Real.log (21000 * (k : ℝ) / spectralGap Λ)) ^ 2 ≤
          ((4.2e8 : ℝ) * ((k : ℝ) / G₀) ^ (2.56 : ℝ) * L0 ^ 2 * (k : ℝ)) * (traceFloor Λ)⁻¹ := by
      have h1 : (1 : ℝ) ≤ (k : ℝ) * (traceFloor Λ)⁻¹ := by
        rw [← div_eq_mul_inv, one_le_div hM_pos]; exact hM_le_k
      have h2 : (4.2e8 : ℝ) * ((k : ℝ) / spectralGap Λ) ^ (2.56 : ℝ) *
          (Real.log (21000 * (k : ℝ) / spectralGap Λ)) ^ 2 ≤
          (4.2e8 : ℝ) * ((k : ℝ) / G₀) ^ (2.56 : ℝ) * L0 ^ 2 := by
        have hmul1 : (4.2e8 : ℝ) * ((k : ℝ) / spectralGap Λ) ^ (2.56 : ℝ) ≤
            (4.2e8 : ℝ) * ((k : ℝ) / G₀) ^ (2.56 : ℝ) :=
          mul_le_mul_of_nonneg_left hratio_le (by norm_num)
        exact mul_le_mul hmul1 hlog_sq_le (by positivity) (by positivity)
      have h3 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ (4.2e8 : ℝ) * ((k : ℝ) / G₀) ^ (2.56 : ℝ) * L0 ^ 2 by positivity)
      linarith
    have hC_mul : C * (traceFloor Λ)⁻¹ =
        ((22 * (k : ℝ) ^ 2 / G₀ ^ 2) * L0 ^ 2) * (traceFloor Λ)⁻¹ +
        ((4.2e8 : ℝ) * ((k : ℝ) / G₀) ^ (2.56 : ℝ) * L0 ^ 2 * (k : ℝ)) * (traceFloor Λ)⁻¹ := by
      dsimp only [C]; ring
    linarith
  have h1_lb : ∀ ν : ℝ, ValidTraceExponent R k ν → 1 ≤ ν := by
    intro ν hν
    by_contra hlt
    push Not at hlt
    obtain ⟨C, hC_pos, hC_bound⟩ := hν (1 / 4) (by norm_num) (by norm_num)
    -- Pick ε ∈ (0, 1/4) so (2 * ε)^(ν - 1) > C, i.e., (2 * ε) < (C + 1)^(-(1/(1 - ν)))
    set δ : ℝ := 1 - ν
    have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
    set ε : ℝ := min (1 / 8) (((C + 1) ^ (-(1 / δ))) / 2)
    have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
    have hε_lt : ε < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    obtain ⟨Λ, hBH, hG_ge, hM_pos, hM_le, hJLL_lb⟩ :=
      jll_inequality_and_witness_proved.2 R hR k hk ε hε_pos hε_lt
    obtain ⟨D, A, hAR, _, hAspec, hD_le⟩ := hC_bound Λ hBH hG_ge
    have hD_ge := hJLL_lb D A (fun i j => (hAR i j).2) hAspec
    have hineq : (traceFloor Λ)⁻¹ ≤ C * (traceFloor Λ) ^ (-ν) := le_trans hD_ge hD_le
    -- Multiply by (traceFloor Λ)^ν > 0: (traceFloor Λ)^(ν - 1) ≤ C, i.e. ((traceFloor Λ)⁻¹)^δ ≤ C
    have hpow_le : ((traceFloor Λ)⁻¹) ^ δ ≤ C := by
      have h1 : ((traceFloor Λ)⁻¹) ^ δ = (traceFloor Λ)⁻¹ * (traceFloor Λ) ^ ν := by
        rw [Real.inv_rpow hM_pos.le, ← Real.rpow_neg hM_pos.le, ← Real.rpow_neg_one,
          ← Real.rpow_add hM_pos]
        congr 1; dsimp only [δ]; ring
      rw [h1]
      have h2 := mul_le_mul_of_nonneg_right hineq (Real.rpow_pos_of_pos hM_pos ν).le
      have h3 : C * (traceFloor Λ) ^ (-ν) * (traceFloor Λ) ^ ν = C := by
        rw [mul_assoc, ← Real.rpow_add hM_pos, neg_add_cancel, Real.rpow_zero, mul_one]
      linarith
    have h2ε_le : 2 * ε ≤ (C + 1) ^ (-(1 / δ)) := by
      have h := min_le_right (1 / 8 : ℝ) (((C + 1) ^ (-(1 / δ))) / 2)
      linarith
    have hM_inv_ge : (C + 1) ^ (1 / δ) ≤ (traceFloor Λ)⁻¹ := by
      have h1 : traceFloor Λ ≤ (C + 1) ^ (-(1 / δ)) := le_trans hM_le h2ε_le
      have h2 : ((C + 1) ^ (-(1 / δ)))⁻¹ ≤ (traceFloor Λ)⁻¹ := inv_anti₀ hM_pos h1
      rw [← Real.rpow_neg (by linarith : (0 : ℝ) ≤ C + 1), neg_neg] at h2
      exact h2
    have hcontra : C + 1 ≤ ((traceFloor Λ)⁻¹) ^ δ := by
      have h1 := Real.rpow_le_rpow (by positivity) hM_inv_ge hδ_pos.le
      rw [← Real.rpow_mul (by linarith : (0 : ℝ) ≤ C + 1), one_div_mul_cancel hδ_pos.ne',
        Real.rpow_one] at h1
      exact h1
    linarith
  exact IsLeast.csInf_eq ⟨h1_mem, h1_lb⟩

end BoyleHandelman.Proofs
