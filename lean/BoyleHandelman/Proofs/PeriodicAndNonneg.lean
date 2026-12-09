/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import BoyleHandelman.Defs.Basic
public import BoyleHandelman.Defs.Construction
public import BoyleHandelman.Proofs.DenseRing
public import BoyleHandelman.Proofs.Subdivision
public import BoyleHandelman.Proofs.PerronFrobenius
public import BoyleHandelman.Proofs.Positivity
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex

public section

namespace BoyleHandelman.Proofs

open BoyleHandelman Matrix Polynomial BigOperators

/-! ### Part 1: Modular arithmetic, block upper-triangular determinant & `p`-th root uniqueness -/

private lemma mod_eq_of_add_dvd {p a b c : ℕ} (hp : 0 < p) (h1 : p ∣ a + c) (h2 : p ∣ b + c) :
    a % p = b % p := by
  have hm1 : (a % p + c % p) % p = 0 := by rw [← Nat.add_mod]; exact Nat.mod_eq_zero_of_dvd h1
  have hm2 : (b % p + c % p) % p = 0 := by rw [← Nat.add_mod]; exact Nat.mod_eq_zero_of_dvd h2
  have ha : a % p < p := Nat.mod_lt a hp
  have hb : b % p < p := Nat.mod_lt b hp
  have hc : c % p < p := Nat.mod_lt c hp
  have hcase : ∀ u v : ℕ, u < p → v < p → (u + v) % p = 0 → (u = 0 ∧ v = 0) ∨ u + v = p := by
    intro u v hu hv h0
    by_cases hlt : u + v < p
    · rw [Nat.mod_eq_of_lt hlt] at h0; left; omega
    · right
      have hsub : u + v - p < p := by omega
      have hmod : (u + v) % p = u + v - p := by
        conv_lhs => rw [show u + v = (u + v - p) + p by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hsub]
      omega
  rcases hcase (a % p) (c % p) ha hc hm1 with ⟨ha0, hc0⟩ | hac
  · rcases hcase (b % p) (c % p) hb hc hm2 with ⟨hb0, _⟩ | hbc
    · omega
    · omega
  · rcases hcase (b % p) (c % p) hb hc hm2 with ⟨_, hc0⟩ | hbc
    · omega
    · omega

private lemma dvd_of_add_mod_eq_self {p r m : ℕ} (hp : 0 < p) (hr : r < p)
    (h : (r + m) % p = r) : p ∣ m := by
  have h1 : (r + m % p) % p = r := by
    have h2 : (r + m) % p = (r % p + m % p) % p := Nat.add_mod r m p
    rw [Nat.mod_eq_of_lt hr] at h2
    rwa [← h2]
  have hm : m % p < p := Nat.mod_lt m hp
  have hm0 : m % p = 0 := by
    by_cases hlt : r + m % p < p
    · rw [Nat.mod_eq_of_lt hlt] at h1; omega
    · have hsub : r + m % p - p < p := by omega
      have h2 : (r + m % p) % p = r + m % p - p := by
        conv_lhs => rw [show r + m % p = (r + m % p - p) + p by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hsub]
      omega
  exact Nat.dvd_of_mod_eq_zero hm0

private lemma eq_of_succ_mod_eq {p a b : ℕ} (ha : a < p) (hb : b < p)
    (h : (a + 1) % p = (b + 1) % p) : a = b := by
  have hstep : ∀ u : ℕ, u < p → (u + 1) % p = if u + 1 = p then 0 else u + 1 := by
    intro u hu
    by_cases h1 : u + 1 = p
    · simp [h1]
    · simp [h1, Nat.mod_eq_of_lt (by omega : u + 1 < p)]
  rw [hstep a ha, hstep b hb] at h
  split_ifs at h <;> omega

/-- Determinant of any block upper-triangular matrix indexed by `V` with block labels
`lbl : V → Fin r` equals the product of the determinants of its diagonal blocks. -/
lemma det_of_blockUpperTriangular {R : Type*} [CommRing R] :
    ∀ (r : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
      (lbl : V → Fin r) (M : Matrix V V R),
      (∀ i j : V, lbl j < lbl i → M i j = 0) →
      M.det = ∏ c : Fin r, (M.submatrix (Subtype.val : { v : V // lbl v = c } → V) Subtype.val).det
  | 0, V, _, _, lbl, M, _ => by
    have : IsEmpty V := ⟨fun v => Fin.elim0 (lbl v)⟩
    simp [Matrix.det_isEmpty]
  | r + 1, V, _, _, lbl, M, htri => by
    let e : { v : V // lbl v = 0 } ⊕ { v : V // lbl v ≠ 0 } ≃ V :=
      (Equiv.sumCompl (fun v : V => lbl v = 0))
    have hre : M.det = (M.submatrix e e).det := (Matrix.det_submatrix_equiv_self e M).symm
    rw [hre]
    let M11 : Matrix { v : V // lbl v = 0 } { v : V // lbl v = 0 } R :=
      M.submatrix Subtype.val Subtype.val
    let M12 : Matrix { v : V // lbl v = 0 } { v : V // lbl v ≠ 0 } R :=
      M.submatrix Subtype.val Subtype.val
    let M22 : Matrix { v : V // lbl v ≠ 0 } { v : V // lbl v ≠ 0 } R :=
      M.submatrix Subtype.val Subtype.val
    have hblocks : M.submatrix e e = Matrix.fromBlocks M11 M12 0 M22 := by
      apply Matrix.ext; intro x y
      rcases x with ⟨vx, hx⟩ | ⟨vx, hx⟩ <;> rcases y with ⟨vy, hy⟩ | ⟨vy, hy⟩
      · rfl
      · rfl
      · change M vx vy = 0
        refine htri vx vy ?_
        rw [hy]
        exact Fin.pos_iff_ne_zero.mpr hx
      · rfl
    rw [hblocks, Matrix.det_fromBlocks_zero₂₁, Fin.prod_univ_succ]
    congr 1
    let lbl' : { v : V // lbl v ≠ 0 } → Fin r := fun v => (lbl v.1).pred v.2
    have htri' : ∀ i j : { v : V // lbl v ≠ 0 }, lbl' j < lbl' i → M22 i j = 0 := by
      intro i j hij
      refine htri i.1 j.1 ?_
      have hlt : (lbl j.1).val - 1 < (lbl i.1).val - 1 := hij
      have hi_pos : 0 < (lbl i.1).val := Fin.pos_iff_ne_zero.mpr i.2
      have hj_pos : 0 < (lbl j.1).val := Fin.pos_iff_ne_zero.mpr j.2
      show (lbl j.1).val < (lbl i.1).val
      omega
    rw [det_of_blockUpperTriangular r lbl' M22 htri']
    refine Finset.prod_congr rfl fun c _ => ?_
    let ec : { v : { v : V // lbl v ≠ 0 } // lbl' v = c } ≃ { v : V // lbl v = c.succ } :=
      { toFun := fun x => ⟨x.1.1, by
          have hx : (lbl x.1.1).pred x.1.2 = c := x.2
          exact (Fin.succ_pred (lbl x.1.1) x.1.2).symm.trans (congr_arg Fin.succ hx)⟩
        invFun := fun y => ⟨⟨y.1, by rw [y.2]; exact Fin.succ_ne_zero c⟩, by
          change (lbl y.1).pred _ = c
          have hy := y.2
          ext; simp [hy]⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    have hsub : M22.submatrix (Subtype.val : { v : { v : V // lbl v ≠ 0 } // lbl' v = c } → _)
          Subtype.val =
        (M.submatrix (Subtype.val : { v : V // lbl v = c.succ } → V) Subtype.val).submatrix
          ec ec := by
      apply Matrix.ext; intro a b; rfl
    rw [hsub, Matrix.det_submatrix_equiv_self]

/-- Roots-of-unity factorization `∏ r : Fin p, (X - C (ζ^r)) = X^p - 1` for `ζ = exp(2πi/p)`. -/
private lemma prod_rootsOfUnity_eq_X_pow_sub_one (p : ℕ) (hp : 1 ≤ p) :
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))
    ∏ r : Fin p, (Polynomial.X - Polynomial.C (ζ ^ (r : ℕ))) = Polynomial.X ^ p - 1 := by
  intro ζ
  have hp0 : p ≠ 0 := by omega
  have hprim : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p hp0
  set A : Polynomial ℂ := ∏ r : Fin p, (Polynomial.X - Polynomial.C (ζ ^ (r : ℕ)))
  set B : Polynomial ℂ := Polynomial.X ^ p - 1
  have hA_monic : A.Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)
  have hB_monic : B.Monic := Polynomial.monic_X_pow_sub_C 1 hp0
  have hA_deg : A.natDegree = p := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
    simp_rw [Polynomial.natDegree_X_sub_C]; simp
  have hB_deg : B.natDegree = p := by
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
    · exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    · simp only [B, Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, Polynomial.coeff_one]
      simp [hp0]
  have hinj : Function.Injective (fun r : Fin p => ζ ^ (r : ℕ)) := fun a b hab =>
    Fin.ext (hprim.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr a.isLt))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr b.isLt)) hab)
  have hdvd : A ∣ B := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro i _ j _ hij
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (fun h => hij (hinj h))))
    · intro r _
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
      simp only [B, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
      rw [← pow_mul, mul_comm, pow_mul, hprim.pow_eq_one, one_pow, sub_self]
  rcases hdvd with ⟨C, hC⟩
  have hC_ne : C ≠ 0 := by intro h0; rw [h0, mul_zero] at hC; exact hB_monic.ne_zero hC
  have hC_deg : C.natDegree = 0 := by
    have hd := congr_arg Polynomial.natDegree hC
    rw [hB_deg, Polynomial.natDegree_mul hA_monic.ne_zero hC_ne, hA_deg] at hd; omega
  rw [Polynomial.eq_C_of_natDegree_eq_zero hC_deg] at hC
  have hlc := congr_arg Polynomial.leadingCoeff hC
  rw [hB_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hA_monic.leadingCoeff, one_mul,
    Polynomial.leadingCoeff_C] at hlc
  rw [← hlc, map_one, mul_one] at hC
  exact hC.symm

/-- Two complex polynomials `P, Q` with `P.coeff 0 = 1`, `Q.coeff 0 = 1`, and `P ^ p = Q ^ p`
(`p ≥ 1`) are equal. -/
private lemma eq_of_pow_eq_of_coeff_zero_one {p : ℕ} (hp : 1 ≤ p) {P Q : Polynomial ℂ}
    (hP0 : P.coeff 0 = 1) (hQ0 : Q.coeff 0 = 1) (hpow : P ^ p = Q ^ p) :
    P = Q := by
  have hp0 : p ≠ 0 := by omega
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))
  have hpoly : ∀ w : ℂ, ∏ r : Fin p, (w - ζ ^ (r : ℕ)) = w ^ p - 1 := by
    intro w
    have h1 := congr_arg (Polynomial.eval w) (prod_rootsOfUnity_eq_X_pow_sub_one p hp)
    simpa [Polynomial.eval_prod] using h1
  have hfac : ∏ r : Fin p, (P - Polynomial.C (ζ ^ (r : ℕ)) * Q) = P ^ p - Q ^ p := by
    apply Polynomial.funext
    intro z
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow]
    by_cases hQz : Q.eval z = 0
    · simp [hQz, hp0]
    · have h1 : ∏ r : Fin p, (P.eval z - ζ ^ (r : ℕ) * Q.eval z) =
          (Q.eval z) ^ p * ∏ r : Fin p, (P.eval z / Q.eval z - ζ ^ (r : ℕ)) := by
        have hQp : (Q.eval z) ^ p = ∏ _r : Fin p, Q.eval z := by simp
        rw [hQp, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun r _ => ?_
        rw [mul_sub, mul_div_cancel₀ _ hQz, mul_comm (Q.eval z)]
      rw [h1, hpoly (P.eval z / Q.eval z), mul_sub, mul_one, div_pow,
        mul_div_cancel₀ _ (pow_ne_zero p hQz)]
  rw [hpow, sub_self] at hfac
  obtain ⟨r, _, hr⟩ := Finset.prod_eq_zero_iff.mp hfac
  have hPQ : P = Polynomial.C (ζ ^ (r : ℕ)) * Q := sub_eq_zero.mp hr
  have hc0 := congr_arg (fun f => f.coeff 0) hPQ
  simp only [Polynomial.coeff_C_mul, hP0, hQ0, mul_one] at hc0
  rw [← hc0, map_one, one_mul] at hPQ
  exact hPQ

/-! ### Part 2: Cyclic normal form for irreducible period-`p` matrices -/

/-- The `r`-th diagonal block of `A ^ p` on the cyclic class `{ i : Fin D // cls i = r }`. -/
noncomputable def cyclicBlock {D p : ℕ} (A : Matrix (Fin D) (Fin D) ℝ)
    (cls : Fin D → Fin p) (r : Fin p) :
    Matrix (Fin (Fintype.card { i : Fin D // cls i = r }))
      (Fin (Fintype.card { i : Fin D // cls i = r })) ℝ :=
  let e := Fintype.equivFin { i : Fin D // cls i = r }
  fun a b => (A ^ p) (e.symm a).1 (e.symm b).1

/-- Every vertex of an irreducible matrix has at least one positive outgoing entry. -/
lemma exists_pos_out_of_isIrreducible {D : ℕ} {A : Matrix (Fin D) (Fin D) ℝ}
    (hirr : IsIrreducible A) (i : Fin D) : ∃ j : Fin D, 0 < A i j := by
  rcases hirr with ⟨hD, hnn, hconn⟩
  obtain ⟨m, hm1, hpos⟩ := hconn i i
  have hm : m = 1 + (m - 1) := by omega
  rw [hm, pow_add, pow_one, Matrix.mul_apply] at hpos
  by_contra h
  push Not at h
  have hrow : ∀ l, A i l = 0 := fun l => le_antisymm (h l) (hnn i l)
  have hsum : ∑ l : Fin D, A i l * (A ^ (m - 1)) l i = 0 :=
    Finset.sum_eq_zero fun l _ => by rw [hrow l, zero_mul]
  linarith

/-- Every irreducible matrix has a unique positive period `p ≥ 1`. -/
theorem exists_period_of_isIrreducible {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ)
    (hirr : IsIrreducible A) :
    ∃ p : ℕ, IsIrreducibleOfPeriod p A := by
  classical
  rcases hirr with ⟨hD, hnn, hconn⟩
  let i0 : Fin D := ⟨0, hD⟩
  obtain ⟨m0, hm0_pos, hm0_ret⟩ := hconn i0 i0
  let good : Finset ℕ := (Nat.divisors m0).filter
    (fun d => ∀ m : ℕ, 1 ≤ m → 0 < (A ^ m) i0 i0 → d ∣ m)
  have h1_mem : 1 ∈ good := by
    rw [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨one_dvd m0, by omega⟩, fun _ _ _ => one_dvd _⟩
  let p : ℕ := good.max' ⟨1, h1_mem⟩
  have hp_mem : p ∈ good := Finset.max'_mem good ⟨1, h1_mem⟩
  have hp_ge1 : 1 ≤ p := Finset.le_max' good 1 h1_mem
  have hp_dvd0 : ∀ m : ℕ, 1 ≤ m → 0 < (A ^ m) i0 i0 → p ∣ m :=
    (Finset.mem_filter.mp hp_mem).2
  have hp_max0 : ∀ d : ℕ, (∀ m : ℕ, 1 ≤ m → 0 < (A ^ m) i0 i0 → d ∣ m) → d ∣ p := by
    intro d hd
    let g : ℕ := Nat.lcm d p
    have hg_all : ∀ m : ℕ, 1 ≤ m → 0 < (A ^ m) i0 i0 → g ∣ m := fun m hm hpos =>
      Nat.lcm_dvd (hd m hm hpos) (hp_dvd0 m hm hpos)
    have hg_mem : g ∈ good := by
      rw [Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨hg_all m0 hm0_pos hm0_ret, by omega⟩, hg_all⟩
    have hg_le : g ≤ p := Finset.le_max' good g hg_mem
    have hp_le : p ≤ g := Nat.le_of_dvd (Nat.pos_of_ne_zero (by
      intro hg0
      have := Nat.eq_zero_of_zero_dvd (hg0 ▸ hg_all m0 hm0_pos hm0_ret)
      omega)) (Nat.dvd_lcm_right d p)
    have hgp : g = p := le_antisymm hg_le hp_le
    rw [← hgp]
    exact Nat.dvd_lcm_left d p
  have hsame : ∀ i : Fin D, ∀ d : ℕ,
      (∀ m : ℕ, 1 ≤ m → 0 < (A ^ m) i0 i0 → d ∣ m) ↔
      (∀ m : ℕ, 1 ≤ m → 0 < (A ^ m) i i → d ∣ m) := by
    intro i d
    obtain ⟨a, ha1, h0i⟩ := hconn i0 i
    obtain ⟨b, hb1, hi0⟩ := hconn i i0
    constructor
    · intro hd m hm hii
      have h1 : d ∣ a + b := hd (a + b) (by omega) (matrix_pow_pos_mul A hnn h0i hi0)
      have h2 : d ∣ a + m + b := by
        have h0i_m := matrix_pow_pos_mul A hnn h0i hii
        have h00 := matrix_pow_pos_mul A hnn h0i_m hi0
        exact hd (a + m + b) (by omega) h00
      have h3 : a + m + b = (a + b) + m := by omega
      rw [h3] at h2
      exact (Nat.dvd_add_right h1).mp h2
    · intro hd m hm h00
      have h1 : d ∣ b + a := hd (b + a) (by omega) (matrix_pow_pos_mul A hnn hi0 h0i)
      have h2 : d ∣ b + m + a := by
        have hi0_m := matrix_pow_pos_mul A hnn hi0 h00
        have hii := matrix_pow_pos_mul A hnn hi0_m h0i
        exact hd (b + m + a) (by omega) hii
      have h3 : b + m + a = (b + a) + m := by omega
      rw [h3] at h2
      exact (Nat.dvd_add_right h1).mp h2
  refine ⟨p, hp_ge1, ⟨hD, hnn, hconn⟩, fun i => ⟨?_, ?_⟩⟩
  · exact (hsame i p).mp hp_dvd0
  · intro d hd
    exact hp_max0 d ((hsame i d).mpr hd)

/-- Cyclic normal form structure for an irreducible matrix of period `p ≥ 1`:
produces the vertex class map `cls : Fin D → Fin p`, proves every class is nonempty,
each diagonal block `cyclicBlock A cls r` of `A ^ p` is primitive, its powers match
`A ^ (p * t)`, and `(charMatRecip A).det = (charMatRecip (cyclicBlock A cls r)).det.comp (X ^ p)`. -/
theorem cyclic_normal_form {D p : ℕ} (A : Matrix (Fin D) (Fin D) ℝ)
    (hper : IsIrreducibleOfPeriod p A) :
    ∃ (cls : Fin D → Fin p),
      (∀ i j : Fin D, 0 < A i j → (cls j).val = ((cls i).val + 1) % p) ∧
      (∀ r : Fin p, ∃ i : Fin D, cls i = r) ∧
      (∀ r : Fin p,
        IsPrimitive (cyclicBlock A cls r) ∧
        (∀ t : ℕ, ∀ a b,
          (cyclicBlock A cls r ^ t) a b =
            (A ^ (p * t)) ((Fintype.equivFin { i : Fin D // cls i = r }).symm a).1
              ((Fintype.equivFin { i : Fin D // cls i = r }).symm b).1) ∧
        (charMatRecip A).det = (charMatRecip (cyclicBlock A cls r)).det.comp (Polynomial.X ^ p)) := by
  rcases hper with ⟨hp1, ⟨hD, hnn, hconn⟩, hgcd⟩
  have hp_pos : 0 < p := by omega
  let i0 : Fin D := ⟨0, hD⟩
  let walkLen : Fin D → ℕ := fun i => Classical.choose (hconn i0 i)
  have hwalk_spec : ∀ i : Fin D, 1 ≤ walkLen i ∧ 0 < (A ^ walkLen i) i0 i :=
    fun i => Classical.choose_spec (hconn i0 i)
  let cls : Fin D → Fin p := fun i => ⟨walkLen i % p, Nat.mod_lt _ hp_pos⟩
  have hcls_of_walk : ∀ (i : Fin D) (a : ℕ), 1 ≤ a → 0 < (A ^ a) i0 i →
      (cls i).val = a % p := by
    intro i a ha hpos
    obtain ⟨b, hb1, hbi⟩ := hconn i i0
    have hd1 : p ∣ walkLen i + b :=
      (hgcd i0).1 (walkLen i + b) (by omega) (matrix_pow_pos_mul A hnn (hwalk_spec i).2 hbi)
    have hd2 : p ∣ a + b :=
      (hgcd i0).1 (a + b) (by omega) (matrix_pow_pos_mul A hnn hpos hbi)
    exact mod_eq_of_add_dvd hp_pos hd1 hd2
  have hcls_edge : ∀ i j : Fin D, 0 < A i j → (cls j).val = ((cls i).val + 1) % p := by
    intro i j hij
    have h1 : 0 < (A ^ (walkLen i + 1)) i0 j := by
      have hA1 : 0 < (A ^ 1) i j := by simpa using hij
      exact matrix_pow_pos_mul A hnn (hwalk_spec i).2 hA1
    rw [hcls_of_walk j (walkLen i + 1) (by omega) h1]
    exact (Nat.mod_add_mod (walkLen i) p 1).symm
  have hcls_pow : ∀ (n : ℕ) (i j : Fin D), 0 < (A ^ n) i j →
      (cls j).val = ((cls i).val + n) % p := by
    intro n
    induction n with
    | zero =>
      intro i j hij
      rw [pow_zero, Matrix.one_apply] at hij
      by_cases h : i = j
      · subst h; simp [Nat.mod_eq_of_lt (cls i).isLt]
      · simp [h] at hij
    | succ n ih =>
      intro i j hij
      rw [pow_succ, Matrix.mul_apply] at hij
      have hex : ∃ l : Fin D, 0 < (A ^ n) i l * A l j := by
        by_contra hall
        push Not at hall
        have hsum : ∑ l : Fin D, (A ^ n) i l * A l j = 0 :=
          Finset.sum_eq_zero fun l _ =>
            le_antisymm (hall l) (mul_nonneg (subdiv_matrix_pow_nonneg A hnn n i l) (hnn l j))
        linarith
      rcases hex with ⟨l, hl⟩
      have hAn_pos : 0 < (A ^ n) i l := by
        by_contra hle; push Not at hle
        rw [le_antisymm hle (subdiv_matrix_pow_nonneg A hnn n i l), zero_mul] at hl; linarith
      have hA_pos : 0 < A l j := by
        by_contra hle; push Not at hle
        rw [le_antisymm hle (hnn l j), mul_zero] at hl; linarith
      have hl_cls := ih i l hAn_pos
      have hj_cls := hcls_edge l j hA_pos
      rw [hj_cls, hl_cls, Nat.mod_add_mod, add_assoc]
  have hcls_ne : ∀ r : Fin p, ∃ i : Fin D, cls i = r := by
    have hex_walk : ∀ L : ℕ, 1 ≤ L → ∃ i : Fin D, 0 < (A ^ L) i0 i := by
      intro L hL
      induction L with
      | zero => omega
      | succ L ih =>
        by_cases hL0 : L = 0
        · subst hL0
          obtain ⟨j, hj⟩ := exists_pos_out_of_isIrreducible ⟨hD, hnn, hconn⟩ i0
          exact ⟨j, by simpa using hj⟩
        · obtain ⟨l, hl⟩ := ih (by omega)
          obtain ⟨j, hj⟩ := exists_pos_out_of_isIrreducible ⟨hD, hnn, hconn⟩ l
          exact ⟨j, matrix_pow_pos_mul A hnn hl (by simpa using hj)⟩
    intro r
    obtain ⟨i, hi⟩ := hex_walk (r.val + p) (by omega)
    refine ⟨i, Fin.ext ?_⟩
    rw [hcls_of_walk i (r.val + p) (by omega) hi, Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
  have hAp_block : ∀ i j : Fin D, cls i ≠ cls j → (A ^ p) i j = 0 := by
    intro i j hne
    by_contra hnz
    have hpos : 0 < (A ^ p) i j := lt_of_le_of_ne (subdiv_matrix_pow_nonneg A hnn p i j) (Ne.symm hnz)
    have h1 := hcls_pow p i j hpos
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (cls i).isLt] at h1
    exact hne (Fin.ext h1.symm)
  -- Power compatibility for cyclicBlock A cls r
  have hDr_pow : ∀ (r : Fin p) (t : ℕ) (a b : Fin (Fintype.card { i : Fin D // cls i = r })),
      (cyclicBlock A cls r ^ t) a b =
        (A ^ (p * t)) ((Fintype.equivFin { i : Fin D // cls i = r }).symm a).1
          ((Fintype.equivFin { i : Fin D // cls i = r }).symm b).1 := by
    intro r t
    let Cr := { i : Fin D // cls i = r }
    let e := Fintype.equivFin Cr
    induction t with
    | zero =>
      intro a b
      simp only [pow_zero, mul_zero, Matrix.one_apply]
      change (if a = b then (1 : ℝ) else 0) = if (e.symm a).1 = (e.symm b).1 then 1 else 0
      by_cases h : a = b
      · subst h; simp only [↓reduceIte]
      · have hne : (e.symm a).1 ≠ (e.symm b).1 := fun heq =>
          h (e.symm.injective (Subtype.ext heq))
        simp only [h, hne, ↓reduceIte]
    | succ t ih =>
      intro a b
      rw [pow_succ, Matrix.mul_apply, Nat.mul_succ, pow_add, Matrix.mul_apply]
      simp_rw [ih]
      change ∑ l : Fin (Fintype.card Cr),
            (A ^ (p * t)) (e.symm a).1 (e.symm l).1 * (A ^ p) (e.symm l).1 (e.symm b).1 =
          ∑ j : Fin D, (A ^ (p * t)) (e.symm a).1 j * (A ^ p) j (e.symm b).1
      rw [Equiv.sum_comp e.symm (fun l : Cr =>
        (A ^ (p * t)) (e.symm a).1 l.1 * (A ^ p) l.1 (e.symm b).1)]
      symm
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin D => cls j = r)]
      have hrest0 : ∑ j ∈ Finset.univ.filter (fun j : Fin D => ¬ cls j = r),
          (A ^ (p * t)) (e.symm a).1 j * (A ^ p) j (e.symm b).1 = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hne : cls j ≠ cls (e.symm b).1 := by
          rw [(e.symm b).2]
          exact (Finset.mem_filter.mp hj).2
        rw [hAp_block j (e.symm b).1 hne, mul_zero]
      rw [hrest0, add_zero]
      refine Finset.sum_bij (fun j hj => ⟨j, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congr_arg Subtype.val h)
        (fun l _ => ⟨l.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.2⟩, rfl⟩)
        (fun _ _ => rfl)
  -- Primitivity of cyclicBlock A cls r
  have hDr_prim : ∀ r : Fin p, IsPrimitive (cyclicBlock A cls r) := by
    intro r
    let Cr := { i : Fin D // cls i = r }
    let e := Fintype.equivFin Cr
    obtain ⟨ir, hir⟩ := hcls_ne r
    have hcard_pos : 0 < Fintype.card Cr := Fintype.card_pos_iff.mpr ⟨⟨ir, hir⟩⟩
    have hDr_nn : ∀ a b, 0 ≤ cyclicBlock A cls r a b := fun a b => subdiv_matrix_pow_nonneg A hnn p _ _
    have hdiag_ev : ∀ a : Fin (Fintype.card Cr),
        ∃ T : ℕ, ∀ t : ℕ, T ≤ t → 0 < (cyclicBlock A cls r ^ t) a a := by
      intro a
      let ia : Fin D := (e.symm a).1
      let S : Set ℕ := { t : ℕ | 1 ≤ t ∧ 0 < (cyclicBlock A cls r ^ t) a a }
      have hS_ne : ∃ t : ℕ, t ∈ S ∧ 0 < t := by
        obtain ⟨m, hm1, hm_pos⟩ := hconn ia ia
        have hpm : p ∣ m := (hgcd ia).1 m hm1 hm_pos
        rcases hpm with ⟨t, rfl⟩
        have ht1 : 1 ≤ t := by nlinarith
        refine ⟨t, ⟨ht1, ?_⟩, by omega⟩
        rw [hDr_pow r t a a]
        exact hm_pos
      have hS_add : ∀ x y : ℕ, x ∈ S → y ∈ S → x + y ∈ S := by
        intro x y hx hy
        exact ⟨by have := hx.1; omega, matrix_pow_pos_mul (cyclicBlock A cls r) hDr_nn hx.2 hy.2⟩
      have hS_gcd : ∀ g : ℕ, (∀ s : ℕ, s ∈ S → g ∣ s) → g ∣ 1 := by
        intro g hg
        have hpg_all : ∀ m : ℕ, 1 ≤ m → 0 < (A ^ m) ia ia → p * g ∣ m := by
          intro m hm1 hm_pos
          have hpm : p ∣ m := (hgcd ia).1 m hm1 hm_pos
          rcases hpm with ⟨t, rfl⟩
          have ht1 : 1 ≤ t := by nlinarith
          have htS : t ∈ S := ⟨ht1, by rw [hDr_pow r t a a]; exact hm_pos⟩
          exact mul_dvd_mul_left p (hg t htS)
        have hpg_dvd : p * g ∣ p := (hgcd ia).2 (p * g) hpg_all
        rcases hpg_dvd with ⟨c, hc⟩
        have hgc : g * c = 1 := by
          have : p * (g * c) = p * 1 := by linarith
          exact Nat.eq_of_mul_eq_mul_left hp_pos this
        exact ⟨c, hgc.symm⟩
      obtain ⟨T, hT⟩ := semigroup_eventually_all S hS_add hS_ne hS_gcd
      exact ⟨T, fun t ht => (hT t ht).2⟩
    choose T hT using hdiag_ev
    have hreach : ∀ a b : Fin (Fintype.card Cr),
        ∃ s : ℕ, 1 ≤ s ∧ 0 < (cyclicBlock A cls r ^ s) a b := by
      intro a b
      obtain ⟨m, hm1, hm_pos⟩ := hconn (e.symm a).1 (e.symm b).1
      have hcls_eq : (cls (e.symm b).1).val = ((cls (e.symm a).1).val + m) % p :=
        hcls_pow m _ _ hm_pos
      rw [(e.symm a).2, (e.symm b).2] at hcls_eq
      have hpm : p ∣ m := dvd_of_add_mod_eq_self hp_pos r.isLt hcls_eq.symm
      rcases hpm with ⟨s, rfl⟩
      have hs1 : 1 ≤ s := by nlinarith
      refine ⟨s, hs1, ?_⟩
      rw [hDr_pow r s a b]
      exact hm_pos
    choose s hs1 hs_pos using hreach
    let Tmax : ℕ := Finset.univ.sup T
    let sPair : Fin (Fintype.card Cr) × Fin (Fintype.card Cr) → ℕ := fun ab => s ab.1 ab.2
    let smax : ℕ := Finset.univ.sup sPair
    let M : ℕ := Tmax + smax + 1
    refine ⟨hcard_pos, hDr_nn, M, by omega, fun a b => ?_⟩
    have hTa : T a ≤ Tmax := Finset.le_sup (f := T) (Finset.mem_univ a)
    have hsab : s a b ≤ smax := Finset.le_sup (f := sPair) (Finset.mem_univ (a, b))
    have hM_split : M = (M - s a b) + s a b := by omega
    rw [hM_split]
    exact matrix_pow_pos_mul (cyclicBlock A cls r) hDr_nn (hT a (M - s a b) (by omega)) (hs_pos a b)
  -- All cyclicBlock A cls r have the same reciprocal determinant
  let nextR : Fin p → Fin p := fun r => ⟨(r.val + 1) % p, Nat.mod_lt _ hp_pos⟩
  have hDr_det_next : ∀ r : Fin p,
      (charMatRecip (cyclicBlock A cls r)).det =
        (charMatRecip (cyclicBlock A cls (nextR r))).det := by
    intro r
    let Cr := { i : Fin D // cls i = r }
    let Cr1 := { i : Fin D // cls i = nextR r }
    let er := Fintype.equivFin Cr
    let er1 := Fintype.equivFin Cr1
    let Xr : Matrix (Fin (Fintype.card Cr)) (Fin (Fintype.card Cr1)) ℝ :=
      fun a b => A (er.symm a).1 (er1.symm b).1
    let Yr : Matrix (Fin (Fintype.card Cr1)) (Fin (Fintype.card Cr)) ℝ :=
      fun b a => (A ^ (p - 1)) (er1.symm b).1 (er.symm a).1
    have hp_split1 : A ^ p = A * A ^ (p - 1) := by
      conv_lhs => rw [show p = 1 + (p - 1) by omega, pow_add, pow_one]
    have hp_split2 : A ^ p = A ^ (p - 1) * A := by
      conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_add, pow_one]
    have hXY : Xr * Yr = cyclicBlock A cls r := by
      apply Matrix.ext; intro a a'
      rw [Matrix.mul_apply]
      change ∑ b : Fin (Fintype.card Cr1),
          A (er.symm a).1 (er1.symm b).1 * (A ^ (p - 1)) (er1.symm b).1 (er.symm a').1 =
        (A ^ p) (er.symm a).1 (er.symm a').1
      rw [hp_split1, Matrix.mul_apply]
      rw [Equiv.sum_comp er1.symm (fun j : Cr1 =>
        A (er.symm a).1 j.1 * (A ^ (p - 1)) j.1 (er.symm a').1)]
      symm
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin D => cls j = nextR r)]
      have hrest0 : ∑ j ∈ Finset.univ.filter (fun j : Fin D => ¬ cls j = nextR r),
          A (er.symm a).1 j * (A ^ (p - 1)) j (er.symm a').1 = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hA0 : A (er.symm a).1 j = 0 := by
          by_contra hnz
          have hpos : 0 < A (er.symm a).1 j := lt_of_le_of_ne (hnn _ _) (Ne.symm hnz)
          have hcj := hcls_edge (er.symm a).1 j hpos
          rw [(er.symm a).2] at hcj
          exact (Finset.mem_filter.mp hj).2 (Fin.ext hcj)
        rw [hA0, zero_mul]
      rw [hrest0, add_zero]
      refine Finset.sum_bij (fun j hj => ⟨j, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congr_arg Subtype.val h)
        (fun l _ => ⟨l.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.2⟩, rfl⟩)
        (fun _ _ => rfl)
    have hYX : Yr * Xr = cyclicBlock A cls (nextR r) := by
      apply Matrix.ext; intro b b'
      rw [Matrix.mul_apply]
      change ∑ a : Fin (Fintype.card Cr),
          (A ^ (p - 1)) (er1.symm b).1 (er.symm a).1 * A (er.symm a).1 (er1.symm b').1 =
        (A ^ p) (er1.symm b).1 (er1.symm b').1
      rw [hp_split2, Matrix.mul_apply]
      rw [Equiv.sum_comp er.symm (fun j : Cr =>
        (A ^ (p - 1)) (er1.symm b).1 j.1 * A j.1 (er1.symm b').1)]
      symm
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin D => cls j = r)]
      have hrest0 : ∑ j ∈ Finset.univ.filter (fun j : Fin D => ¬ cls j = r),
          (A ^ (p - 1)) (er1.symm b).1 j * A j (er1.symm b').1 = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hA0 : A j (er1.symm b').1 = 0 := by
          by_contra hnz
          have hpos : 0 < A j (er1.symm b').1 := lt_of_le_of_ne (hnn _ _) (Ne.symm hnz)
          have hcb := hcls_edge j (er1.symm b').1 hpos
          rw [(er1.symm b').2] at hcb
          have hcj : (cls j).val = r.val :=
            eq_of_succ_mod_eq (cls j).isLt r.isLt hcb.symm
          exact (Finset.mem_filter.mp hj).2 (Fin.ext hcj)
        rw [hA0, mul_zero]
      rw [hrest0, add_zero]
      refine Finset.sum_bij (fun j hj => ⟨j, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congr_arg Subtype.val h)
        (fun l _ => ⟨l.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.2⟩, rfl⟩)
        (fun _ _ => rfl)
    rw [← hXY, ← hYX]
    exact det_charMatRecip_mul_comm Xr Yr
  let r0 : Fin p := ⟨0, hp_pos⟩
  have hDr_det_eq : ∀ r : Fin p,
      (charMatRecip (cyclicBlock A cls r)).det = (charMatRecip (cyclicBlock A cls r0)).det := by
    intro r
    rcases r with ⟨rv, hrv⟩
    induction rv with
    | zero => rfl
    | succ rv ih =>
      have hprev := ih (by omega)
      have hstep := hDr_det_next ⟨rv, by omega⟩
      have hnext : nextR ⟨rv, by omega⟩ = ⟨rv + 1, hrv⟩ := by
        ext; simp [nextR, Nat.mod_eq_of_lt hrv]
      rw [hnext] at hstep
      exact hstep.symm.trans hprev
  -- Prove (charMatRecip A).det = (charMatRecip (cyclicBlock A cls r0)).det.comp (X ^ p)
  have hdet_A_D0 : (charMatRecip A).det =
      (charMatRecip (cyclicBlock A cls r0)).det.comp (Polynomial.X ^ p) := by
    set P : Polynomial ℂ := (charMatRecip A).det.map Complex.ofRealHom
    set Q : Polynomial ℂ :=
      ((charMatRecip (cyclicBlock A cls r0)).det.comp (Polynomial.X ^ p)).map Complex.ofRealHom
    have hdet_Ap : (charMatRecip (A ^ p)).det = (charMatRecip (cyclicBlock A cls r0)).det ^ p := by
      have htri : ∀ i j : Fin D, cls j < cls i → charMatRecip (A ^ p) i j = 0 := by
        intro i j hij
        have hne : i ≠ j := fun h => by subst h; exact lt_irrefl _ hij
        have hcne : cls i ≠ cls j := ne_of_gt hij
        simp [charMatRecip, hne, hAp_block i j hcne]
      rw [det_of_blockUpperTriangular p cls (charMatRecip (A ^ p)) htri]
      have hblk : ∀ r : Fin p,
          ((charMatRecip (A ^ p)).submatrix (Subtype.val : { i : Fin D // cls i = r } → Fin D)
            Subtype.val).det = (charMatRecip (cyclicBlock A cls r0)).det := by
        intro r
        let Cr := { i : Fin D // cls i = r }
        let er := Fintype.equivFin Cr
        have hmat : ((charMatRecip (A ^ p)).submatrix (Subtype.val : Cr → Fin D) Subtype.val).submatrix
            er.symm er.symm = charMatRecip (cyclicBlock A cls r) := by
          apply Matrix.ext; intro a b
          simp only [Matrix.submatrix_apply, charMatRecip, Matrix.sub_apply, Matrix.one_apply,
            Matrix.smul_apply, Matrix.map_apply, cyclicBlock]
          by_cases h : a = b
          · subst h; simp only [↓reduceIte]; rfl
          · have hne : (er.symm a).1 ≠ (er.symm b).1 := fun heq =>
              h (er.symm.injective (Subtype.ext heq))
            simp only [h, hne, ↓reduceIte]; rfl
        rw [← Matrix.det_submatrix_equiv_self er.symm, hmat]
        exact hDr_det_eq r
      simp_rw [hblk]
      simp
    set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))
    have hω_ne : ω ≠ 0 := Complex.exp_ne_zero _
    have hω_pow : ω ^ p = 1 := (Complex.isPrimitiveRoot_exp p (by omega)).pow_eq_one
    have hP_rot : ∀ (r : Fin p) (z : ℂ), P.eval (ω ^ (r : ℕ) * z) = P.eval z := by
      intro r z
      set ζ : ℂ := ω ^ (r : ℕ)
      have hζ_ne : ζ ≠ 0 := pow_ne_zero _ hω_ne
      have hζ_pow : ζ ^ p = 1 := by rw [← pow_mul, mul_comm, pow_mul, hω_pow, one_pow]
      let S : Matrix (Fin D) (Fin D) ℂ := Matrix.diagonal (fun i => ζ ^ (cls i).val)
      let Sinv : Matrix (Fin D) (Fin D) ℂ := Matrix.diagonal (fun i => (ζ ^ (cls i).val)⁻¹)
      have hSSinv : Sinv * S = 1 := by
        rw [Matrix.diagonal_mul_diagonal]
        ext i j
        simp only [Matrix.diagonal_apply, Matrix.one_apply]
        by_cases h : i = j
        · subst h; simp [inv_mul_cancel₀ (pow_ne_zero _ hζ_ne)]
        · simp [h]
      have hsim : Sinv * (A.map Complex.ofReal) * S = ζ • (A.map Complex.ofReal) := by
        ext i j
        rw [Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal]
        simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
        by_cases hA0 : A i j = 0
        · simp [hA0]
        · have hpos : 0 < A i j := lt_of_le_of_ne (hnn i j) (Ne.symm hA0)
          have hcj := hcls_edge i j hpos
          have hpow_eq : (ζ ^ (cls i).val)⁻¹ * ζ ^ (cls j).val = ζ := by
            have h1 : ζ ^ (cls j).val = ζ ^ ((cls i).val + 1) := by
              rw [hcj]
              have hdiv := Nat.div_add_mod ((cls i).val + 1) p
              calc ζ ^ (((cls i).val + 1) % p)
                  = 1 * ζ ^ (((cls i).val + 1) % p) := (one_mul _).symm
                _ = (ζ ^ p) ^ (((cls i).val + 1) / p) * ζ ^ (((cls i).val + 1) % p) := by
                    rw [hζ_pow, one_pow]
                _ = ζ ^ (p * (((cls i).val + 1) / p) + ((cls i).val + 1) % p) := by
                    rw [← pow_mul, ← pow_add]
                _ = ζ ^ ((cls i).val + 1) := by rw [hdiv]
            rw [h1, pow_succ, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hζ_ne), one_mul]
          calc (ζ ^ (cls i).val)⁻¹ * ((A i j : ℂ) * ζ ^ (cls j).val)
              = ((ζ ^ (cls i).val)⁻¹ * ζ ^ (cls j).val) * (A i j : ℂ) := by ring
            _ = ζ * (A i j : ℂ) := by rw [hpow_eq]
      have hev : ∀ w : ℂ, P.eval w =
          ((1 : Matrix (Fin D) (Fin D) ℂ) - w • A.map Complex.ofReal).det := by
        intro w
        change (Polynomial.evalRingHom w) ((Polynomial.mapRingHom Complex.ofRealHom) (charMatRecip A).det) = _
        rw [RingHom.map_det, RingHom.map_det]
        congr 1
        apply Matrix.ext; intro i j
        simp only [RingHom.mapMatrix_apply, charMatRecip, Matrix.map_apply, Matrix.sub_apply,
          Matrix.one_apply, Matrix.smul_apply, Polynomial.coe_mapRingHom, Polynomial.coe_evalRingHom,
          smul_eq_mul]
        by_cases h : i = j
        · subst h
          simp only [↓reduceIte, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul,
            Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_one,
            Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, Complex.ofRealHom_eq_coe]
        · simp only [h, ↓reduceIte, zero_sub, Polynomial.map_neg, Polynomial.map_mul,
            Polynomial.map_X, Polynomial.map_C, Polynomial.eval_neg, Polynomial.eval_mul,
            Polynomial.eval_X, Polynomial.eval_C, Complex.ofRealHom_eq_coe]
      rw [hev (ζ * z), hev z]
      have hconj : (1 : Matrix (Fin D) (Fin D) ℂ) - (ζ * z) • A.map Complex.ofReal =
          Sinv * ((1 : Matrix (Fin D) (Fin D) ℂ) - z • A.map Complex.ofReal) * S := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hSSinv,
          Matrix.mul_smul, Matrix.smul_mul, hsim, smul_smul, mul_comm]
      rw [hconj, Matrix.det_mul, Matrix.det_mul, mul_comm Sinv.det, mul_assoc, ← Matrix.det_mul,
        hSSinv, Matrix.det_one, mul_one]
    obtain ⟨kA, ΓA, hspecA⟩ := exists_nonzeroSpectrum_of_matrix A
    have hspecAp := hasNonzeroSpectrum_pow A ΓA hspecA p hp1
    have hP_eq : P = qPoly ΓA :=
      (hasNonzeroSpectrum_iff_det_charMatRecip A ΓA hspecA.1).mp hspecA
    have hAp_eq : (charMatRecip (A ^ p)).det.map Complex.ofRealHom = qPoly (fun j => (ΓA j) ^ p) :=
      (hasNonzeroSpectrum_iff_det_charMatRecip (A ^ p) (fun j => (ΓA j) ^ p) hspecAp.1).mp hspecAp
    have hpow_PQ : P ^ p = Q ^ p := by
      apply Polynomial.funext
      intro z
      rw [Polynomial.eval_pow, Polynomial.eval_pow]
      have hLHS : (P.eval z) ^ p = ∏ r : Fin p, P.eval (ω ^ (r : ℕ) * z) := by
        simp_rw [hP_rot _ z]; simp
      have hpoly_ω : ∀ w : ℂ, ∏ r : Fin p, (w - ω ^ (r : ℕ)) = w ^ p - 1 := by
        intro w
        have := congr_arg (Polynomial.eval w) (prod_rootsOfUnity_eq_X_pow_sub_one p hp1)
        simpa [Polynomial.eval_prod] using this
      have hroot_id : ∀ t : ℂ, ∏ r : Fin p, (1 - ω ^ (r : ℕ) * t) = 1 - t ^ p := by
        intro t
        by_cases ht : t = 0
        · simp [ht, show p ≠ 0 by omega]
        · have h2 : ∏ r : Fin p, (1 - ω ^ (r : ℕ) * t) =
              t ^ p * ∏ r : Fin p, (t⁻¹ - ω ^ (r : ℕ)) := by
            have htp : t ^ p = ∏ _r : Fin p, t := by simp
            rw [htp, ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun r _ => by
              rw [mul_sub, mul_inv_cancel₀ ht, mul_comm t]
          rw [h2, hpoly_ω t⁻¹, mul_sub, mul_one, ← mul_pow, mul_inv_cancel₀ ht, one_pow]
      have hprod_q : ∏ r : Fin p, (qPoly ΓA).eval (ω ^ (r : ℕ) * z) =
          (qPoly (fun j => (ΓA j) ^ p)).eval (z ^ p) := by
        simp only [qPoly, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        rw [Finset.prod_comm]
        refine Finset.prod_congr rfl fun j _ => ?_
        have h1 : ∏ r : Fin p, (1 - ΓA j * (ω ^ (r : ℕ) * z)) =
            ∏ r : Fin p, (1 - ω ^ (r : ℕ) * (ΓA j * z)) :=
          Finset.prod_congr rfl fun r _ => by ring
        rw [h1, hroot_id (ΓA j * z), mul_pow]
      rw [hLHS, hP_eq, hprod_q, ← hAp_eq, hdet_Ap, Polynomial.map_pow, Polynomial.eval_pow]
      congr 1
      simp only [Q, Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X]
    have hP0 : P.coeff 0 = 1 := by
      simp [P, Polynomial.coeff_map, det_charMatRecip_coeff_zero]
    have hQ0 : Q.coeff 0 = 1 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      simp only [Q, Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X, zero_pow (by omega : p ≠ 0)]
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, det_charMatRecip_coeff_zero,
        map_one]
    have hPQ : P = Q := eq_of_pow_eq_of_coeff_zero_one hp1 hP0 hQ0 hpow_PQ
    ext n
    have hc := congr_arg (fun f => f.coeff n) hPQ
    simp only [P, Q, Polynomial.coeff_map, Complex.ofRealHom_eq_coe] at hc
    exact Complex.ofReal_injective hc
  refine ⟨cls, hcls_edge, hcls_ne, fun r => ⟨hDr_prim r, hDr_pow r, ?_⟩⟩
  rw [hdet_A_D0, hDr_det_eq r]

/-! ### Part 3: Theorem 3 (Irreducible period-`p` nonzero spectra) -/

/-- Full Theorem 1 (Boyle--Handelman Spectral Conjecture) assembled cleanly from
`PerronFrobenius.lean` + `Positivity.lean`. -/
theorem theorem_1_boyle_handelman_proved (R : Subring ℝ) (hR : R ≠ ⊥)
    {k : ℕ} (Λ : Fin k → ℂ) (hk : 1 ≤ k) (h_nz : ∀ j : Fin k, Λ j ≠ 0) :
    (∃ (D : ℕ) (A : Matrix (Fin D) (Fin D) ℝ),
      MatrixOverRNonneg R A ∧ IsPrimitive A ∧ HasNonzeroSpectrum A Λ) ↔
    (SatisfiesPerron Λ ∧ SatisfiesCoeffs R Λ ∧ SatisfiesTrace Λ) :=
  ⟨fun ⟨_, A, hAR, hAprim, hAspec⟩ => theorem_1_necessity R A Λ hAR hAprim hAspec,
   fun ⟨hP, hC, hT⟩ =>
      theorem_1_sufficiency_of_prop24
        (fun R' _ Λ' hk' hBH' qR' hq' N' hN' hc1' hc2' hc3' r' ks' ws' F₀' hks' hws' hmul' h0' hvan' hR' htr' =>
          proposition_2_4_positivity_proved R' Λ' hk' hBH' qR' hq' N' hN'
            hc1' hc2' hc3' r' ks' ws' F₀' hks' hws' hmul' h0' hvan' hR' htr')
        R hR Λ hk h_nz hP hC hT⟩

/-- Every primitive matrix is irreducible of period `1`. -/
lemma isIrreducibleOfPeriod_one_of_isPrimitive {D : ℕ} {A : Matrix (Fin D) (Fin D) ℝ}
    (hprim : IsPrimitive A) : IsIrreducibleOfPeriod 1 A := by
  rcases hprim with ⟨hD, hnn, m, hm1, hpos⟩
  have hirr : IsIrreducible A := ⟨hD, hnn, fun i j => ⟨m, hm1, hpos i j⟩⟩
  refine ⟨le_rfl, hirr, fun i => ⟨fun _ _ _ => one_dvd _, fun d hd => ?_⟩⟩
  have hm_dvd : d ∣ m := hd m hm1 (hpos i i)
  have hm1_pos : 0 < (A ^ (m + 1)) i i := by
    obtain ⟨j, hj⟩ := exists_pos_out_of_isIrreducible hirr i
    have h1 : 0 < (A ^ 1) i j := by simpa using hj
    have := matrix_pow_pos_mul A hnn h1 (hpos j i)
    rwa [add_comm] at this
  have hm1_dvd : d ∣ m + 1 := hd (m + 1) (by omega) hm1_pos
  exact (Nat.dvd_add_right hm_dvd).mp hm1_dvd

/-- Necessity direction of Theorem 3 (valid for ANY unital subring `R`, including `ℤ`). -/
theorem theorem_3_necessity (R : Subring ℝ) (p : ℕ) {D m : ℕ}
    (A : Matrix (Fin D) (Fin D) ℝ) (Γ : Fin m → ℂ)
    (hA_R : MatrixOverRNonneg R A) (hper : IsIrreducibleOfPeriod p A)
    (hspec : HasNonzeroSpectrum A Γ) :
    SatisfiesPeriodicBH R p Γ := by
  have hp1 : 1 ≤ p := hper.1
  have h_nz : ∀ j : Fin m, Γ j ≠ 0 := hspec.1
  obtain ⟨cls, _, _, hblocks⟩ := cyclic_normal_form A hper
  let r0 : Fin p := ⟨0, by omega⟩
  obtain ⟨hD0_prim, _, hdet_eq⟩ := hblocks r0
  have hD0_R : MatrixOverRNonneg R (cyclicBlock A cls r0) := by
    have hpow_R : ∀ n : ℕ, MatrixOverRNonneg R (A ^ n) := by
      intro n
      induction n with
      | zero =>
        intro i j
        simp only [pow_zero, Matrix.one_apply]
        by_cases h : i = j
        · simp [h, RNonneg]
        · simp [h, RNonneg]
      | succ n ih =>
        intro i j
        rw [pow_succ, Matrix.mul_apply]
        refine ⟨R.sum_mem fun l _ => R.mul_mem (ih i l).1 (hA_R l j).1,
          Finset.sum_nonneg fun l _ => mul_nonneg (ih i l).2 (hA_R l j).2⟩
    intro a b
    exact hpow_R p _ _
  obtain ⟨k, Λ, hD0_spec⟩ := exists_nonzeroSpectrum_of_matrix (cyclicBlock A cls r0)
  obtain ⟨hPerron, hCoeffs, hTrace⟩ :=
    theorem_1_necessity R (cyclicBlock A cls r0) Λ hD0_R hD0_prim hD0_spec
  have hk1 : 1 ≤ k := by
    rcases hPerron with ⟨i₀, _⟩
    exact Nat.pos_of_ne_zero (fun hk0 => by subst hk0; exact Fin.elim0 i₀)
  have hq_eq : qPoly Γ = (qPoly Λ).comp (Polynomial.X ^ p) := by
    have h1 := (hasNonzeroSpectrum_iff_det_charMatRecip A Γ h_nz).mp hspec
    have h2 := (hasNonzeroSpectrum_iff_det_charMatRecip (cyclicBlock A cls r0) Λ hD0_spec.1).mp hD0_spec
    rw [← h1, hdet_eq, Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X, h2]
  have hm1 : 1 ≤ m := by
    have hdegΓ : (qPoly Γ).natDegree = m := qPoly_natDegree_of_ne_zero h_nz
    have hdegΛ : (qPoly Λ).natDegree = k := qPoly_natDegree_of_ne_zero hD0_spec.1
    have hdeg_comp : ((qPoly Λ).comp (Polynomial.X ^ p)).natDegree = k * p := by
      rw [Polynomial.natDegree_comp, hdegΛ, Polynomial.natDegree_X_pow]
    rw [hq_eq, hdeg_comp] at hdegΓ
    nlinarith
  have hqR_coeffs : ∀ n : ℕ, ∃ c : ℝ, c ∈ R ∧ (qPoly Λ).coeff n = (c : ℂ) :=
    ((section_1_coeffs_equiv_qPoly_proved R Λ).mp hCoeffs).2
  exact ⟨hp1, hm1, h_nz, k, Λ, hk1, hD0_spec.1, hq_eq, hPerron, hqR_coeffs, hTrace⟩

/-- Full Theorem 3: irreducible periodic-`p` realization over any unital subring `R ≠ ℤ`. -/
theorem theorem_3_irreducible_periodic_proved (R : Subring ℝ) (hR : R ≠ ⊥)
    (p : ℕ) (hp : 1 ≤ p) {m : ℕ} (Γ : Fin m → ℂ) (_hm : 1 ≤ m) (h_nz : ∀ j : Fin m, Γ j ≠ 0) :
    (∃ (D : ℕ) (A : Matrix (Fin D) (Fin D) ℝ),
      MatrixOverRNonneg R A ∧ IsIrreducibleOfPeriod p A ∧ HasNonzeroSpectrum A Γ) ↔
    SatisfiesPeriodicBH R p Γ := by
  constructor
  · rintro ⟨_, A, hA_R, hper, hspec⟩
    exact theorem_3_necessity R p A Γ hA_R hper hspec
  · rintro ⟨_, _, _, k, Λ, hk1, hΛ_nz, hq_eq, hPerron, hqR_coeffs, hTrace⟩
    have hq0 : (qPoly Λ).coeff 0 = 1 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      simp [qPoly, Polynomial.eval_prod]
    have hCoeffs : SatisfiesCoeffs R Λ :=
      (section_1_coeffs_equiv_qPoly_proved R Λ).mpr ⟨hq0, hqR_coeffs⟩
    obtain ⟨d, Dmat, hD_R, hD_prim, hD_spec⟩ :=
      (theorem_1_boyle_handelman_proved R hR Λ hk1 hΛ_nz).mpr ⟨hPerron, hCoeffs, hTrace⟩
    by_cases hp1 : p = 1
    · subst hp1
      refine ⟨d, Dmat, hD_R, isIrreducibleOfPeriod_one_of_isPrimitive hD_prim, ?_⟩
      rw [hasNonzeroSpectrum_iff_det_charMatRecip Dmat Γ h_nz, hq_eq, pow_one, Polynomial.comp_X]
      exact (hasNonzeroSpectrum_iff_det_charMatRecip Dmat Λ hΛ_nz).mp hD_spec
    · have hp2 : 2 ≤ p := by omega
      have hd_pos : 0 < d := hD_prim.1
      have hD_nn : ∀ i j, 0 ≤ Dmat i j := fun i j => (hD_R i j).2
      let e : Fin p × Fin d ≃ Fin (p * d) := finProdFinEquiv
      let Ablk : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ := fun x y =>
        if x.1.val + 1 = y.1.val then (if x.2 = y.2 then 1 else 0)
        else if x.1.val + 1 = p ∧ y.1.val = 0 then Dmat x.2 y.2
        else 0
      let A : Matrix (Fin (p * d)) (Fin (p * d)) ℝ := Ablk.reindex e e
      have hA_R : MatrixOverRNonneg R A := by
        intro i j
        change RNonneg R (Ablk (e.symm i) (e.symm j))
        dsimp only [Ablk]
        split_ifs
        · exact ⟨R.one_mem, by norm_num⟩
        · exact ⟨R.zero_mem, le_refl 0⟩
        · exact hD_R _ _
        · exact ⟨R.zero_mem, le_refl 0⟩
      -- Closed-form power formula for Ablk^t for 0 ≤ t ≤ p
      have hAblk_pow_le : ∀ t : ℕ, t ≤ p → ∀ (r s : Fin p) (i j : Fin d),
          (Ablk ^ t) (r, i) (s, j) =
            if s.val = (r.val + t) % p then
              if r.val + t < p then (if i = j then 1 else 0) else Dmat i j
            else 0 := by
        intro t
        induction t with
        | zero =>
          intro _ r s i j
          simp only [pow_zero, Matrix.one_apply, add_zero, Nat.mod_eq_of_lt r.isLt, r.isLt,
            ↓reduceIte, Prod.mk.injEq]
          by_cases hrs : r = s
          · subst hrs; simp
          · have hne : s.val ≠ r.val := fun h => hrs (Fin.ext h.symm)
            simp [hrs, hne]
        | succ t ih =>
          intro ht r s i j
          rw [pow_succ, Matrix.mul_apply]
          have hih := ih (by omega)
          let mid : Fin p := ⟨(r.val + t) % p, Nat.mod_lt _ (by omega)⟩
          have hsum_mid : ∑ l : Fin p × Fin d, (Ablk ^ t) (r, i) l * Ablk l (s, j) =
              ∑ u : Fin d, (Ablk ^ t) (r, i) (mid, u) * Ablk (mid, u) (s, j) := by
            rw [Fintype.sum_prod_type]
            rw [Finset.sum_eq_single mid]
            · intro b _ hbm
              refine Finset.sum_eq_zero fun u _ => ?_
              rw [hih r b i u]
              have hne : b.val ≠ (r.val + t) % p := fun h => hbm (Fin.ext h)
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ mid) h
          rw [hsum_mid]
          by_cases hc1 : r.val + t + 1 < p
          · have hmid_val : mid.val = r.val + t := Nat.mod_eq_of_lt (by omega)
            have hmod_next : (r.val + (t + 1)) % p = r.val + t + 1 := Nat.mod_eq_of_lt hc1
            have hleft : ∀ u : Fin d, (Ablk ^ t) (r, i) (mid, u) = if i = u then 1 else 0 := by
              intro u; rw [hih r mid i u]
              have hlt : r.val + t < p := by omega
              simp [mid, hlt]
            have hright : ∀ u : Fin d, Ablk (mid, u) (s, j) =
                if s.val = r.val + t + 1 then (if u = j then 1 else 0) else 0 := by
              intro u
              have hne_p : mid.val + 1 ≠ p := by omega
              dsimp only [Ablk]
              rw [hmid_val]
              by_cases hs : s.val = r.val + t + 1
              · simp [hs]
              · have hs' : r.val + t + 1 ≠ s.val := Ne.symm hs
                simp [hs, hs', show r.val + t + 1 ≠ p by omega]
            simp_rw [hleft, hright]
            have hc1' : r.val + (t + 1) < p := by omega
            simp only [hmod_next, hc1', ↓reduceIte]
            by_cases hs : s.val = r.val + t + 1
            · simp [hs]
            · simp [hs]
          · by_cases hc2 : r.val + t + 1 = p
            · have hmid_val : mid.val = r.val + t := Nat.mod_eq_of_lt (by omega)
              have hmod_next : (r.val + (t + 1)) % p = 0 := by
                rw [show r.val + (t + 1) = p by omega, Nat.mod_self]
              have hleft : ∀ u : Fin d, (Ablk ^ t) (r, i) (mid, u) = if i = u then 1 else 0 := by
                intro u; rw [hih r mid i u]
                have hlt : r.val + t < p := by omega
                simp [mid, hlt]
              have hright : ∀ u : Fin d, Ablk (mid, u) (s, j) =
                  if s.val = 0 then Dmat u j else 0 := by
                intro u
                dsimp only [Ablk]
                rw [hmid_val]
                have hp0 : p ≠ 0 := by omega
                by_cases hs : s.val = 0
                · simp [hs, hc2, hp0]
                · have hne_s : r.val + t + 1 ≠ s.val := by have := s.isLt; omega
                  simp [hs, hne_s]
              simp_rw [hleft, hright]
              have hnot_lt : ¬ (r.val + (t + 1) < p) := by omega
              simp only [hmod_next, hnot_lt, ↓reduceIte]
              by_cases hs : s.val = 0
              · simp [hs]
              · simp [hs]
            · have hmid_val : mid.val = r.val + t - p := by
                change (r.val + t) % p = r.val + t - p
                have hlt : r.val + t - p < p := by have := r.isLt; omega
                conv_lhs => rw [show r.val + t = (r.val + t - p) + p by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
              have hmod_next : (r.val + (t + 1)) % p = r.val + t - p + 1 := by
                have hlt : r.val + t - p + 1 < p := by have := r.isLt; omega
                rw [show r.val + (t + 1) = (r.val + t - p + 1) + p by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
              have hleft : ∀ u : Fin d, (Ablk ^ t) (r, i) (mid, u) = Dmat i u := by
                intro u; rw [hih r mid i u]
                simp [mid, show ¬ (r.val + t < p) by omega]
              have hright : ∀ u : Fin d, Ablk (mid, u) (s, j) =
                  if s.val = r.val + t - p + 1 then (if u = j then 1 else 0) else 0 := by
                intro u
                dsimp only [Ablk]
                rw [hmid_val]
                have hne_p : r.val + t - p + 1 ≠ p := by have := r.isLt; omega
                by_cases hs : s.val = r.val + t - p + 1
                · simp [hs]
                · have hs' : r.val + t - p + 1 ≠ s.val := Ne.symm hs
                  simp [hs, hs', hne_p]
              simp_rw [hleft, hright]
              have hnot_lt : ¬ (r.val + (t + 1) < p) := by omega
              simp only [hmod_next, hnot_lt, ↓reduceIte]
              by_cases hs : s.val = r.val + t - p + 1
              · simp [hs]
              · simp [hs]
      have hAblk_p : ∀ (r s : Fin p) (i j : Fin d),
          (Ablk ^ p) (r, i) (s, j) = if r = s then Dmat i j else 0 := by
        intro r s i j
        have hnot_lt : ¬ (r.val + p < p) := by omega
        rw [hAblk_pow_le p le_rfl r s i j, Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
        simp only [hnot_lt, ↓reduceIte]
        by_cases h : r = s
        · subst h; simp
        · have hne : s.val ≠ r.val := fun heq => h (Fin.ext heq.symm)
          simp [h, hne]
      have hAblk_pq : ∀ (q : ℕ) (r s : Fin p) (i j : Fin d),
          (Ablk ^ (p * q)) (r, i) (s, j) = if r = s then (Dmat ^ q) i j else 0 := by
        intro q
        induction q with
        | zero =>
          intro r s i j
          simp only [mul_zero, pow_zero, Matrix.one_apply, Prod.mk.injEq]
          by_cases h : r = s <;> simp [h]
        | succ q ih =>
          intro r s i j
          rw [Nat.mul_succ, pow_add, Matrix.mul_apply, Fintype.sum_prod_type]
          simp_rw [ih, hAblk_p]
          rw [Finset.sum_eq_single r]
          · by_cases hrs : r = s
            · subst hrs; simp [pow_succ, Matrix.mul_apply]
            · simp [hrs]
          · intro b _ hbr
            refine Finset.sum_eq_zero fun u _ => by simp [Ne.symm hbr]
          · intro h; exact absurd (Finset.mem_univ r) h
      have hAblk_gen : ∀ (q t : ℕ), t < p → ∀ (r s : Fin p) (i j : Fin d),
          (Ablk ^ (p * q + t)) (r, i) (s, j) =
            if s.val = (r.val + t) % p then
              if r.val + t < p then (Dmat ^ q) i j else (Dmat ^ (q + 1)) i j
            else 0 := by
        intro q t ht r s i j
        rw [pow_add, Matrix.mul_apply, Fintype.sum_prod_type]
        simp_rw [hAblk_pq q, hAblk_pow_le t (le_of_lt ht)]
        rw [Finset.sum_eq_single r]
        · by_cases hs : s.val = (r.val + t) % p
          · by_cases hlt : r.val + t < p
            · simp [hs, hlt]
            · simp [hs, hlt, pow_succ, Matrix.mul_apply]
          · simp [hs]
        · intro b _ hbr
          refine Finset.sum_eq_zero fun u _ => by simp [Ne.symm hbr]
        · intro h; exact absurd (Finset.mem_univ r) h
      have hA_pow : ∀ n : ℕ, A ^ n = (Ablk ^ n).reindex e e := by
        intro n
        induction n with
        | zero =>
          apply Matrix.ext; intro i j
          simp only [pow_zero, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
          by_cases h : i = j
          · subst h; simp
          · have hne : e.symm i ≠ e.symm j := fun heq => h (e.symm.injective heq)
            simp [h, hne]
        | succ n ih =>
          rw [pow_succ, ih, pow_succ]
          apply Matrix.ext; intro i j
          simp only [A, Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
          exact Equiv.sum_comp e.symm (fun l => (Ablk ^ n) (e.symm i) l * Ablk l (e.symm j))
      obtain ⟨_, _, mD, hmD1, hDm_pos⟩ := hD_prim
      have hDm1_pos : ∀ i j : Fin d, 0 < (Dmat ^ (mD + 1)) i j := by
        intro i j
        obtain ⟨l, hl⟩ := exists_pos_out_of_isIrreducible ⟨hd_pos, hD_nn, fun a b => ⟨mD, hmD1, hDm_pos a b⟩⟩ i
        have := matrix_pow_pos_mul Dmat hD_nn (by simpa using hl : 0 < (Dmat ^ 1) i l) (hDm_pos l j)
        rwa [add_comm] at this
      have hA_irr : IsIrreducible A := by
        refine ⟨Nat.mul_pos (by omega) hd_pos, fun i j => (hA_R i j).2, fun i j => ?_⟩
        set r := (e.symm i).1; set u := (e.symm i).2
        set s := (e.symm j).1; set v := (e.symm j).2
        let t : ℕ := (s.val + p - r.val) % p
        have ht : t < p := Nat.mod_lt _ (by omega)
        have hs_mod : s.val = (r.val + t) % p := by
          have hr_lt := r.isLt; have hs_lt := s.isLt
          by_cases hle : r.val ≤ s.val
          · have ht_eq : t = s.val - r.val := by
              change (s.val + p - r.val) % p = s.val - r.val
              rw [show s.val + p - r.val = (s.val - r.val) + p by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [ht_eq, show r.val + (s.val - r.val) = s.val by omega, Nat.mod_eq_of_lt hs_lt]
          · have ht_eq : t = s.val + p - r.val := Nat.mod_eq_of_lt (by omega)
            rw [ht_eq, show r.val + (s.val + p - r.val) = s.val + p by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hs_lt]
        refine ⟨p * mD + t, by nlinarith, ?_⟩
        rw [hA_pow, Matrix.reindex_apply, Matrix.submatrix_apply]
        have hpair_i : e.symm i = (r, u) := rfl
        have hpair_j : e.symm j = (s, v) := rfl
        rw [hpair_i, hpair_j, hAblk_gen mD t ht r s u v]
        simp only [hs_mod, ↓reduceIte]
        split_ifs
        · exact hDm_pos u v
        · exact hDm1_pos u v
      have hA_per : IsIrreducibleOfPeriod p A := by
        refine ⟨hp, hA_irr, fun i => ⟨?_, ?_⟩⟩
        · intro n hn1 hpos
          rw [hA_pow, Matrix.reindex_apply, Matrix.submatrix_apply] at hpos
          set r := (e.symm i).1; set u := (e.symm i).2
          have hdiv := Nat.div_add_mod n p
          have ht : n % p < p := Nat.mod_lt n (by omega)
          have hpos' : 0 < (Ablk ^ (p * (n / p) + n % p)) (r, u) (r, u) := by
            rwa [hdiv]
          rw [hAblk_gen (n / p) (n % p) ht r r u u] at hpos'
          by_cases hmod : r.val = (r.val + n % p) % p
          · have hdvd := dvd_of_add_mod_eq_self (by omega : 0 < p) r.isLt hmod.symm
            exact Nat.dvd_of_mod_eq_zero (Nat.eq_zero_of_dvd_of_lt hdvd ht)
          · simp only [hmod, ↓reduceIte] at hpos'
            linarith
        · intro g hg
          have hpm : g ∣ p * mD := by
            refine hg (p * mD) (by nlinarith) ?_
            rw [hA_pow, Matrix.reindex_apply, Matrix.submatrix_apply]
            have hpair : e.symm i = ((e.symm i).1, (e.symm i).2) := rfl
            rw [hpair, hAblk_pq mD]
            simp only [↓reduceIte]
            exact hDm_pos _ _
          have hpm1 : g ∣ p * (mD + 1) := by
            refine hg (p * (mD + 1)) (by nlinarith) ?_
            rw [hA_pow, Matrix.reindex_apply, Matrix.submatrix_apply]
            have hpair : e.symm i = ((e.symm i).1, (e.symm i).2) := rfl
            rw [hpair, hAblk_pq (mD + 1)]
            simp only [↓reduceIte]
            exact hDm1_pos _ _
          rw [Nat.mul_succ] at hpm1
          exact (Nat.dvd_add_right hpm).mp hpm1
      obtain ⟨cls, hcls_edge, _, hblocks⟩ := cyclic_normal_form A hA_per
      let v0 : Fin (p * d) := e (⟨0, by omega⟩, ⟨0, hd_pos⟩)
      let r0 : Fin p := cls v0
      obtain ⟨_, _, hdet_A⟩ := hblocks r0
      have hsame_cls : ∀ (i : Fin (p * d)), cls i = r0 ↔ (e.symm i).1 = ⟨0, by omega⟩ := by
        intro i
        set r := (e.symm i).1; set u := (e.symm i).2
        have hwalk : 0 < (A ^ (p * mD + r.val)) v0 i := by
          rw [hA_pow, Matrix.reindex_apply, Matrix.submatrix_apply]
          simp only [v0, Equiv.symm_apply_apply]
          have hpair : e.symm i = (r, u) := rfl
          rw [hpair, hAblk_gen mD r.val r.isLt ⟨0, by omega⟩ r ⟨0, hd_pos⟩ u]
          simp [Nat.mod_eq_of_lt r.isLt, r.isLt, hDm_pos]
        have hshift : ∀ (n : ℕ) (a b : Fin (p * d)), 0 < (A ^ n) a b →
            (cls b).val = ((cls a).val + n) % p := by
          intro n
          induction n with
          | zero =>
            intro a b hab
            rw [pow_zero, Matrix.one_apply] at hab
            by_cases h : a = b
            · subst h; simp [Nat.mod_eq_of_lt (cls a).isLt]
            · simp [h] at hab
          | succ n ih =>
            intro a b hab
            rw [pow_succ, Matrix.mul_apply] at hab
            have hex : ∃ l, 0 < (A ^ n) a l * A l b := by
              by_contra hall; push Not at hall
              have h0 : ∑ l, (A ^ n) a l * A l b = 0 :=
                Finset.sum_eq_zero fun l _ =>
                  le_antisymm (hall l) (mul_nonneg (subdiv_matrix_pow_nonneg A (fun x y => (hA_R x y).2) n a l) (hA_R l b).2)
              linarith
            rcases hex with ⟨l, hl⟩
            have h1 : 0 < (A ^ n) a l := by
              by_contra hle; push Not at hle
              rw [le_antisymm hle (subdiv_matrix_pow_nonneg A (fun x y => (hA_R x y).2) n a l), zero_mul] at hl
              linarith
            have h2 : 0 < A l b := by
              by_contra hle; push Not at hle
              rw [le_antisymm hle (hA_R l b).2, mul_zero] at hl
              linarith
            rw [hcls_edge l b h2, ih a l h1, Nat.mod_add_mod, add_assoc]
        have hci := hshift (p * mD + r.val) v0 i hwalk
        have hci' : (cls i).val = (r0.val + r.val) % p := by
          rw [hci]
          change (r0.val + (p * mD + r.val)) % p = (r0.val + r.val) % p
          rw [show r0.val + (p * mD + r.val) = (r0.val + r.val) + p * mD by ring,
            Nat.add_mul_mod_self_left]
        constructor
        · intro heq
          rw [heq] at hci'
          have hdvd := dvd_of_add_mod_eq_self (by omega : 0 < p) r0.isLt hci'.symm
          exact Fin.ext (Nat.eq_zero_of_dvd_of_lt hdvd r.isLt)
        · intro hr0
          have hrv : r.val = 0 := congr_arg Fin.val hr0
          rw [hrv, add_zero, Nat.mod_eq_of_lt r0.isLt] at hci'
          exact Fin.ext hci'
      let Cr0 := { i : Fin (p * d) // cls i = r0 }
      let eCr : Fin d ≃ Cr0 :=
        { toFun := fun u => ⟨e (⟨0, by omega⟩, u), (hsame_cls _).mpr (by simp)⟩
          invFun := fun x => (e.symm x.1).2
          left_inv := fun u => by simp
          right_inv := fun ⟨x, hx⟩ => by
            apply Subtype.ext
            have hfst : (e.symm x).1 = ⟨0, by omega⟩ := (hsame_cls x).mp hx
            calc e (⟨0, by omega⟩, (e.symm x).2) = e (e.symm x) := by rw [← hfst]
              _ = x := Equiv.apply_symm_apply e x }
      let er0 := Fintype.equivFin Cr0
      let perm : Fin d ≃ Fin (Fintype.card Cr0) := eCr.trans er0
      have hDr0_eq : (cyclicBlock A cls r0).submatrix perm perm = Dmat := by
        apply Matrix.ext; intro u v
        change (A ^ p) (er0.symm (er0 (eCr u))).1 (er0.symm (er0 (eCr v))).1 = Dmat u v
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, hA_pow]
        change (Ablk ^ p) (e.symm (e (⟨0, by omega⟩, u))) (e.symm (e (⟨0, by omega⟩, v))) = Dmat u v
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, hAblk_p]
        simp
      have hdet_Dr0 : (charMatRecip (cyclicBlock A cls r0)).det = (charMatRecip Dmat).det := by
        rw [← Matrix.det_submatrix_equiv_self perm (charMatRecip (cyclicBlock A cls r0))]
        congr 1
        apply Matrix.ext; intro u v
        simp only [Matrix.submatrix_apply, charMatRecip, Matrix.sub_apply, Matrix.one_apply,
          Matrix.smul_apply, Matrix.map_apply]
        have h1 : cyclicBlock A cls r0 (perm u) (perm v) = Dmat u v :=
          congr_fun (congr_fun hDr0_eq u) v
        rw [h1]
        by_cases h : u = v
        · subst h; simp only [↓reduceIte]
        · simp only [h, perm.injective.ne h, ↓reduceIte]
      refine ⟨p * d, A, hA_R, hA_per, ?_⟩
      rw [hasNonzeroSpectrum_iff_det_charMatRecip A Γ h_nz, hdet_A, hdet_Dr0,
        Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X,
        (hasNonzeroSpectrum_iff_det_charMatRecip Dmat Λ hΛ_nz).mp hD_spec, hq_eq]

/-! ### Part 4: Corollary 3.1 (Arbitrary nonnegative matrices over `R ≠ ℤ`) -/

private lemma exists_scc_topological_order {V : Type*} [Fintype V] [DecidableEq V]
    (Reach : V → V → Prop) [DecidableRel Reach]
    (hrefl : ∀ v, Reach v v)
    (htrans : ∀ a b c, Reach a b → Reach b c → Reach a c) :
    ∃ (r : ℕ) (lbl : V → Fin r),
      (∀ i j : V, lbl i = lbl j ↔ Reach i j ∧ Reach j i) ∧
      (∀ i j : V, Reach i j → lbl i ≤ lbl j) ∧
      (∀ c : Fin r, ∃ i : V, lbl i = c) := by
  suffices h : ∀ (n : ℕ) (S : Finset V), S.card = n →
      ∃ (r : ℕ) (lbl : { v : V // v ∈ S } → Fin r),
        (∀ i j, lbl i = lbl j ↔ Reach i.1 j.1 ∧ Reach j.1 i.1) ∧
        (∀ i j, Reach i.1 j.1 → lbl i ≤ lbl j) ∧
        (∀ c : Fin r, ∃ i, lbl i = c) by
    obtain ⟨r, lbl, heq, hle, hsurj⟩ := h (Fintype.card V) Finset.univ rfl
    refine ⟨r, fun v => lbl ⟨v, Finset.mem_univ v⟩,
      fun i j => heq ⟨i, _⟩ ⟨j, _⟩,
      fun i j hij => hle ⟨i, _⟩ ⟨j, _⟩ hij,
      fun c => let ⟨⟨i, _⟩, hi⟩ := hsurj c; ⟨i, hi⟩⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hScard
    by_cases hSe : S = ∅
    · subst hSe
      exact ⟨0, fun ⟨_, hv⟩ => (Finset.notMem_empty _ hv).elim,
        fun ⟨_, hv⟩ => (Finset.notMem_empty _ hv).elim,
        fun ⟨_, hv⟩ => (Finset.notMem_empty _ hv).elim,
        fun c => Fin.elim0 c⟩
    · have hex_src : ∃ x ∈ S, ∀ y ∈ S, Reach y x → Reach x y := by
        have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSe
        obtain ⟨x, hxS, hxmin⟩ :=
          Finset.exists_min_image S (fun v => (S.filter (fun y => Reach y v)).card) hSne
        refine ⟨x, hxS, fun y hyS hyx => ?_⟩
        have hsub : S.filter (fun z => Reach z y) ⊆ S.filter (fun z => Reach z x) := by
          intro z hz
          rw [Finset.mem_filter] at hz ⊢
          exact ⟨hz.1, htrans z y x hz.2 hyx⟩
        have hcard_eq : (S.filter (fun z => Reach z y)).card =
            (S.filter (fun z => Reach z x)).card :=
          le_antisymm (Finset.card_le_card hsub) (hxmin y hyS)
        have hset_eq : S.filter (fun z => Reach z y) = S.filter (fun z => Reach z x) :=
          Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
        have hx_in : x ∈ S.filter (fun z => Reach z y) := by
          rw [hset_eq, Finset.mem_filter]
          exact ⟨hxS, hrefl x⟩
        exact (Finset.mem_filter.mp hx_in).2
      rcases hex_src with ⟨x, hxS, hx_src⟩
      let C0 : Finset V := S.filter (fun y => Reach x y ∧ Reach y x)
      let S' : Finset V := S \ C0
      have hxC0 : x ∈ C0 := Finset.mem_filter.mpr ⟨hxS, hrefl x, hrefl x⟩
      have hS'_card : S'.card < n := by
        rw [← hScard]
        refine Finset.card_lt_card ?_
        rw [Finset.ssubset_iff_of_subset Finset.sdiff_subset]
        exact ⟨x, hxS, by simp [hxC0]⟩
      obtain ⟨r', lbl', heq', hle', hsurj'⟩ := ih S'.card hS'_card S' rfl
      refine ⟨r' + 1, fun v =>
        if hv : v.1 ∈ C0 then 0
        else (lbl' ⟨v.1, Finset.mem_sdiff.mpr ⟨v.2, hv⟩⟩).succ, ?_, ?_, ?_⟩
      · intro i j
        by_cases hi : i.1 ∈ C0 <;> by_cases hj : j.1 ∈ C0
        · simp only [hi, hj, ↓reduceDIte, true_iff]
          have hi' := (Finset.mem_filter.mp hi).2
          have hj' := (Finset.mem_filter.mp hj).2
          exact ⟨htrans _ _ _ hi'.2 hj'.1, htrans _ _ _ hj'.2 hi'.1⟩
        · simp only [hi, hj, ↓reduceDIte]
          constructor
          · intro h0; exact absurd h0.symm (Fin.succ_ne_zero _)
          · rintro ⟨hij, hji⟩
            have hi' := (Finset.mem_filter.mp hi).2
            exact absurd (Finset.mem_filter.mpr ⟨j.2, htrans _ _ _ hi'.1 hij,
              htrans _ _ _ hji hi'.2⟩) hj
        · simp only [hi, hj, ↓reduceDIte]
          constructor
          · intro h0; exact absurd h0 (Fin.succ_ne_zero _)
          · rintro ⟨hij, hji⟩
            have hj' := (Finset.mem_filter.mp hj).2
            exact absurd (Finset.mem_filter.mpr ⟨i.2, htrans _ _ _ hj'.1 hji,
              htrans _ _ _ hij hj'.2⟩) hi
        · simp only [hi, hj, ↓reduceDIte]
          rw [Fin.succ_inj]
          exact heq' ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, hi⟩⟩ ⟨j.1, Finset.mem_sdiff.mpr ⟨j.2, hj⟩⟩
      · intro i j hij
        by_cases hi : i.1 ∈ C0 <;> by_cases hj : j.1 ∈ C0
        · simp [hi, hj]
        · simp [hi, hj]
        · exfalso
          have hj' := (Finset.mem_filter.mp hj).2
          have hix : Reach i.1 x := htrans _ _ _ hij hj'.2
          have hxi : Reach x i.1 := hx_src i.1 i.2 hix
          exact hi (Finset.mem_filter.mpr ⟨i.2, hxi, hix⟩)
        · simp only [hi, hj, ↓reduceDIte]
          exact Fin.succ_le_succ_iff.mpr
            (hle' ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, hi⟩⟩ ⟨j.1, Finset.mem_sdiff.mpr ⟨j.2, hj⟩⟩ hij)
      · intro c
        refine Fin.cases ?_ ?_ c
        · exact ⟨⟨x, hxS⟩, by simp [hxC0]⟩
        · intro c'
          obtain ⟨⟨v, hv'⟩, hvc⟩ := hsurj' c'
          have hvS : v ∈ S := (Finset.mem_sdiff.mp hv').1
          have hvC0 : v ∉ C0 := (Finset.mem_sdiff.mp hv').2
          exact ⟨⟨v, hvS⟩, by simp [hvC0, hvc]⟩

/-- Full Corollary 3.1: arbitrary nonnegative matrices over `R ≠ ℤ`. -/
theorem corollary_3_1_nonneg_proved (R : Subring ℝ) (hR : R ≠ ⊥)
    {k : ℕ} (Γ : Fin k → ℂ) (h_nz : ∀ j : Fin k, Γ j ≠ 0) :
    (∃ (D : ℕ) (A : Matrix (Fin D) (Fin D) ℝ),
      0 < D ∧ MatrixOverRNonneg R A ∧ HasNonzeroSpectrum A Γ) ↔
    SatisfiesNonnegPartition R Γ := by
  constructor
  · rintro ⟨D, A, hD, hA_R, hspec⟩
    have hnn : ∀ i j : Fin D, 0 ≤ A i j := fun i j => (hA_R i j).2
    let Reach : Fin D → Fin D → Prop := fun i j => i = j ∨ ∃ m : ℕ, 1 ≤ m ∧ 0 < (A ^ m) i j
    classical
    have hrefl : ∀ v, Reach v v := fun v => Or.inl rfl
    have htrans : ∀ a b c, Reach a b → Reach b c → Reach a c := by
      intro a b c hab hbc
      rcases hab with rfl | ⟨m1, hm1, h1⟩
      · exact hbc
      · rcases hbc with rfl | ⟨m2, hm2, h2⟩
        · exact Or.inr ⟨m1, hm1, h1⟩
        · exact Or.inr ⟨m1 + m2, by omega, matrix_pow_pos_mul A hnn h1 h2⟩
    obtain ⟨numSCC, lbl, hscc_eq, hscc_le, hscc_surj⟩ :=
      exists_scc_topological_order Reach hrefl htrans
    have htri : ∀ i j : Fin D, lbl j < lbl i → charMatRecip A i j = 0 := by
      intro i j hij
      have hne : i ≠ j := fun h => by subst h; exact lt_irrefl _ hij
      have hA0 : A i j = 0 := by
        by_contra hnz
        have hpos : 0 < A i j := lt_of_le_of_ne (hnn i j) (Ne.symm hnz)
        have hle := hscc_le i j (Or.inr ⟨1, le_rfl, by simpa using hpos⟩)
        exact absurd hij (not_lt.mpr hle)
      simp [charMatRecip, hne, hA0]
    have hdet_prod := det_of_blockUpperTriangular numSCC lbl (charMatRecip A) htri
    let Sc (c : Fin numSCC) := { i : Fin D // lbl i = c }
    let ec (c : Fin numSCC) := Fintype.equivFin (Sc c)
    let Ac (c : Fin numSCC) : Matrix (Fin (Fintype.card (Sc c))) (Fin (Fintype.card (Sc c))) ℝ :=
      fun a b => A ((ec c).symm a).1 ((ec c).symm b).1
    have hAc_R : ∀ c, MatrixOverRNonneg R (Ac c) := fun c a b => hA_R _ _
    have hAc_det : ∀ c,
        ((charMatRecip A).submatrix (Subtype.val : Sc c → Fin D) Subtype.val).det =
          (charMatRecip (Ac c)).det := by
      intro c
      rw [← Matrix.det_submatrix_equiv_self (ec c).symm]
      congr 1
      apply Matrix.ext; intro a b
      simp only [Matrix.submatrix_apply, charMatRecip, Matrix.sub_apply, Matrix.one_apply,
        Matrix.smul_apply, Matrix.map_apply, Ac]
      by_cases h : a = b
      · subst h; simp only [↓reduceIte]; rfl
      · have hne : ((ec c).symm a).1 ≠ ((ec c).symm b).1 := fun heq =>
          h ((ec c).symm.injective (Subtype.ext heq))
        simp only [h, hne, ↓reduceIte]; rfl
    have hAc_dichot : ∀ c : Fin numSCC,
        IsIrreducible (Ac c) ∨ (charMatRecip (Ac c)).det = 1 := by
      intro c
      obtain ⟨v0, hv0⟩ := hscc_surj c
      have hcard_pos : 0 < Fintype.card (Sc c) := Fintype.card_pos_iff.mpr ⟨⟨v0, hv0⟩⟩
      have hwalk_inside : ∀ (n : ℕ) (a b : Fin (Fintype.card (Sc c))),
          (Ac c ^ n) a b = (A ^ n) ((ec c).symm a).1 ((ec c).symm b).1 := by
        intro n
        induction n with
        | zero =>
          intro a b
          simp only [pow_zero, Matrix.one_apply]
          by_cases h : a = b
          · subst h; simp
          · have hne : ((ec c).symm a).1 ≠ ((ec c).symm b).1 := fun heq =>
              h ((ec c).symm.injective (Subtype.ext heq))
            simp [h, hne]
        | succ n ih =>
          intro a b
          rw [pow_succ, Matrix.mul_apply, pow_succ, Matrix.mul_apply]
          simp_rw [ih]
          have h1 := Equiv.sum_comp (ec c).symm (fun l : Sc c =>
            (A ^ n) ((ec c).symm a).1 l.1 * A l.1 ((ec c).symm b).1)
          rw [h1]
          symm
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin D => lbl j = c)]
          have hrest0 : ∑ j ∈ Finset.univ.filter (fun j : Fin D => ¬ lbl j = c),
              (A ^ n) ((ec c).symm a).1 j * A j ((ec c).symm b).1 = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            by_cases h1 : (A ^ n) ((ec c).symm a).1 j = 0
            · rw [h1, zero_mul]
            · by_cases h2 : A j ((ec c).symm b).1 = 0
              · rw [h2, mul_zero]
              · exfalso
                have hpos1 : 0 < (A ^ n) ((ec c).symm a).1 j :=
                  lt_of_le_of_ne (subdiv_matrix_pow_nonneg A hnn n _ _) (Ne.symm h1)
                have hpos2 : 0 < A j ((ec c).symm b).1 :=
                  lt_of_le_of_ne (hnn _ _) (Ne.symm h2)
                have hle1 : lbl ((ec c).symm a).1 ≤ lbl j := by
                  by_cases hn0 : n = 0
                  · subst hn0; rw [pow_zero, Matrix.one_apply] at hpos1
                    by_cases he : ((ec c).symm a).1 = j
                    · rw [he]
                    · simp [he] at hpos1
                  · exact hscc_le _ _ (Or.inr ⟨n, by omega, hpos1⟩)
                have hle2 : lbl j ≤ lbl ((ec c).symm b).1 :=
                  hscc_le _ _ (Or.inr ⟨1, le_rfl, by simpa using hpos2⟩)
                rw [((ec c).symm a).2] at hle1
                rw [((ec c).symm b).2] at hle2
                exact (Finset.mem_filter.mp hj).2 (le_antisymm hle2 hle1)
          rw [hrest0, add_zero]
          refine Finset.sum_bij (fun j hj => ⟨j, (Finset.mem_filter.mp hj).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => congr_arg Subtype.val h)
            (fun l _ => ⟨l.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.2⟩, rfl⟩)
            (fun _ _ => rfl)
      by_cases htriv : Fintype.card (Sc c) = 1 ∧
          ∀ a : Fin (Fintype.card (Sc c)), Ac c a a = 0
      · right
        rcases htriv with ⟨hcard1, hdiag0⟩
        have hzero : Ac c = 0 := by
          apply Matrix.ext; intro a b
          have hab : a = b := Fin.ext (by omega)
          subst hab; exact hdiag0 a
        have hcm : charMatRecip (Ac c) = 1 := by simp [charMatRecip, hzero]
        rw [hcm, Matrix.det_one]
      · left
        refine ⟨hcard_pos, fun a b => (hAc_R c a b).2, fun a b => ?_⟩
        by_cases hab : a = b
        · subst hab
          by_cases hcard1 : Fintype.card (Sc c) = 1
          · have hne0 : Ac c a a ≠ 0 := by
              intro h0
              apply htriv
              refine ⟨hcard1, fun x => ?_⟩
              have hxa : x = a := Fin.ext (by omega)
              rwa [hxa]
            exact ⟨1, le_rfl, by simpa using lt_of_le_of_ne (hAc_R c a a).2 (Ne.symm hne0)⟩
          · have hex_b : ∃ b : Fin (Fintype.card (Sc c)), b ≠ a := by
              by_cases ha0 : a.val = 0
              · exact ⟨⟨1, by omega⟩, fun h => by
                  have hv := congr_arg Fin.val h; simp only at hv; omega⟩
              · exact ⟨⟨0, hcard_pos⟩, fun h => by
                  have hv := congr_arg Fin.val h; simp only at hv; omega⟩
            rcases hex_b with ⟨b, hba⟩
            have hsame : Reach ((ec c).symm a).1 ((ec c).symm b).1 ∧
                Reach ((ec c).symm b).1 ((ec c).symm a).1 :=
              (hscc_eq _ _).mp (((ec c).symm a).2.trans ((ec c).symm b).2.symm)
            have hne_v : ((ec c).symm a).1 ≠ ((ec c).symm b).1 := fun h =>
              hba ((ec c).symm.injective (Subtype.ext h)).symm
            rcases hsame.1 with h | ⟨m1, hm1, h1⟩
            · exact absurd h hne_v
            · rcases hsame.2 with h | ⟨m2, hm2, h2⟩
              · exact absurd h.symm hne_v
              · refine ⟨m1 + m2, by omega, ?_⟩
                rw [hwalk_inside]
                exact matrix_pow_pos_mul A hnn h1 h2
        · have hsame : Reach ((ec c).symm a).1 ((ec c).symm b).1 ∧
              Reach ((ec c).symm b).1 ((ec c).symm a).1 :=
            (hscc_eq _ _).mp (((ec c).symm a).2.trans ((ec c).symm b).2.symm)
          have hne_v : ((ec c).symm a).1 ≠ ((ec c).symm b).1 := fun h =>
            hab ((ec c).symm.injective (Subtype.ext h))
          rcases hsame.1 with h | ⟨m1, hm1, h1⟩
          · exact absurd h hne_v
          · refine ⟨m1, hm1, ?_⟩
            rw [hwalk_inside]
            exact h1
    let irrSet : Finset (Fin numSCC) := Finset.univ.filter (fun c => IsIrreducible (Ac c))
    let r : ℕ := irrSet.card
    let eIrr : Fin r ≃ irrSet := (Fintype.equivFinOfCardEq (Fintype.card_coe irrSet)).symm
    have hblock_spec : ∀ s : Fin r, ∃ (p : ℕ) (ms : ℕ) (Γs : Fin ms → ℂ),
        SatisfiesPeriodicBH R p Γs ∧
        (charMatRecip (Ac (eIrr s).1)).det.map Complex.ofRealHom = qPoly Γs := by
      intro s
      have hirr : IsIrreducible (Ac (eIrr s).1) := (Finset.mem_filter.mp (eIrr s).2).2
      obtain ⟨ps, hper_s⟩ := exists_period_of_isIrreducible (Ac (eIrr s).1) hirr
      obtain ⟨ms, Γs, hspec_s⟩ := exists_nonzeroSpectrum_of_matrix (Ac (eIrr s).1)
      have hperBH := theorem_3_necessity R ps (Ac (eIrr s).1) Γs (hAc_R _) hper_s hspec_s
      exact ⟨ps, ms, Γs, hperBH,
        (hasNonzeroSpectrum_iff_det_charMatRecip _ _ hspec_s.1).mp hspec_s⟩
    choose ps ms Γs hperBH hdet_s using hblock_spec
    have hq_prod : qPoly Γ = ∏ s : Fin r, qPoly (Γs s) := by
      have h1 := (hasNonzeroSpectrum_iff_det_charMatRecip A Γ h_nz).mp hspec
      rw [← h1, hdet_prod]
      simp_rw [hAc_det]
      rw [Polynomial.map_prod]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun c : Fin numSCC => IsIrreducible (Ac c))]
      have htriv_prod : ∏ c ∈ Finset.univ.filter (fun c : Fin numSCC => ¬ IsIrreducible (Ac c)),
          (charMatRecip (Ac c)).det.map Complex.ofRealHom = 1 := by
        refine Finset.prod_eq_one fun c hc => ?_
        have hnot : ¬ IsIrreducible (Ac c) := (Finset.mem_filter.mp hc).2
        rcases hAc_dichot c with hirr | hdet1
        · exact absurd hirr hnot
        · rw [hdet1, Polynomial.map_one]
      rw [htriv_prod, mul_one]
      have hbij : ∏ c ∈ irrSet, (charMatRecip (Ac c)).det.map Complex.ofRealHom =
          ∏ s : Fin r, (charMatRecip (Ac (eIrr s).1)).det.map Complex.ofRealHom := by
        rw [← Finset.prod_attach irrSet]
        exact (Equiv.prod_comp eIrr (fun x : irrSet =>
          (charMatRecip (Ac x.1)).det.map Complex.ofRealHom)).symm
      rw [hbij]
      exact Finset.prod_congr rfl fun s _ => hdet_s s
    have hsum_ms : ∑ s : Fin r, ms s = k := by
      have hdegL : (qPoly Γ).natDegree = k := qPoly_natDegree_of_ne_zero h_nz
      have hdegR : (∏ s : Fin r, qPoly (Γs s)).natDegree = ∑ s : Fin r, ms s := by
        rw [Polynomial.natDegree_prod _ _ (fun s _ => by
          intro h0
          have h1 := congr_arg (fun f => f.coeff 0) h0
          rw [Polynomial.coeff_zero_eq_eval_zero] at h1
          simp [qPoly, Polynomial.eval_prod] at h1)]
        refine Finset.sum_congr rfl fun s _ => qPoly_natDegree_of_ne_zero (hperBH s).2.2.1
      rw [hq_prod, hdegR] at hdegL
      exact hdegL
    have hp_prod : pPoly Γ = ∏ s : Fin r, pPoly (Γs s) := by
      have heq_nz : ∀ w : ℂ, w ≠ 0 → (pPoly Γ).eval w = (∏ s : Fin r, pPoly (Γs s)).eval w := by
        intro w hw
        have hw' : w⁻¹ ≠ 0 := inv_ne_zero hw
        have h1 := eval_qPoly_eq_pow_mul_eval_pPoly le_rfl Γ w⁻¹ hw'
        rw [Nat.sub_self, pow_zero, one_mul, inv_inv] at h1
        have h2 : ∀ s : Fin r, (qPoly (Γs s)).eval w⁻¹ = (w⁻¹) ^ (ms s) * (pPoly (Γs s)).eval w := by
          intro s
          have := eval_qPoly_eq_pow_mul_eval_pPoly le_rfl (Γs s) w⁻¹ hw'
          rwa [Nat.sub_self, pow_zero, one_mul, inv_inv] at this
        have h3 := congr_arg (Polynomial.eval w⁻¹) hq_prod
        rw [h1, Polynomial.eval_prod] at h3
        simp_rw [h2] at h3
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum_ms,
          ← Polynomial.eval_prod] at h3
        exact mul_left_cancel₀ (pow_ne_zero k hw') h3
      set P := pPoly Γ - ∏ s : Fin r, pPoly (Γs s)
      have hP0 : P = 0 := by
        by_contra hP
        have hfin : (P.roots.toFinset : Set ℂ).Finite := Finset.finite_toSet _
        have hinf : (Set.univ \ ({0} : Set ℂ)).Infinite :=
          Set.infinite_univ.sdiff (Set.finite_singleton 0)
        have hsub : (Set.univ \ ({0} : Set ℂ)) ⊆ (P.roots.toFinset : Set ℂ) := by
          intro w hw
          simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP,
            Polynomial.IsRoot.def, P, Polynomial.eval_sub, heq_nz w hw.2, sub_self]
        exact hinf (hfin.subset hsub)
      exact sub_eq_zero.mp hP0
    let Sig := Σ s : Fin r, Fin (ms s)
    let fSig : Sig → ℂ := fun x => Γs x.1 x.2
    have hroots_L : (pPoly Γ).roots = Finset.univ.val.map Γ := by
      unfold pPoly
      have hne : (∏ j : Fin k, (Polynomial.X - Polynomial.C (Γ j))) ≠ 0 :=
        (Polynomial.monic_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)).ne_zero
      rw [Polynomial.roots_prod _ _ hne]
      simp [Polynomial.roots_X_sub_C]
    have hroots_R : (∏ s : Fin r, pPoly (Γs s)).roots =
        (Finset.univ : Finset Sig).val.map fSig := by
      have hprod_eq : ∏ s : Fin r, pPoly (Γs s) =
          ∏ x : Sig, (Polynomial.X - Polynomial.C (fSig x)) := by
        unfold pPoly
        exact (Fintype.prod_sigma (fun x : Sig => Polynomial.X - Polynomial.C (fSig x))).symm
      rw [hprod_eq]
      have hne : (∏ x : Sig, (Polynomial.X - Polynomial.C (fSig x))) ≠ 0 :=
        (Polynomial.monic_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)).ne_zero
      rw [Polynomial.roots_prod _ _ hne]
      simp [Polynomial.roots_X_sub_C]
    have hms_eq : (Finset.univ : Finset Sig).val.map fSig = Finset.univ.val.map Γ := by
      rw [← hroots_R, ← hroots_L, hp_prod]
    have hcard_fib : ∀ z : ℂ,
        Fintype.card { x : Sig // fSig x = z } = Fintype.card { j : Fin k // Γ j = z } := by
      intro z
      have hcnt := congr_arg (Multiset.count z) hms_eq
      rw [Multiset.count_map, Multiset.count_map] at hcnt
      simp only [Fintype.card_subtype]
      have h1 : (Finset.univ.filter (fun x : Sig => fSig x = z)).card =
          Multiset.card (Multiset.filter (fun x => z = fSig x) Finset.univ.val) := by
        rw [Finset.card_def, Finset.filter_val]
        congr 1; exact Multiset.filter_congr fun _ _ => eq_comm
      have h2 : (Finset.univ.filter (fun j : Fin k => Γ j = z)).card =
          Multiset.card (Multiset.filter (fun j => z = Γ j) Finset.univ.val) := by
        rw [Finset.card_def, Finset.filter_val]
        congr 1; exact Multiset.filter_congr fun _ _ => eq_comm
      rw [h1, h2]
      exact hcnt
    let eFib : ∀ z : ℂ, { x : Sig // fSig x = z } ≃ { j : Fin k // Γ j = z } :=
      fun z => Fintype.equivOfCardEq (hcard_fib z)
    let e : Sig ≃ Fin k :=
      (Equiv.sigmaFiberEquiv fSig).symm.trans
        ((Equiv.sigmaCongrRight eFib).trans (Equiv.sigmaFiberEquiv Γ))
    refine ⟨r, ms, ps, Γs, e, fun x => ?_, hperBH⟩
    have h1 : e x = (eFib (fSig x) ⟨x, rfl⟩).1 := rfl
    rw [h1]
    exact (eFib (fSig x) ⟨x, rfl⟩).2
  · rintro ⟨r, ms, ps, Γs, e, he_eq, hperBH⟩
    by_cases hr0 : r = 0
    · subst hr0
      have hk0 : k = 0 := by
        by_contra h
        have ⟨x, _⟩ := e.surjective ⟨0, by omega⟩
        exact Fin.elim0 x.1
      subst hk0
      refine ⟨1, 0, by omega, fun _ _ => ⟨R.zero_mem, le_refl 0⟩, ?_⟩
      rw [hasNonzeroSpectrum_iff_det_charMatRecip _ _ h_nz]
      have hcm : charMatRecip (0 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by simp [charMatRecip]
      rw [hcm, Matrix.det_one, Polynomial.map_one]
      simp [qPoly]
    · have hreal : ∀ s : Fin r, ∃ (Ds : ℕ) (As : Matrix (Fin Ds) (Fin Ds) ℝ),
          MatrixOverRNonneg R As ∧ IsIrreducibleOfPeriod (ps s) As ∧ HasNonzeroSpectrum As (Γs s) := by
        intro s
        have h := hperBH s
        exact (theorem_3_irreducible_periodic_proved R hR (ps s) h.1 (Γs s) h.2.1 h.2.2.1).mpr h
      choose Ds As hAs_R hAs_per hAs_spec using hreal
      let V := Σ s : Fin r, Fin (Ds s)
      let Dtot : ℕ := Fintype.card V
      let eV : V ≃ Fin Dtot := Fintype.equivFin V
      have hD_pos : 0 < Dtot := by
        have hs0 : 0 < r := by omega
        have hDs0 : 0 < Ds ⟨0, hs0⟩ := (hAs_per ⟨0, hs0⟩).2.1.1
        exact Fintype.card_pos_iff.mpr ⟨⟨⟨0, hs0⟩, ⟨0, hDs0⟩⟩⟩
      let Ablk : Matrix V V ℝ := fun x y =>
        if h : x.1 = y.1 then As x.1 x.2 (h ▸ y.2) else 0
      let A : Matrix (Fin Dtot) (Fin Dtot) ℝ := Ablk.reindex eV eV
      have hA_R : MatrixOverRNonneg R A := by
        intro i j
        change RNonneg R (Ablk (eV.symm i) (eV.symm j))
        dsimp only [Ablk]
        split_ifs with h
        · exact hAs_R _ _ _
        · exact ⟨R.zero_mem, le_refl 0⟩
      refine ⟨Dtot, A, hD_pos, hA_R, ?_⟩
      rw [hasNonzeroSpectrum_iff_det_charMatRecip A Γ h_nz]
      have hdet_A : (charMatRecip A).det = ∏ s : Fin r, (charMatRecip (As s)).det := by
        have hre : (charMatRecip A).det = ((charMatRecip A).submatrix eV eV).det :=
          (Matrix.det_submatrix_equiv_self eV (charMatRecip A)).symm
        rw [hre]
        let lbl : V → Fin r := fun x => x.1
        have htri : ∀ x y : V, lbl y < lbl x → (charMatRecip A).submatrix eV eV x y = 0 := by
          intro x y hxy
          have hne_s : x.1 ≠ y.1 := ne_of_gt hxy
          have hne : eV x ≠ eV y := eV.injective.ne (fun h => hne_s (congr_arg Sigma.fst h))
          have hA_xy : A (eV x) (eV y) = 0 := by
            change Ablk (eV.symm (eV x)) (eV.symm (eV y)) = 0
            simp [Ablk, hne_s]
          simp [charMatRecip, hne, hA_xy]
        rw [det_of_blockUpperTriangular r lbl ((charMatRecip A).submatrix eV eV) htri]
        refine Finset.prod_congr rfl fun s _ => ?_
        let es : Fin (Ds s) ≃ { x : V // lbl x = s } :=
          { toFun := fun j => ⟨⟨s, j⟩, rfl⟩
            invFun := fun ⟨⟨s', j⟩, hs'⟩ => hs' ▸ j
            left_inv := fun _ => rfl
            right_inv := fun ⟨⟨s', j⟩, hs'⟩ => by subst hs'; rfl }
        rw [← Matrix.det_submatrix_equiv_self es]
        congr 1
        apply Matrix.ext; intro a b
        have hA_ab : A (eV ⟨s, a⟩) (eV ⟨s, b⟩) = As s a b := by
          change Ablk (eV.symm (eV ⟨s, a⟩)) (eV.symm (eV ⟨s, b⟩)) = As s a b
          simp [Ablk]
        simp only [Matrix.submatrix_apply, charMatRecip, Matrix.sub_apply, Matrix.one_apply,
          Matrix.smul_apply, Matrix.map_apply, es, Equiv.coe_fn_mk, hA_ab]
        by_cases h : a = b
        · subst h; simp only [↓reduceIte]
        · have hne : eV ⟨s, a⟩ ≠ eV ⟨s, b⟩ := eV.injective.ne (fun heq => by
            injection heq with _ hj; exact h hj)
          simp only [h, hne, ↓reduceIte]
      rw [hdet_A, Polynomial.map_prod]
      have hprod_q : ∏ s : Fin r, (charMatRecip (As s)).det.map Complex.ofRealHom =
          ∏ s : Fin r, qPoly (Γs s) :=
        Finset.prod_congr rfl fun s _ =>
          (hasNonzeroSpectrum_iff_det_charMatRecip (As s) (Γs s) (hperBH s).2.2.1).mp (hAs_spec s)
      rw [hprod_q]
      unfold qPoly
      let Sig := Σ s : Fin r, Fin (ms s)
      rw [← Fintype.prod_sigma (fun x : Sig => 1 - Polynomial.C (Γs x.1 x.2) * Polynomial.X)]
      rw [← Equiv.prod_comp e (fun j : Fin k => 1 - Polynomial.C (Γ j) * Polynomial.X)]
      exact Finset.prod_congr rfl fun x _ => by rw [he_eq x]

/-! ### Part 5: Corollary 3.2 (All-dimension `R_+`-state-splitting & `ℤ`-rigidity) -/

/-- One-step `R_+`-state-splitting: lifts any `d × d` realization (`0 < d`) over `R_≥0` (`R ≠ ℤ`)
to a `(d + 1) × (d + 1)` realization over `R_≥0` with identical nonzero spectrum, preserving
both primitivity and irreducibility of period `p`. -/
private lemma state_split_one_step (R : Subring ℝ) (hR : R ≠ ⊥)
    {k d : ℕ} (hd : 0 < d) (Γ : Fin k → ℂ) (A : Matrix (Fin d) (Fin d) ℝ)
    (hA_R : MatrixOverRNonneg R A) (hA_spec : HasNonzeroSpectrum A Γ) :
    ∃ B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ,
      MatrixOverRNonneg R B ∧
      HasNonzeroSpectrum B Γ ∧
      (IsPrimitive A → IsPrimitive B) ∧
      (∀ p : ℕ, IsIrreducibleOfPeriod p A → IsIrreducibleOfPeriod p B) := by
  obtain ⟨u, ⟨huR, hu_pos⟩, _, hu_lt⟩ :=
    lemma_2_1_dense_proved R hR (1 / 4) (3 / 4) (by norm_num) (by norm_num)
  have hu1_pos : 0 < 1 - u := by linarith
  have hu1_R : 1 - u ∈ R := R.sub_mem R.one_mem huR
  let i0 : Fin d := ⟨0, hd⟩
  let π : Fin (d + 1) → Fin d := fun i =>
    if hi : i.val < d then ⟨i.val, hi⟩ else i0
  let cw : Fin (d + 1) → ℝ := fun j =>
    if j.val = 0 then u
    else if j.val = d then 1 - u
    else 1
  have hcw_pos : ∀ j : Fin (d + 1), 0 < cw j := fun j => by
    dsimp only [cw]; split_ifs <;> linarith
  have hcw_R : ∀ j : Fin (d + 1), RNonneg R (cw j) := fun j => by
    dsimp only [cw]; split_ifs
    · exact ⟨huR, le_of_lt hu_pos⟩
    · exact ⟨hu1_R, le_of_lt hu1_pos⟩
    · exact ⟨R.one_mem, by norm_num⟩
  let Rmat : Matrix (Fin (d + 1)) (Fin d) ℝ := fun i l => if π i = l then 1 else 0
  let Smat : Matrix (Fin d) (Fin (d + 1)) ℝ := fun l j => if l = π j then cw j else 0
  have hSR : Smat * Rmat = 1 := by
    apply Matrix.ext; intro a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases ha : a = i0
    · subst ha
      let j0 : Fin (d + 1) := ⟨0, by omega⟩
      let jd : Fin (d + 1) := ⟨d, by omega⟩
      have hj0d : j0 ≠ jd := fun h => by have := congr_arg Fin.val h; simp [j0, jd] at this; omega
      have hterm : ∀ j : Fin (d + 1), j ≠ j0 ∧ j ≠ jd → Smat i0 j * Rmat j b = 0 := by
        intro j ⟨h1, h2⟩
        have hπ_ne : i0 ≠ π j := by
          intro heq
          have hj_lt : j.val < d := by
            have := j.isLt
            have hne_d : j.val ≠ d := fun h => h2 (Fin.ext h)
            omega
          have hval : (π j).val = j.val := by simp [π, hj_lt]
          have : j.val = 0 := by rw [← hval, ← heq]
          exact h1 (Fin.ext this)
        simp [Smat, hπ_ne]
      rw [Finset.sum_eq_add j0 jd hj0d (fun j _ hj => hterm j hj)
        (fun h => absurd (Finset.mem_univ j0) h) (fun h => absurd (Finset.mem_univ jd) h)]
      have hπ0 : π j0 = i0 := by ext; simp [π, j0, i0, hd]
      have hπd : π jd = i0 := by ext; simp [π, jd, i0]
      have hcw0 : cw j0 = u := by simp [cw, j0]
      have hcwd : cw jd = 1 - u := by simp [cw, jd, show d ≠ 0 by omega]
      simp only [Smat, Rmat, hπ0, hπd, hcw0, hcwd, ↓reduceIte]
      by_cases hb : i0 = b <;> simp [hb]
    · let ja : Fin (d + 1) := ⟨a.val, by omega⟩
      rw [Finset.sum_eq_single ja]
      · have hπa : π ja = a := by ext; simp [π, ja, a.isLt]
        have ha_ne0 : a.val ≠ 0 := fun h => ha (Fin.ext h)
        have ha_ned : a.val ≠ d := ne_of_lt a.isLt
        have hcwa : cw ja = 1 := by simp [cw, ja, ha_ne0, ha_ned]
        simp only [Smat, Rmat, hπa, hcwa, ↓reduceIte]
        by_cases hb : a = b <;> simp [hb]
      · intro j _ hja
        have hπ_ne : a ≠ π j := by
          intro heq
          by_cases hj : j.val < d
          · have hval : (π j).val = j.val := by simp [π, hj]
            exact hja (Fin.ext (by rw [← hval, ← heq]))
          · have hπj : π j = i0 := by simp [π, hj]
            rw [hπj] at heq
            exact ha heq
        simp [Smat, hπ_ne]
      · intro h; exact absurd (Finset.mem_univ ja) h
  let B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Rmat * A * Smat
  have hB_pow_mat : ∀ m : ℕ, 1 ≤ m → B ^ m = Rmat * A ^ m * Smat := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; simp [B]
      · rw [pow_succ, ih (by omega)]
        calc Rmat * A ^ m * Smat * (Rmat * A * Smat)
            = Rmat * A ^ m * (Smat * Rmat) * A * Smat := by simp [Matrix.mul_assoc]
          _ = Rmat * A ^ (m + 1) * Smat := by rw [hSR, Matrix.mul_one, pow_succ]; simp [Matrix.mul_assoc]
  have hB_pow_entry : ∀ (m : ℕ), 1 ≤ m → ∀ (i j : Fin (d + 1)),
      (B ^ m) i j = (A ^ m) (π i) (π j) * cw j := by
    intro m hm i j
    rw [hB_pow_mat m hm, Matrix.mul_apply]
    have hRAS : ∀ l : Fin d, (Rmat * A ^ m) i l = (A ^ m) (π i) l := fun l => by
      rw [Matrix.mul_apply]
      rw [Finset.sum_eq_single (π i)]
      · simp [Rmat]
      · intro x _ hne; simp [Rmat, Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hRAS]
    rw [Finset.sum_eq_single (π j)]
    · simp [Smat]
    · intro x _ hne; simp [Smat, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hB_R : MatrixOverRNonneg R B := by
    intro i j
    have h1 := hB_pow_entry 1 le_rfl i j
    simp only [pow_one] at h1
    rw [h1]
    exact ⟨R.mul_mem (hA_R (π i) (π j)).1 (hcw_R j).1,
      mul_nonneg (hA_R (π i) (π j)).2 (hcw_R j).2⟩
  have hB_spec : HasNonzeroSpectrum B Γ := by
    rw [hasNonzeroSpectrum_iff_det_charMatRecip B Γ hA_spec.1]
    have hdet : (charMatRecip B).det = (charMatRecip A).det := by
      have h1 : B = Rmat * (A * Smat) := Matrix.mul_assoc Rmat A Smat
      rw [h1, det_charMatRecip_mul_comm Rmat (A * Smat), Matrix.mul_assoc, hSR, Matrix.mul_one]
    rw [hdet]
    exact (hasNonzeroSpectrum_iff_det_charMatRecip A Γ hA_spec.1).mp hA_spec
  have hB_pos_iff : ∀ (m : ℕ), 1 ≤ m → ∀ (i j : Fin (d + 1)),
      0 < (B ^ m) i j ↔ 0 < (A ^ m) (π i) (π j) := by
    intro m hm i j
    rw [hB_pow_entry m hm i j]
    exact mul_pos_iff_of_pos_right (hcw_pos j)
  refine ⟨B, hB_R, hB_spec, ?_, ?_⟩
  · rintro ⟨_, _, m, hm1, hpos⟩
    refine ⟨by omega, fun i j => (hB_R i j).2, m, hm1, fun i j => ?_⟩
    exact (hB_pos_iff m hm1 i j).mpr (hpos (π i) (π j))
  · rintro p ⟨hp1, ⟨_, _, hconn⟩, hgcd⟩
    refine ⟨hp1, ⟨by omega, fun i j => (hB_R i j).2, fun i j => ?_⟩, fun i => ⟨?_, ?_⟩⟩
    · obtain ⟨m, hm1, hpos⟩ := hconn (π i) (π j)
      exact ⟨m, hm1, (hB_pos_iff m hm1 i j).mpr hpos⟩
    · intro m hm1 hpos
      exact (hgcd (π i)).1 m hm1 ((hB_pos_iff m hm1 i i).mp hpos)
    · intro g hg
      exact (hgcd (π i)).2 g (fun m hm1 hpos => hg m hm1 ((hB_pos_iff m hm1 i i).mpr hpos))

/-- Full Corollary 3.2 (all-dimension realization via `R_+`-state-splitting). -/
theorem corollary_3_2_all_dimensions_proved (R : Subring ℝ) (hR : R ≠ ⊥)
    {k d : ℕ} (Γ : Fin k → ℂ) (A : Matrix (Fin d) (Fin d) ℝ)
    (hA_R : MatrixOverRNonneg R A) (hA_spec : HasNonzeroSpectrum A Γ) :
    (IsPrimitive A → ∀ N : ℕ, d ≤ N →
      ∃ B : Matrix (Fin N) (Fin N) ℝ,
        MatrixOverRNonneg R B ∧ IsPrimitive B ∧ HasNonzeroSpectrum B Γ) ∧
    (∀ p : ℕ, IsIrreducibleOfPeriod p A → ∀ N : ℕ, d ≤ N →
      ∃ B : Matrix (Fin N) (Fin N) ℝ,
        MatrixOverRNonneg R B ∧ IsIrreducibleOfPeriod p B ∧ HasNonzeroSpectrum B Γ) := by
  constructor
  · intro hprim N hN
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hN
    induction t with
    | zero => exact ⟨A, hA_R, hprim, hA_spec⟩
    | succ t ih =>
      obtain ⟨B, hB_R, hB_prim, hB_spec⟩ := ih (by omega)
      obtain ⟨B', hB'_R, hB'_spec, hB'_prim, _⟩ :=
        state_split_one_step R hR hB_prim.1 Γ B hB_R hB_spec
      exact ⟨B', hB'_R, hB'_prim hB_prim, hB'_spec⟩
  · intro p hper N hN
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hN
    induction t with
    | zero => exact ⟨A, hA_R, hper, hA_spec⟩
    | succ t ih =>
      obtain ⟨B, hB_R, hB_per, hB_spec⟩ := ih (by omega)
      obtain ⟨B', hB'_R, hB'_spec, _, hB'_per⟩ :=
        state_split_one_step R hR hB_per.2.1.1 Γ B hB_R hB_spec
      exact ⟨B', hB'_R, hB'_per p hB_per, hB'_spec⟩

private lemma ge_one_of_int_pos {x : ℝ} (hZ : x ∈ (⊥ : Subring ℝ)) (hpos : 0 < x) :
    (1 : ℝ) ≤ x := by
  obtain ⟨n, rfl⟩ := (mem_bot_iff_exists_int x).mp hZ
  have hn_pos : (0 : ℤ) < n := by exact_mod_cast hpos
  have hn_ge : (1 : ℤ) ≤ n := by omega
  exact_mod_cast hn_ge

private lemma trace_pow_ge_card_pow {s : ℕ} (M : Matrix (Fin s) (Fin s) ℝ)
    (hge1 : ∀ i j : Fin s, (1 : ℝ) ≤ M i j) :
    ∀ r : ℕ, 1 ≤ r → (s : ℝ) ^ r ≤ Matrix.trace (M ^ r) := by
  have hentry : ∀ r : ℕ, 1 ≤ r → ∀ i j : Fin s, (s : ℝ) ^ (r - 1) ≤ (M ^ r) i j := by
    intro r hr
    induction r with
    | zero => omega
    | succ r ih =>
      by_cases hr0 : r = 0
      · subst hr0; intro i j; simpa using hge1 i j
      · intro i j
        rw [pow_succ, Matrix.mul_apply]
        have hprev := ih (by omega)
        calc (s : ℝ) ^ (r + 1 - 1)
            = (s : ℝ) * (s : ℝ) ^ (r - 1) := by
              rw [show r + 1 - 1 = (r - 1) + 1 by omega, pow_succ, mul_comm]
          _ = ∑ _l : Fin s, (s : ℝ) ^ (r - 1) * 1 := by simp
          _ ≤ ∑ l : Fin s, (M ^ r) i l * M l j :=
              Finset.sum_le_sum fun l _ =>
                mul_le_mul (hprev i l) (hge1 l j) (by norm_num)
                  ((pow_nonneg (Nat.cast_nonneg s) _).trans (hprev i l))
  intro r hr
  have hr1 : r = (r - 1) + 1 := by omega
  calc (s : ℝ) ^ r = (s : ℝ) * (s : ℝ) ^ (r - 1) := by
        conv_lhs => rw [hr1, pow_succ, mul_comm]
    _ = ∑ _i : Fin s, (s : ℝ) ^ (r - 1) := by simp
    _ ≤ ∑ i : Fin s, (M ^ r) i i := Finset.sum_le_sum fun i _ => hentry r hr i i

/-- Corollary 3.2 parenthetical `ℤ`-rigidity: for an integer nonnegative matrix `A` with Perron
root `1`, primitivity forces `d = 1` and irreducibility of period `p` forces `d = p`. -/
theorem corollary_3_2_int_perron_one_rigidity_proved {d k : ℕ} (Γ : Fin k → ℂ)
    (A : Matrix (Fin d) (Fin d) ℝ)
    (hA_Z : MatrixOverRNonneg (⊥ : Subring ℝ) A)
    (hA_spec : HasNonzeroSpectrum A Γ)
    (h_perron_one : perronRoot Γ = 1) :
    (IsPrimitive A → d = 1) ∧
    (∀ p : ℕ, IsIrreducibleOfPeriod p A → d = p) := by
  have hApow_Z : ∀ n : ℕ, MatrixOverRNonneg (⊥ : Subring ℝ) (A ^ n) := by
    intro n
    induction n with
    | zero =>
      intro i j; simp only [pow_zero, Matrix.one_apply]
      by_cases h : i = j
      · simp [h, RNonneg]
      · simp [h, RNonneg]
    | succ n ih =>
      intro i j; rw [pow_succ, Matrix.mul_apply]
      refine ⟨Subring.sum_mem _ fun l _ => Subring.mul_mem _ (ih i l).1 (hA_Z l j).1,
        Finset.sum_nonneg fun l _ => mul_nonneg (ih i l).2 (hA_Z l j).2⟩
  have hnorm_le1 : ∀ j : Fin k, ‖Γ j‖ ≤ 1 := by
    intro j
    rw [← h_perron_one]
    exact le_csSup (Set.finite_range (fun i : Fin k => ‖Γ i‖)).bddAbove ⟨j, rfl⟩
  have htr_le : ∀ n : ℕ, 1 ≤ n → Matrix.trace (A ^ n) ≤ (k : ℝ) := by
    intro n hn
    have htr := pf_trace_pow_eq_powerTrace A Γ hA_spec n hn
    have hre : Matrix.trace (A ^ n) = (powerTrace Γ n).re := by
      have := congr_arg Complex.re htr; simpa using this
    rw [hre]
    calc (powerTrace Γ n).re
        ≤ ‖powerTrace Γ n‖ := Complex.re_le_norm _
      _ ≤ ∑ j : Fin k, ‖(Γ j) ^ n‖ := norm_sum_le _ _
      _ = ∑ j : Fin k, ‖Γ j‖ ^ n := by simp_rw [norm_pow]
      _ ≤ ∑ _j : Fin k, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ => pow_le_one₀ (norm_nonneg _) (hnorm_le1 j)
      _ = (k : ℝ) := by simp
  have hcard_one_of_subblock : ∀ (s : ℕ), 0 < s →
      (∀ r : ℕ, 1 ≤ r → (s : ℝ) ^ r ≤ (k : ℝ)) → s = 1 := by
    intro s hs hbound
    by_contra hne1
    have hs2 : 2 ≤ s := by omega
    have h1 := hbound (k + 1) (by omega)
    have h2 : (k : ℝ) < (2 : ℝ) ^ (k + 1) := by
      exact_mod_cast (show k < 2 ^ (k + 1) from Nat.lt_of_lt_of_le (Nat.lt_succ_self k)
        (Nat.le_of_lt (Nat.lt_two_pow_self)))
    have h3 : (2 : ℝ) ^ (k + 1) ≤ (s : ℝ) ^ (k + 1) :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hs2) (k + 1)
    linarith
  have hper_eq : ∀ p : ℕ, IsIrreducibleOfPeriod p A → d = p := by
    intro p hper
    obtain ⟨cls, _, _, hblocks⟩ := cyclic_normal_form A hper
    have hcard_eq1 : ∀ r : Fin p, Fintype.card { i : Fin d // cls i = r } = 1 := by
      intro r
      obtain ⟨hDr_prim, hDr_pow, _⟩ := hblocks r
      let Cr := { i : Fin d // cls i = r }
      let er := Fintype.equivFin Cr
      rcases hDr_prim with ⟨hs_pos, _, m, hm1, hDm_pos⟩
      have hge1 : ∀ a b, (1 : ℝ) ≤ (cyclicBlock A cls r ^ m) a b := fun a b => by
        refine ge_one_of_int_pos ?_ (hDm_pos a b)
        rw [hDr_pow m a b]
        exact (hApow_Z (p * m) _ _).1
      refine hcard_one_of_subblock (Fintype.card Cr) hs_pos fun t ht => ?_
      have h1 := trace_pow_ge_card_pow (cyclicBlock A cls r ^ m) hge1 t ht
      rw [← pow_mul] at h1
      have htr_sub : Matrix.trace (cyclicBlock A cls r ^ (m * t)) ≤
          Matrix.trace (A ^ (p * (m * t))) := by
        simp only [Matrix.trace, Matrix.diag]
        have hsum_eq : ∑ a : Fin (Fintype.card Cr), (cyclicBlock A cls r ^ (m * t)) a a =
            ∑ i ∈ Finset.univ.filter (fun i : Fin d => cls i = r),
              (A ^ (p * (m * t))) i i := by
          simp_rw [hDr_pow (m * t)]
          rw [Equiv.sum_comp er.symm (fun x : Cr => (A ^ (p * (m * t))) x.1 x.1)]
          refine Finset.sum_bij (fun x _ => x.1)
            (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun i hi => ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)
        rw [hsum_eq]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun i _ _ => (hApow_Z (p * (m * t)) i i).2)
      exact h1.trans (htr_sub.trans (htr_le (p * (m * t)) (Nat.mul_pos hper.1 (Nat.mul_pos hm1 ht))))
    have hsum_d : d = ∑ r : Fin p, Fintype.card { i : Fin d // cls i = r } := by
      have heq : Fintype.card (Fin d) = Fintype.card (Σ r : Fin p, { i : Fin d // cls i = r }) :=
        Fintype.card_congr (Equiv.sigmaFiberEquiv cls).symm
      rw [Fintype.card_fin, Fintype.card_sigma] at heq
      exact heq
    rw [hsum_d]
    simp [hcard_eq1]
  exact ⟨fun hprim => hper_eq 1 (isIrreducibleOfPeriod_one_of_isPrimitive hprim), hper_eq⟩

end BoyleHandelman.Proofs
