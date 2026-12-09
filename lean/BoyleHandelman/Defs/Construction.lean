/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import BoyleHandelman.Defs.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

@[expose] public section

namespace BoyleHandelman

/-- Finite product of cycle polynomials `P(t) = \prod_{j=1}^R (1 - w_j t^{k_j})`. -/
noncomputable def cyclePoly {R : ℕ} (ks : Fin R → ℕ) (ws : Fin R → ℝ) : Polynomial ℝ :=
  ∏ j : Fin R, (1 - Polynomial.C (ws j) * Polynomial.X ^ (ks j))

/-- Power-sum trace `\operatorname{tr}_m(P) = \sum_{j : k_j \mid m} k_j w_j^{m / k_j}`. -/
def cyclePowerTrace {R : ℕ} (ks : Fin R → ℕ) (ws : Fin R → ℝ) (m : ℕ) : ℝ :=
  ∑ j : Fin R, if ks j ∣ m then (ks j : ℝ) * (ws j) ^ (m / ks j) else 0

/-- `N`-th truncated logarithm polynomial `H_N(u) = \sum_{m=1}^N u^m / m`. -/
noncomputable def harmonicPoly (N : ℕ) : Polynomial ℝ :=
  ∑ m ∈ Finset.Icc 1 N, Polynomial.C ((1 : ℝ) / (m : ℝ)) * Polynomial.X ^ m

/-- `N`-th harmonic number `H_N = \sum_{m=1}^N 1/m`. -/
noncomputable def harmonicNum (N : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ)

/-- Formal exponential power series `e^{H_N(u)} = \sum_{m=0}^\infty \gamma_m u^m`. -/
noncomputable def dickmanExpSeries (N : ℕ) : PowerSeries ℝ :=
  PowerSeries.subst (harmonicPoly N : PowerSeries ℝ) (PowerSeries.exp ℝ)

/-- Dickman--de Bruijn series coefficient `\gamma_m = [u^m] e^{H_N(u)}`. -/
noncomputable def dickmanGamma (N : ℕ) (m : ℕ) : ℝ :=
  PowerSeries.coeff m (dickmanExpSeries N)

/-- Formal power series `\Phi_N(u) = (1 - u) e^{H_N(u)}`. -/
noncomputable def dickmanPhi (N : ℕ) : PowerSeries ℝ :=
  (1 - PowerSeries.X) * dickmanExpSeries N

/-- Tail coefficient `\tilde{b}_m = -[u^m] \Phi_N(u)` for `m \ge N + 1` (and `0` otherwise). -/
noncomputable def dickmanB (N : ℕ) (m : ℕ) : ℝ :=
  if N + 1 ≤ m then -PowerSeries.coeff m (dickmanPhi N) else 0

/-- Uniform `O(1)` MVT constant `C_1 = 2 + 2 e^{3 + 2 e^2}` from Lemma 2.3(3). -/
noncomputable def dickmanC1 : ℝ :=
  2 + 2 * Real.exp (3 + 2 * Real.exp 2)

/-- Weighted `\ell^1(\theta^{-s})` norm `\|H\|_\theta = \sum_{s=0}^\infty |h_s| \theta^{-s}`. -/
noncomputable def weightedL1Norm (H : PowerSeries ℝ) (θ : ℝ) : ℝ :=
  ∑' s : ℕ, |PowerSeries.coeff s H| * θ⁻¹ ^ s

/-- Scale a formal power series `F(t)` to `F(c \cdot u)` by multiplying the `n`-th coefficient by `c^n`. -/
noncomputable def scaleSeries (c : ℝ) (F : PowerSeries ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => PowerSeries.coeff n F * c ^ n

/-- The `(R + 2) \times (R + 2)` upper-bidiagonal polynomial matrix `I - B(t)` from Lemma 2.5,
indexed by `Fin (R + 2)` (`0` is row/col `0`, `1 .. R` are cycle rows, `R + 1` is the bottom row). -/
noncomputable def bidiagIB {R : ℕ} (L : ℕ) (ks : Fin R → ℕ) (ws : Fin R → ℝ)
    (a : Polynomial ℝ) (vs : Fin R → Polynomial ℝ) (v0 d0 : Polynomial ℝ) :
    Matrix (Fin (R + 2)) (Fin (R + 2)) (Polynomial ℝ) :=
  fun i j =>
    if hi : i.val = 0 then
      if j.val = 0 then 1 - a
      else if j.val = 1 then -Polynomial.X ^ (L - 1)
      else 0
    else if hiR : i.val = R + 1 then
      if j.val = 0 then -(Polynomial.X * v0)
      else if j.val = R + 1 then 1 - d0
      else 0
    else
      let idx : Fin R := ⟨i.val - 1, Nat.sub_lt_right_of_lt_add (Nat.pos_of_ne_zero hi)
        (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) hiR)⟩
      if j.val = 0 then -(Polynomial.X * vs idx)
      else if j.val = i.val then 1 - Polynomial.C (ws idx) * Polynomial.X ^ (ks idx)
      else if j.val = i.val + 1 then -Polynomial.X ^ (ks idx)
      else 0

/-- Polynomial matrix `B(t)` corresponding to `I - B(t)` in Lemma 2.5 (`bidiagIB = 1 - bidiagB`). -/
noncomputable def bidiagB {R : ℕ} (L : ℕ) (ks : Fin R → ℕ) (ws : Fin R → ℝ)
    (a : Polynomial ℝ) (vs : Fin R → Polynomial ℝ) (v0 d0 : Polynomial ℝ) :
    Matrix (Fin (R + 2)) (Fin (R + 2)) (Polynomial ℝ) :=
  1 - bidiagIB L ks ws a vs v0 d0

/-- Two `n \times n` polynomial matrices over `R[t]` are `GL_n(R[t])`-equivalent. -/
def IsGLEquiv (R : Subring ℝ) {n : ℕ}
    (M₁ M₂ : Matrix (Fin n) (Fin n) (Polynomial R)) : Prop :=
  ∃ U V : Matrix (Fin n) (Fin n) (Polynomial R),
    IsUnit U.det ∧ IsUnit V.det ∧ U * M₁ * V = M₂

/-- Block direct sum `M \oplus I_m` of a square matrix `M` of size `a` with an `m \times m` identity,
indexed on `Fin (a + m)`. -/
def padWithId {α : Type*} [Zero α] [One α] {a : ℕ} (m : ℕ)
    (M : Matrix (Fin a) (Fin a) α) : Matrix (Fin (a + m)) (Fin (a + m)) α :=
  fun i j =>
    if hi : i.val < a then
      if hj : j.val < a then M ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else
      if i = j then 1 else 0

/-- Reciprocal characteristic matrix `I - t A` over `Polynomial ℝ`. -/
noncomputable def charMatRecip {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) :
    Matrix (Fin D) (Fin D) (Polynomial ℝ) :=
  (1 : Matrix (Fin D) (Fin D) (Polynomial ℝ)) -
    (Polynomial.X : Polynomial ℝ) • A.map Polynomial.C

/-- Submatrix obtained by deleting the bottom row (`R + 1`) and first column (`0`) of an
`(R + 2) \times (R + 2)` matrix, as in the cyclic-cokernel remark of Section 6. -/
def deleteLastRowFirstCol {α : Type*} {R : ℕ}
    (M : Matrix (Fin (R + 2)) (Fin (R + 2)) α) :
    Matrix (Fin (R + 1)) (Fin (R + 1)) α :=
  fun i j => M i.castSucc j.succ

/-- Prefix table for the renewal sequence `(u_0, \dots, u_n)` of Appendix A, defined by
plain structural recursion on `n`. -/
def renewalPrefix (N : ℕ) (p : ℕ → ℝ) : (n : ℕ) → (Fin (n + 1) → ℝ)
  | 0 => fun _ => 1
  | n + 1 =>
    let prev := renewalPrefix N p n
    fun k =>
      if hk : k.val ≤ n then prev ⟨k.val, Nat.lt_succ_of_le hk⟩
      else ∑ j ∈ Finset.Icc (N + 1) (min (n + 1) (2 * N)),
        if hlt : n + 1 - j ≤ n then p j * prev ⟨n + 1 - j, Nat.lt_succ_of_le hlt⟩ else 0

/-- Renewal sequence `(u_s)_{s \ge 0}` defined by `u_0 = 1` and
`u_s = \sum_{j = N+1}^{\min(s, 2N)} p_j u_{s - j}` for `s \ge 1` (Appendix A). -/
def renewalSeq (N : ℕ) (p : ℕ → ℝ) (s : ℕ) : ℝ :=
  renewalPrefix N p s ⟨s, Nat.lt_succ_self s⟩

/-- Concrete unital subring `\mathbb{Z}[1/2] \subset \mathbb{R}` (Section 5, Example 1). -/
noncomputable def zHalf : Subring ℝ :=
  Subring.closure {(1 / 2 : ℝ)}

/-- Concrete unital subring `\mathbb{Z}[\sqrt{2}] \subset \mathbb{R}` (Section 5, Examples 2 & 4). -/
noncomputable def zSqrt2 : Subring ℝ :=
  Subring.closure {Real.sqrt 2}

/-- Concrete non-PID unital subring `\mathbb{Z}[2\sqrt{10}] \subset \mathbb{R}` (Section 5, Example 3). -/
noncomputable def zTwoSqrt10 : Subring ℝ :=
  Subring.closure {2 * Real.sqrt 10}

/-- Non-unital dense subring `2\mathbb{Z}[\sqrt{2}] \subset \mathbb{R}` (Section 6). -/
def twoZSqrt2Set : Set ℝ :=
  { x : ℝ | ∃ a b : ℤ, x = 2 * (a : ℝ) + 2 * (b : ℝ) * Real.sqrt 2 }

/-- Number of nonzero entries (`nnz`) of a real matrix `A`. -/
noncomputable def matrixNnz {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) : ℕ :=
  letI := Classical.decPred (fun p : Fin D × Fin D => A p.1 p.2 ≠ 0)
  (Finset.univ.filter (fun p : Fin D × Fin D => A p.1 p.2 ≠ 0)).card

/-- Exact primitivity exponent `k_0`: `A^{k_0} > 0` entrywise, and `k_0 \ge 1` is minimal
(when `k_0 \ge 2`, `A^{k_0 - 1}` has at least one zero entry). -/
def HasExactPrimitivityExp {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) (k₀ : ℕ) : Prop :=
  1 ≤ k₀ ∧
  (∀ i j : Fin D, 0 < (A ^ k₀) i j) ∧
  (2 ≤ k₀ → ∃ i j : Fin D, (A ^ (k₀ - 1)) i j = 0)

end BoyleHandelman
