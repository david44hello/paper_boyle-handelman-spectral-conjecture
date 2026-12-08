/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import BoyleHandelman.Defs.Basic
import all BoyleHandelman.Defs.Basic
public import BoyleHandelman.Defs.Construction
import all BoyleHandelman.Defs.Construction
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

public section

namespace BoyleHandelman.Proofs

open BoyleHandelman

/-! ### Part 1: Exact rings `Dyadic` (`ℤ[1/2]`) and `QuadInt d` (`ℤ[√d]`) -/

/-- Exact dyadic rational `num / 2^exp` representing elements of `ℤ[1/2]`. -/
structure Dyadic where
  num : ℤ
  exp : ℕ
deriving DecidableEq, Repr

namespace Dyadic

def zero : Dyadic := ⟨0, 0⟩
def one : Dyadic := ⟨1, 0⟩

def neg (x : Dyadic) : Dyadic := ⟨-x.num, x.exp⟩

def add (x y : Dyadic) : Dyadic :=
  if x.exp ≤ y.exp then
    ⟨x.num * (2 : ℤ) ^ (y.exp - x.exp) + y.num, y.exp⟩
  else
    ⟨x.num + y.num * (2 : ℤ) ^ (x.exp - y.exp), x.exp⟩

def sub (x y : Dyadic) : Dyadic := add x (neg y)

def mul (x y : Dyadic) : Dyadic := ⟨x.num * y.num, x.exp + y.exp⟩

def eqVal (x y : Dyadic) : Bool :=
  x.num * (2 : ℤ) ^ y.exp == y.num * (2 : ℤ) ^ x.exp

def isPos (x : Dyadic) : Bool := decide (0 < x.num)

def isZero (x : Dyadic) : Bool := decide (x.num = 0)

noncomputable def toReal (x : Dyadic) : ℝ :=
  (x.num : ℝ) * ((1 / 2 : ℝ) ^ x.exp)

lemma toReal_zero : toReal zero = 0 := by simp [toReal, zero]
lemma toReal_one : toReal one = 1 := by simp [toReal, one]
lemma toReal_neg (x : Dyadic) : toReal (neg x) = -toReal x := by simp [toReal, neg]

lemma toReal_add (x y : Dyadic) : toReal (add x y) = toReal x + toReal y := by
  unfold add toReal
  by_cases h : x.exp ≤ y.exp
  · simp only [h, ↓reduceIte, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    have hpow : (1 / 2 : ℝ) ^ y.exp = (1 / 2 : ℝ) ^ x.exp * (1 / 2 : ℝ) ^ (y.exp - x.exp) := by
      rw [← pow_add, show x.exp + (y.exp - x.exp) = y.exp by omega]
    have h1 : (2 : ℝ) ^ (y.exp - x.exp) * (1 / 2 : ℝ) ^ (y.exp - x.exp) = 1 := by
      rw [← mul_pow]; norm_num
    rw [add_mul]
    congr 1
    rw [hpow]
    calc
      (x.num : ℝ) * (2 : ℝ) ^ (y.exp - x.exp) * ((1 / 2 : ℝ) ^ x.exp * (1 / 2 : ℝ) ^ (y.exp - x.exp))
          = (x.num : ℝ) * (1 / 2 : ℝ) ^ x.exp * ((2 : ℝ) ^ (y.exp - x.exp) * (1 / 2 : ℝ) ^ (y.exp - x.exp)) := by ring
      _ = (x.num : ℝ) * (1 / 2 : ℝ) ^ x.exp := by rw [h1, mul_one]
  · simp only [h, ↓reduceIte, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    have hpow : (1 / 2 : ℝ) ^ x.exp = (1 / 2 : ℝ) ^ y.exp * (1 / 2 : ℝ) ^ (x.exp - y.exp) := by
      rw [← pow_add, show y.exp + (x.exp - y.exp) = x.exp by omega]
    have h1 : (2 : ℝ) ^ (x.exp - y.exp) * (1 / 2 : ℝ) ^ (x.exp - y.exp) = 1 := by
      rw [← mul_pow]; norm_num
    rw [add_mul]
    congr 1
    rw [hpow]
    calc
      (y.num : ℝ) * (2 : ℝ) ^ (x.exp - y.exp) * ((1 / 2 : ℝ) ^ y.exp * (1 / 2 : ℝ) ^ (x.exp - y.exp))
          = (y.num : ℝ) * (1 / 2 : ℝ) ^ y.exp * ((2 : ℝ) ^ (x.exp - y.exp) * (1 / 2 : ℝ) ^ (x.exp - y.exp)) := by ring
      _ = (y.num : ℝ) * (1 / 2 : ℝ) ^ y.exp := by rw [h1, mul_one]

lemma toReal_sub (x y : Dyadic) : toReal (sub x y) = toReal x - toReal y := by
  unfold sub; rw [toReal_add, toReal_neg]; ring

lemma toReal_mul (x y : Dyadic) : toReal (mul x y) = toReal x * toReal y := by
  unfold mul toReal
  rw [Int.cast_mul, pow_add]; ring

lemma toReal_eq_of_eqVal {x y : Dyadic} (h : eqVal x y = true) : toReal x = toReal y := by
  unfold eqVal at h
  have hz : x.num * (2 : ℤ) ^ y.exp = y.num * (2 : ℤ) ^ x.exp := beq_iff_eq.mp h
  have hr : (x.num : ℝ) * (2 : ℝ) ^ y.exp = (y.num : ℝ) * (2 : ℝ) ^ x.exp := by exact_mod_cast hz
  unfold toReal
  have h1 : (2 : ℝ) ^ x.exp * (1 / 2 : ℝ) ^ x.exp = 1 := by rw [← mul_pow]; norm_num
  have h2 : (2 : ℝ) ^ y.exp * (1 / 2 : ℝ) ^ y.exp = 1 := by rw [← mul_pow]; norm_num
  have hpos : (2 : ℝ) ^ x.exp * (2 : ℝ) ^ y.exp ≠ 0 := by positivity
  refine mul_left_cancel₀ hpos ?_
  calc
    (2 : ℝ) ^ x.exp * (2 : ℝ) ^ y.exp * ((x.num : ℝ) * (1 / 2 : ℝ) ^ x.exp)
        = ((x.num : ℝ) * (2 : ℝ) ^ y.exp) * ((2 : ℝ) ^ x.exp * (1 / 2 : ℝ) ^ x.exp) := by ring
    _ = ((y.num : ℝ) * (2 : ℝ) ^ x.exp) * 1 := by rw [hr, h1]
    _ = ((y.num : ℝ) * (2 : ℝ) ^ x.exp) * ((2 : ℝ) ^ y.exp * (1 / 2 : ℝ) ^ y.exp) := by rw [h2]
    _ = (2 : ℝ) ^ x.exp * (2 : ℝ) ^ y.exp * ((y.num : ℝ) * (1 / 2 : ℝ) ^ y.exp) := by ring

lemma toReal_pos_of_isPos {x : Dyadic} (h : isPos x = true) : 0 < toReal x := by
  unfold isPos at h
  have hpos : (0 : ℤ) < x.num := of_decide_eq_true h
  have hR : (0 : ℝ) < (x.num : ℝ) := by exact_mod_cast hpos
  unfold toReal; positivity

lemma toReal_mem_zHalf (x : Dyadic) : toReal x ∈ zHalf := by
  unfold toReal zHalf
  exact Subring.mul_mem _ (intCast_mem _ x.num)
    (Subring.pow_mem _ (Subring.subset_closure (Set.mem_singleton _)) x.exp)

end Dyadic

/-- Exact quadratic integer `re + im * √d` (used for `d = 2` and `d = 40`, since `2√10 = √40`). -/
structure QuadInt where
  re : ℤ
  im : ℤ
deriving DecidableEq, Repr

namespace QuadInt

def zero : QuadInt := ⟨0, 0⟩
def one : QuadInt := ⟨1, 0⟩
def neg (x : QuadInt) : QuadInt := ⟨-x.re, -x.im⟩
def add (x y : QuadInt) : QuadInt := ⟨x.re + y.re, x.im + y.im⟩
def sub (x y : QuadInt) : QuadInt := ⟨x.re - y.re, x.im - y.im⟩
def mul (d : ℕ) (x y : QuadInt) : QuadInt :=
  ⟨x.re * y.re + (d : ℤ) * x.im * y.im, x.re * y.im + x.im * y.re⟩

def isPos (d : ℕ) (x : QuadInt) : Bool :=
  (decide (0 ≤ x.re) && decide (0 ≤ x.im) && (decide (0 < x.re) || decide (0 < x.im))) ||
  (decide (0 < x.re) && decide (x.im < 0) && decide ((d : ℤ) * x.im * x.im < x.re * x.re)) ||
  (decide (x.re < 0) && decide (0 < x.im) && decide (x.re * x.re < (d : ℤ) * x.im * x.im))

noncomputable def toReal (d : ℕ) (x : QuadInt) : ℝ :=
  (x.re : ℝ) + (x.im : ℝ) * Real.sqrt (d : ℝ)

lemma toReal_zero (d : ℕ) : toReal d zero = 0 := by simp [toReal, zero]
lemma toReal_one (d : ℕ) : toReal d one = 1 := by simp [toReal, one]
lemma toReal_neg (d : ℕ) (x : QuadInt) : toReal d (neg x) = -toReal d x := by
  simp [toReal, neg]; ring
lemma toReal_add (d : ℕ) (x y : QuadInt) : toReal d (add x y) = toReal d x + toReal d y := by
  simp [toReal, add]; ring
lemma toReal_sub (d : ℕ) (x y : QuadInt) : toReal d (sub x y) = toReal d x - toReal d y := by
  simp [toReal, sub]; ring

lemma toReal_mul (d : ℕ) (x y : QuadInt) :
    toReal d (mul d x y) = toReal d x * toReal d y := by
  unfold mul toReal
  have hsq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg d)
  push_cast
  calc
    (x.re : ℝ) * (y.re : ℝ) + (d : ℝ) * (x.im : ℝ) * (y.im : ℝ) +
        ((x.re : ℝ) * (y.im : ℝ) + (x.im : ℝ) * (y.re : ℝ)) * Real.sqrt (d : ℝ)
        = (x.re : ℝ) * (y.re : ℝ) +
          ((Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) * (x.im : ℝ) * (y.im : ℝ)) +
          ((x.re : ℝ) * (y.im : ℝ) + (x.im : ℝ) * (y.re : ℝ)) * Real.sqrt (d : ℝ) := by rw [hsq]
    _ = ((x.re : ℝ) + (x.im : ℝ) * Real.sqrt (d : ℝ)) *
          ((y.re : ℝ) + (y.im : ℝ) * Real.sqrt (d : ℝ)) := by ring

lemma toReal_pos_of_isPos {d : ℕ} (hd : 0 < d) {x : QuadInt} (h : isPos d x = true) :
    0 < toReal d x := by
  have hsd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  have hsq : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
  unfold isPos at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  unfold toReal
  rcases h with (⟨⟨ha, hb⟩, hpos⟩ | ⟨⟨ha, hb⟩, hsq_lt⟩) | ⟨⟨ha, hb⟩, hsq_lt⟩
  · have haR : (0 : ℝ) ≤ (x.re : ℝ) := by exact_mod_cast ha
    have hbR : (0 : ℝ) ≤ (x.im : ℝ) := by exact_mod_cast hb
    rcases hpos with ha' | hb'
    · have haR' : (0 : ℝ) < (x.re : ℝ) := by exact_mod_cast ha'
      nlinarith
    · have hbR' : (0 : ℝ) < (x.im : ℝ) := by exact_mod_cast hb'
      nlinarith
  · have haR : (0 : ℝ) < (x.re : ℝ) := by exact_mod_cast ha
    have hbR : (x.im : ℝ) < 0 := by exact_mod_cast hb
    have hltR : (d : ℝ) * (x.im : ℝ) * (x.im : ℝ) < (x.re : ℝ) * (x.re : ℝ) := by exact_mod_cast hsq_lt
    have hprod : (-(x.im : ℝ) * Real.sqrt (d : ℝ)) ^ 2 < (x.re : ℝ) ^ 2 := by
      have : (-(x.im : ℝ) * Real.sqrt (d : ℝ)) ^ 2 = (x.im : ℝ) ^ 2 * Real.sqrt (d : ℝ) ^ 2 := by ring
      rw [this, hsq]; nlinarith
    nlinarith
  · have haR : (x.re : ℝ) < 0 := by exact_mod_cast ha
    have hbR : (0 : ℝ) < (x.im : ℝ) := by exact_mod_cast hb
    have hltR : (x.re : ℝ) * (x.re : ℝ) < (d : ℝ) * (x.im : ℝ) * (x.im : ℝ) := by exact_mod_cast hsq_lt
    have hprod : (-(x.re : ℝ)) ^ 2 < ((x.im : ℝ) * Real.sqrt (d : ℝ)) ^ 2 := by
      have : ((x.im : ℝ) * Real.sqrt (d : ℝ)) ^ 2 = (x.im : ℝ) ^ 2 * Real.sqrt (d : ℝ) ^ 2 := by ring
      rw [this, hsq]; nlinarith
    have hpos_r : 0 < (x.im : ℝ) * Real.sqrt (d : ℝ) := mul_pos hbR hsd_pos
    nlinarith

lemma toReal_mem_zSqrt2 (x : QuadInt) : toReal 2 x ∈ zSqrt2 := by
  unfold toReal zSqrt2
  exact Subring.add_mem _ (intCast_mem _ x.re)
    (Subring.mul_mem _ (intCast_mem _ x.im)
      (Subring.subset_closure (Set.mem_singleton _)))

lemma toReal_mem_zTwoSqrt10 (x : QuadInt) : toReal 40 x ∈ zTwoSqrt10 := by
  unfold toReal zTwoSqrt10
  have h40 : Real.sqrt (40 : ℝ) = 2 * Real.sqrt 10 := by
    have : (40 : ℝ) = 2 ^ 2 * 10 := by norm_num
    rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  norm_num at h40 ⊢
  rw [h40]
  exact Subring.add_mem _ (intCast_mem _ x.re)
    (Subring.mul_mem _ (intCast_mem _ x.im)
      (Subring.subset_closure (Set.mem_singleton _)))

end QuadInt

/-! ### Part 2: Kernel-friendly polynomial list arithmetic over a concrete ring -/

structure ConcreteRing (α : Type) where
  zero : α
  one : α
  neg : α → α
  add : α → α → α
  sub : α → α → α
  mul : α → α → α
  eqVal : α → α → Bool

structure ConcreteRingSound {α : Type} (cr : ConcreteRing α) (toReal : α → ℝ) : Prop where
  map_zero : toReal cr.zero = 0
  map_one : toReal cr.one = 1
  map_neg : ∀ x, toReal (cr.neg x) = -toReal x
  map_add : ∀ x y, toReal (cr.add x y) = toReal x + toReal y
  map_sub : ∀ x y, toReal (cr.sub x y) = toReal x - toReal y
  map_mul : ∀ x y, toReal (cr.mul x y) = toReal x * toReal y
  eq_sound : ∀ x y, cr.eqVal x y = true → toReal x = toReal y

def dyadicRing : ConcreteRing Dyadic :=
  ⟨Dyadic.zero, Dyadic.one, Dyadic.neg, Dyadic.add, Dyadic.sub, Dyadic.mul, Dyadic.eqVal⟩

lemma dyadicRing_sound : ConcreteRingSound dyadicRing Dyadic.toReal :=
  ⟨Dyadic.toReal_zero, Dyadic.toReal_one, Dyadic.toReal_neg, Dyadic.toReal_add,
   Dyadic.toReal_sub, Dyadic.toReal_mul, fun _ _ h => Dyadic.toReal_eq_of_eqVal h⟩

def quadRing (d : ℕ) : ConcreteRing QuadInt :=
  ⟨QuadInt.zero, QuadInt.one, QuadInt.neg, QuadInt.add, QuadInt.sub, QuadInt.mul d, (· == ·)⟩

lemma quadRing_sound (d : ℕ) : ConcreteRingSound (quadRing d) (QuadInt.toReal d) :=
  ⟨QuadInt.toReal_zero d, QuadInt.toReal_one d, QuadInt.toReal_neg d, QuadInt.toReal_add d,
   QuadInt.toReal_sub d, QuadInt.toReal_mul d, fun _ _ h => by rw [beq_iff_eq.mp h]⟩

/-- Polynomial represented as a coefficient list `[c₀, c₁, ...]`. -/
noncomputable def listToPoly {α : Type} (toReal : α → ℝ) : List α → Polynomial ℝ
  | [] => 0
  | c :: cs => Polynomial.C (toReal c) + Polynomial.X * listToPoly toReal cs

def polyAdd {α : Type} (cr : ConcreteRing α) : List α → List α → List α
  | [], q => q
  | p, [] => p
  | a :: ps, b :: qs => cr.add a b :: polyAdd cr ps qs

def polySub {α : Type} (cr : ConcreteRing α) : List α → List α → List α
  | [], q => q.map cr.neg
  | p, [] => p
  | a :: ps, b :: qs => cr.sub a b :: polySub cr ps qs

def polyScale {α : Type} (cr : ConcreteRing α) (c : α) : List α → List α
  | [] => []
  | a :: ps => cr.mul c a :: polyScale cr c ps

def polyMul {α : Type} (cr : ConcreteRing α) : List α → List α → List α
  | [], _ => []
  | a :: ps, q => polyAdd cr (polyScale cr a q) (cr.zero :: polyMul cr ps q)

def polyShift {α : Type} (cr : ConcreteRing α) : ℕ → List α → List α
  | 0, p => p
  | n + 1, p => cr.zero :: polyShift cr n p

def polyCycleFactor {α : Type} (cr : ConcreteRing α) (w : α) (k : ℕ) : List α :=
  polySub cr [cr.one] (polyShift cr k [w])

def polyEq {α : Type} (cr : ConcreteRing α) : List α → List α → Bool
  | [], [] => true
  | [], b :: qs => cr.eqVal b cr.zero && polyEq cr [] qs
  | a :: ps, [] => cr.eqVal a cr.zero && polyEq cr ps []
  | a :: ps, b :: qs => cr.eqVal a b && polyEq cr ps qs

lemma listToPoly_map_neg {α : Type} {cr : ConcreteRing α} {toReal : α → ℝ}
    (hs : ConcreteRingSound cr toReal) :
    ∀ q : List α, listToPoly toReal (q.map cr.neg) = -listToPoly toReal q
  | [] => by simp [listToPoly]
  | b :: qs => by
    simp only [List.map_cons, listToPoly, hs.map_neg, listToPoly_map_neg hs qs, map_neg]
    ring

lemma listToPoly_add {α : Type} {cr : ConcreteRing α} {toReal : α → ℝ}
    (hs : ConcreteRingSound cr toReal) :
    ∀ p q : List α, listToPoly toReal (polyAdd cr p q) = listToPoly toReal p + listToPoly toReal q
  | [], q => by simp [polyAdd, listToPoly]
  | a :: ps, [] => by simp [polyAdd, listToPoly]
  | a :: ps, b :: qs => by
    simp only [polyAdd, listToPoly, hs.map_add, listToPoly_add hs ps qs, map_add]
    ring

lemma listToPoly_sub {α : Type} {cr : ConcreteRing α} {toReal : α → ℝ}
    (hs : ConcreteRingSound cr toReal) :
    ∀ p q : List α, listToPoly toReal (polySub cr p q) = listToPoly toReal p - listToPoly toReal q
  | [], q => by simp [polySub, listToPoly, listToPoly_map_neg hs q]
  | a :: ps, [] => by simp [polySub, listToPoly]
  | a :: ps, b :: qs => by
    simp only [polySub, listToPoly, hs.map_sub, listToPoly_sub hs ps qs, map_sub]
    ring

lemma listToPoly_scale {α : Type} {cr : ConcreteRing α} {toReal : α → ℝ}
    (hs : ConcreteRingSound cr toReal) (c : α) :
    ∀ p : List α, listToPoly toReal (polyScale cr c p) = Polynomial.C (toReal c) * listToPoly toReal p
  | [] => by simp [polyScale, listToPoly]
  | a :: ps => by
    simp only [polyScale, listToPoly, hs.map_mul, listToPoly_scale hs c ps, map_mul]
    ring

lemma listToPoly_mul {α : Type} {cr : ConcreteRing α} {toReal : α → ℝ}
    (hs : ConcreteRingSound cr toReal) :
    ∀ p q : List α, listToPoly toReal (polyMul cr p q) = listToPoly toReal p * listToPoly toReal q
  | [], q => by simp [polyMul, listToPoly]
  | a :: ps, q => by
    simp only [polyMul, listToPoly_add hs, listToPoly_scale hs, listToPoly, hs.map_zero,
      map_zero, zero_add, listToPoly_mul hs ps q]
    ring

lemma listToPoly_shift {α : Type} {cr : ConcreteRing α} {toReal : α → ℝ}
    (hs : ConcreteRingSound cr toReal) :
    ∀ (n : ℕ) (p : List α), listToPoly toReal (polyShift cr n p) = Polynomial.X ^ n * listToPoly toReal p
  | 0, p => by simp [polyShift]
  | n + 1, p => by
    simp only [polyShift, listToPoly, hs.map_zero, map_zero, zero_add, listToPoly_shift hs n p,
      pow_succ', mul_assoc]

lemma listToPoly_cycleFactor {α : Type} {cr : ConcreteRing α} {toReal : α → ℝ}
    (hs : ConcreteRingSound cr toReal) (w : α) (k : ℕ) :
    listToPoly toReal (polyCycleFactor cr w k) = 1 - Polynomial.C (toReal w) * Polynomial.X ^ k := by
  unfold polyCycleFactor
  rw [listToPoly_sub hs, listToPoly_shift hs]
  simp only [listToPoly, hs.map_one, map_one, mul_zero, add_zero]
  ring

lemma listToPoly_eq_of_polyEq {α : Type} {cr : ConcreteRing α} {toReal : α → ℝ}
    (hs : ConcreteRingSound cr toReal) :
    ∀ {p q : List α}, polyEq cr p q = true → listToPoly toReal p = listToPoly toReal q
  | [], [], _ => rfl
  | [], b :: qs, h => by
    simp only [polyEq, Bool.and_eq_true] at h
    simp only [listToPoly, hs.eq_sound _ _ h.1, hs.map_zero, map_zero, zero_add]
    rw [← listToPoly_eq_of_polyEq hs h.2]; simp [listToPoly]
  | a :: ps, [], h => by
    simp only [polyEq, Bool.and_eq_true] at h
    simp only [listToPoly, hs.eq_sound _ _ h.1, hs.map_zero, map_zero, zero_add]
    rw [listToPoly_eq_of_polyEq hs h.2]; simp [listToPoly]
  | a :: ps, b :: qs, h => by
    simp only [polyEq, Bool.and_eq_true] at h
    simp only [listToPoly, hs.eq_sound _ _ h.1, listToPoly_eq_of_polyEq hs h.2]

/-! ### Part 3: Column-0 determinant expansion of `bidiagIB` (exact symbolic identity) -/

/-- Column-0 expansion of `\det(I - B(t))` (Lemma 2.5 Step 4), proved purely symbolically for all `R`. -/
theorem bidiagIB_det_eq {R : ℕ} (L : ℕ) (hL : 1 ≤ L)
    (ks : Fin R → ℕ) (ws : Fin R → ℝ)
    (a : Polynomial ℝ) (vs : Fin R → Polynomial ℝ) (v0 d0 : Polynomial ℝ) :
    (bidiagIB L ks ws a vs v0 d0).det =
      (1 - a) * cyclePoly ks ws * (1 - d0) -
      (∑ j : Fin R,
        Polynomial.X ^ (L + ∑ i : Fin R, if i.val < j.val then ks i else 0) * vs j *
          (∏ i : Fin R, if j.val < i.val then (1 - Polynomial.C (ws i) * Polynomial.X ^ (ks i)) else 1) *
          (1 - d0)) -
      Polynomial.X ^ (L + ∑ j : Fin R, ks j) * v0 := by
  -- Expand det along column 0 using Matrix.det_succ_column_zero
  rw [Matrix.det_succ_column_zero]
  -- Helper: submatrix of bidiagIB deleting column 0 and row r is block upper/lower triangular!
  -- Specifically, for row r ∈ Fin (R + 2):
  --   rows 0 .. r-1 have diagonal on column c = i (which is col c+1 of bidiagIB, i.e. the superdiagonal -X^{L-1} or -X^{k_i}!),
  --   rows r+1 .. R+1 have diagonal on column c = i-1 (which is col i of bidiagIB, i.e. 1 - w_i X^{k_i} or 1 - d0)!
  --   And every entry strictly below the diagonal of submatrix(row r, col 0) is ZERO!
  -- Wait: check row i < r, col j (so original row i, original col j + 1):
  --   For i = 0: nonzero only at j + 1 = 1 (j = 0 = i).
  --   For 1 ≤ i < r: nonzero only at j + 1 = i (j = i - 1 < i) or j + 1 = i + 1 (j = i)!
  --   WAIT: that means for i < r, the submatrix is LOWER triangular (entries at j > i are 0)!
  --   And for i > r (original row i, submatrix row i - 1): nonzero only at j + 1 = i (j = i - 1 = subrow) or j + 1 = i + 1 (j = i > subrow)!
  --   That means the (i < r) block is LOWER triangular, the (i > r) block is UPPER triangular, and the (i > r, j < r) block is ZERO!!
  --   Wait: check (i > r, j < r): original row i ≥ r + 1 ≥ 1, original col j + 1 ≤ r < i!
  --   In bidiagIB, for row i ≥ 1 and col c ≥ 1, entry (i, c) is nonzero ONLY when c = i or c = i + 1!
  --   Since c = j + 1 ≤ r < i, entry (i, j + 1) = 0 ALWAYS!!
  --   SO the entire submatrix is BLOCK UPPER TRIANGULAR along {i < r} ⊕ {i ≥ r}, with:
  --     top-left block (size r): LOWER triangular with diagonal (-X^{L-1}, -X^{k_1}, ..., -X^{k_{r-1}})!
  --     bottom-right block (size R + 1 - r): UPPER triangular with diagonal (1 - w_{r+1} X^{k_{r+1}}, ..., 1 - d0)!
  --   Its determinant is therefore the EXACT product of those diagonal entries!!
  have hsub_det : ∀ r : Fin (R + 2),
      ((bidiagIB L ks ws a vs v0 d0).submatrix r.succAbove Fin.succ).det =
        ∏ c : Fin (R + 1),
          if c.val < r.val then
            bidiagIB L ks ws a vs v0 d0 ⟨c.val, by omega⟩ ⟨c.val + 1, by omega⟩
          else
            bidiagIB L ks ws a vs v0 d0 ⟨c.val + 1, by omega⟩ ⟨c.val + 1, by omega⟩ := by
    intro r
    -- Partition Fin (R + 1) via block predicate b c := (r.val ≤ c.val) (false < true)
    let M : Matrix (Fin (R + 1)) (Fin (R + 1)) (Polynomial ℝ) :=
      (bidiagIB L ks ws a vs v0 d0).submatrix r.succAbove Fin.succ
    -- Show M is block upper-triangular for b(c) = (if c.val < r.val then (0, r.val - c.val) else (1, c.val))?
    -- Even simpler! M is directly BlockTriangular for `b : Fin (R + 1) → ℕ := fun c => if c.val < r.val then r.val - 1 - c.val else c.val`!!
    -- WAIT A SECOND!! CHECK THAT!!
    -- Wait: for BlockTriangular M b (entries with b j < b i are 0, i.e., upper triangular in b):
    --   We want M i j = 0 whenever b j < b i!
    --   Check when M i j ≠ 0:
    --     - If i.val < r.val: r.succAbove i = i.castSucc (val = i.val).
    --       Original row = i.val, original col = j.val + 1.
    --       Nonzero only if j.val + 1 = i.val (j = i - 1) OR j.val + 1 = i.val + 1 (j = i)!
    --       So ALWAYS j.val ≤ i.val < r.val!
    --     - If r.val ≤ i.val: r.succAbove i = i.succ (val = i.val + 1 ≥ 1).
    --       Original row = i.val + 1, original col = j.val + 1.
    --       Nonzero only if j.val + 1 = i.val + 1 (j = i) OR j.val + 1 = i.val + 2 (j = i + 1)!
    --       So ALWAYS r.val ≤ i.val ≤ j.val!
    --   NOW define the ordering `b : Fin (R + 1) → ℕ`:
    --     - For c.val < r.val: `b c = r.val - 1 - c.val` (ranges 0 .. r - 1, DECREASING in c.val!)
    --     - For r.val ≤ c.val: `b c = c.val` (ranges r .. R, INCREASING in c.val!)
    --   CHECK `b j < b i → M i j = 0`!
    --     - If i.val < r.val and j.val < r.val: `b j < b i ↔ r - 1 - j < r - 1 - i ↔ i < j`, so j > i, so M i j = 0!
    --     - If i.val < r.val and r.val ≤ j.val: `b i < r ≤ b j`, so `b j < b i` is IMPOSSIBLE!
    --     - If r.val ≤ i.val and j.val < r.val: M i j = 0 ALWAYS (since j < r ≤ i)!
    --     - If r.val ≤ i.val and r.val ≤ j.val: `b j < b i ↔ j < i`, so M i j = 0!
    --   AND `b` IS INJECTIVE on `Fin (R + 1)`!!
    --   SO `Matrix.BlockTriangular.det_of_injective` (or `Matrix.BlockTriangular.det` + single-element fibers) GIVES `M.det = ∏ c, M c c` IN 10 LINES!!
    let b : Fin (R + 1) → ℕ := fun c => if c.val < r.val then r.val - 1 - c.val else c.val
    have hb_inj : Function.Injective b := by
      intro x y hxy
      ext
      dsimp only [b] at hxy
      split_ifs at hxy <;> omega
    have hbt : M.BlockTriangular b := by
      intro i j hij
      dsimp only [M, Matrix.submatrix_apply, bidiagIB]
      by_cases hi : i.val < r.val
      · have hsucc_i : (r.succAbove i).val = i.val := by
          rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def, hi])]; rfl
        have hlt_ji : i.val < j.val := by
          dsimp only [b] at hij
          by_cases hj : j.val < r.val
          · simp only [hi, hj, ↓reduceIte] at hij; omega
          · simp only [hi, hj, ↓reduceIte] at hij; omega
        simp only [hsucc_i, Fin.val_succ]
        have hj0 : j.val + 1 ≠ 0 := by omega
        by_cases hi0 : i.val = 0
        · simp only [hi0, ↓reduceDIte, hj0, ↓reduceIte]
          split_ifs <;> first | rfl | omega
        · have hiR : i.val ≠ R + 1 := by omega
          simp only [hi0, hiR, ↓reduceDIte, hj0, ↓reduceIte]
          split_ifs <;> first | rfl | omega
      · have hsucc_i : (r.succAbove i).val = i.val + 1 := by
          rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega)]; rfl
        have hlt_ji : j.val < i.val := by
          dsimp only [b] at hij
          by_cases hj : j.val < r.val
          · omega
          · simp only [hi, hj, ↓reduceIte] at hij; omega
        have h1 : (r.succAbove i).val ≠ 0 := by omega
        have h2 : j.succ.val ≠ 0 := by simp
        have h3 : j.succ.val ≠ (r.succAbove i).val := by simp [hsucc_i]; omega
        have h4 : j.succ.val ≠ (r.succAbove i).val + 1 := by simp [hsucc_i]; omega
        have h5 : j.succ.val ≠ R + 1 := by simp; omega
        by_cases hiR : (r.succAbove i).val = R + 1
        · have hR0 : R + 1 ≠ 0 := Nat.succ_ne_zero R
          simp only [hiR, hR0, ↓reduceDIte, h2, h5, ↓reduceIte]
        · simp only [h1, hiR, ↓reduceDIte, h2, h3, h4, ↓reduceIte]
    have hdet_eq : M.det = ∏ c : Fin (R + 1), M c c := by
      rw [Matrix.BlockTriangular.det hbt]
      rw [Finset.prod_image (fun x _ y _ h => hb_inj h)]
      refine Finset.prod_congr rfl fun c _ => ?_
      let _inst : Unique { i : Fin (R + 1) // b i = b c } :=
        { default := ⟨c, rfl⟩
          uniq := fun ⟨i, hi⟩ => Subtype.ext (hb_inj hi) }
      rw [Matrix.det_unique]
      rfl
    rw [hdet_eq]
    refine Finset.prod_congr rfl fun c _ => ?_
    dsimp only [M, Matrix.submatrix_apply]
    by_cases hc : c.val < r.val
    · simp only [hc, ↓reduceIte]
      have hs : r.succAbove c = ⟨c.val, by omega⟩ := by
        ext; rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def, hc])]; rfl
      rw [hs]; rfl
    · simp only [hc, ↓reduceIte]
      have hs : r.succAbove c = ⟨c.val + 1, by omega⟩ := by
        ext; rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega)]; rfl
      rw [hs]; rfl
  -- Now evaluate the column-0 sum using hsub_det!
  -- Split r = 0, r = R + 1, and r = j + 1 (j : Fin R)
  have hsum_split :
      ∑ r : Fin (R + 2),
          (-1 : Polynomial ℝ) ^ (r : ℕ) *
            bidiagIB L ks ws a vs v0 d0 r 0 *
            ((bidiagIB L ks ws a vs v0 d0).submatrix r.succAbove Fin.succ).det =
        (bidiagIB L ks ws a vs v0 d0 0 0 *
          ((bidiagIB L ks ws a vs v0 d0).submatrix (0 : Fin (R + 2)).succAbove Fin.succ).det) +
        ((-1 : Polynomial ℝ) ^ (R + 1) * bidiagIB L ks ws a vs v0 d0 (Fin.last (R + 1)) 0 *
          ((bidiagIB L ks ws a vs v0 d0).submatrix (Fin.last (R + 1)).succAbove Fin.succ).det) +
        ∑ j : Fin R,
          (-1 : Polynomial ℝ) ^ (j.val + 1) * bidiagIB L ks ws a vs v0 d0 ⟨j.val + 1, by omega⟩ 0 *
            ((bidiagIB L ks ws a vs v0 d0).submatrix (⟨j.val + 1, by omega⟩ : Fin (R + 2)).succAbove Fin.succ).det := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, Fin.val_castSucc, Fin.val_last]
    have hlast : (Fin.last R).succ = Fin.last (R + 1) := by ext; simp
    rw [hlast]
    have hmid :
        ∑ j : Fin R,
            (-1 : Polynomial ℝ) ^ (j.val + 1) * bidiagIB L ks ws a vs v0 d0 j.castSucc.succ 0 *
              ((bidiagIB L ks ws a vs v0 d0).submatrix j.castSucc.succ.succAbove Fin.succ).det =
          ∑ j : Fin R,
            (-1 : Polynomial ℝ) ^ (j.val + 1) * bidiagIB L ks ws a vs v0 d0 ⟨j.val + 1, by omega⟩ 0 *
              ((bidiagIB L ks ws a vs v0 d0).submatrix (⟨j.val + 1, by omega⟩ : Fin (R + 2)).succAbove Fin.succ).det := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have heq : j.castSucc.succ = (⟨j.val + 1, by omega⟩ : Fin (R + 2)) := by ext; simp
      rw [heq]
    rw [hmid]; ring
  rw [hsum_split]
  -- Evaluate term 0 (r = 0)
  have hT0 :
      bidiagIB L ks ws a vs v0 d0 0 0 *
        ((bidiagIB L ks ws a vs v0 d0).submatrix (0 : Fin (R + 2)).succAbove Fin.succ).det =
      (1 - a) * cyclePoly ks ws * (1 - d0) := by
    rw [hsub_det 0]
    have h00 : bidiagIB L ks ws a vs v0 d0 0 0 = 1 - a := by simp [bidiagIB]
    rw [h00, Fin.prod_univ_castSucc]
    have hlast : bidiagIB L ks ws a vs v0 d0 ⟨(Fin.last R).val + 1, by omega⟩ ⟨(Fin.last R).val + 1, by omega⟩ = 1 - d0 := by
      simp [bidiagIB]
    have hprod_P :
        ∏ i : Fin R, bidiagIB L ks ws a vs v0 d0 ⟨i.castSucc.val + 1, by omega⟩ ⟨i.castSucc.val + 1, by omega⟩ =
          cyclePoly ks ws := by
      unfold cyclePoly
      refine Finset.prod_congr rfl fun i _ => ?_
      have h1 : i.val + 1 ≠ 0 := by omega
      have h2 : i.val + 1 ≠ R + 1 := by omega
      simp only [bidiagIB, Fin.val_castSucc, h1, h2, ↓reduceDIte, ↓reduceIte, Nat.add_sub_cancel]
    simp only [Fin.val_zero, Nat.not_lt_zero, ↓reduceIte, hlast, hprod_P]
    ring
  have hTlast :
      (-1 : Polynomial ℝ) ^ (R + 1) * bidiagIB L ks ws a vs v0 d0 (Fin.last (R + 1)) 0 *
        ((bidiagIB L ks ws a vs v0 d0).submatrix (Fin.last (R + 1)).succAbove Fin.succ).det =
      -(Polynomial.X ^ (L + ∑ j : Fin R, ks j) * v0) := by
    rw [hsub_det (Fin.last (R + 1))]
    have hlast0 : bidiagIB L ks ws a vs v0 d0 (Fin.last (R + 1)) 0 = -(Polynomial.X * v0) := by
      simp [bidiagIB]
    rw [hlast0, Fin.prod_univ_succ]
    have h01 : bidiagIB L ks ws a vs v0 d0 ⟨0, by omega⟩ ⟨1, by omega⟩ = -Polynomial.X ^ (L - 1) := by
      simp [bidiagIB]
    have hprod_Z :
        ∏ i : Fin R, bidiagIB L ks ws a vs v0 d0 ⟨i.val + 1, by omega⟩ ⟨i.val + 1 + 1, by omega⟩ =
          (-1 : Polynomial ℝ) ^ R * Polynomial.X ^ (∑ j : Fin R, ks j) := by
      have hterm : ∀ i : Fin R,
          bidiagIB L ks ws a vs v0 d0 ⟨i.val + 1, by omega⟩ ⟨i.val + 1 + 1, by omega⟩ =
            (-1 : Polynomial ℝ) * Polynomial.X ^ (ks i) := by
        intro i
        have h1 : i.val + 1 ≠ 0 := by omega
        have h2 : i.val + 1 ≠ R + 1 := by omega
        have h3 : i.val + 1 + 1 ≠ 0 := by omega
        have h4 : i.val + 1 + 1 ≠ i.val + 1 := by omega
        simp only [bidiagIB, h1, h2, h3, h4, ↓reduceDIte, ↓reduceIte, Nat.add_sub_cancel]
        ring
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.prod_pow_eq_pow_sum]
    simp only [Fin.val_last, Fin.val_zero, show (0 : ℕ) < R + 1 by omega, ↓reduceIte,
      Fin.val_succ, show ∀ i : Fin R, i.val + 1 < R + 1 from fun i => by omega]
    rw [h01, hprod_Z]
    have hsign : (-1 : Polynomial ℝ) ^ (R + 1) * (-1 : Polynomial ℝ) ^ R = -1 := by
      rw [pow_succ]; have : (-1 : Polynomial ℝ) ^ R * (-1 : Polynomial ℝ) ^ R = 1 := by
        rw [← mul_pow]; norm_num
      linear_combination -this
    have hX : (Polynomial.X : Polynomial ℝ) * Polynomial.X ^ (L - 1) * Polynomial.X ^ (∑ j : Fin R, ks j) =
        Polynomial.X ^ (L + ∑ j : Fin R, ks j) := by
      rw [← pow_succ', show L - 1 + 1 = L by omega, ← pow_add]
    calc
      (-1 : Polynomial ℝ) ^ (R + 1) * -(Polynomial.X * v0) *
          (-Polynomial.X ^ (L - 1) * ((-1 : Polynomial ℝ) ^ R * Polynomial.X ^ ∑ j, ks j))
          = ((-1 : Polynomial ℝ) ^ (R + 1) * (-1 : Polynomial ℝ) ^ R) *
              (Polynomial.X * Polynomial.X ^ (L - 1) * Polynomial.X ^ ∑ j, ks j) * v0 := by ring
      _ = -(Polynomial.X ^ (L + ∑ j : Fin R, ks j) * v0) := by rw [hsign, hX]; ring
  -- Evaluate middle terms (r = j + 1 for j : Fin R)
  have hTmid : ∀ j : Fin R,
      (-1 : Polynomial ℝ) ^ (j.val + 1) * bidiagIB L ks ws a vs v0 d0 ⟨j.val + 1, by omega⟩ 0 *
        ((bidiagIB L ks ws a vs v0 d0).submatrix (⟨j.val + 1, by omega⟩ : Fin (R + 2)).succAbove Fin.succ).det =
      -(Polynomial.X ^ (L + ∑ i : Fin R, if i.val < j.val then ks i else 0) * vs j *
        (∏ i : Fin R, if j.val < i.val then (1 - Polynomial.C (ws i) * Polynomial.X ^ (ks i)) else 1) *
        (1 - d0)) := by
    intro j
    rw [hsub_det ⟨j.val + 1, by omega⟩]
    have hj0 : bidiagIB L ks ws a vs v0 d0 ⟨j.val + 1, by omega⟩ 0 = -(Polynomial.X * vs j) := by
      have h1 : j.val + 1 ≠ 0 := by omega
      have h2 : j.val + 1 ≠ R + 1 := by omega
      simp only [bidiagIB, h1, h2, ↓reduceDIte, Fin.val_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [hj0, Fin.prod_univ_succ]
    have h01 : bidiagIB L ks ws a vs v0 d0 ⟨0, by omega⟩ ⟨1, by omega⟩ = -Polynomial.X ^ (L - 1) := by
      simp [bidiagIB]
    have hsplit_prod :
        (∏ c : Fin R,
          if c.succ.val < j.val + 1 then
            bidiagIB L ks ws a vs v0 d0 ⟨c.succ.val, by omega⟩ ⟨c.succ.val + 1, by omega⟩
          else
            bidiagIB L ks ws a vs v0 d0 ⟨c.succ.val + 1, by omega⟩ ⟨c.succ.val + 1, by omega⟩) =
        ((-1 : Polynomial ℝ) ^ j.val * Polynomial.X ^ (∑ i : Fin R, if i.val < j.val then ks i else 0)) *
        ((∏ i : Fin R, if j.val < i.val then (1 - Polynomial.C (ws i) * Polynomial.X ^ (ks i)) else 1) * (1 - d0)) := by
      have hprod_lt :
          (∏ c : Fin R,
            if c.val < j.val then
              bidiagIB L ks ws a vs v0 d0 ⟨c.val + 1, by omega⟩ ⟨c.val + 2, by omega⟩
            else 1) =
          (-1 : Polynomial ℝ) ^ j.val * Polynomial.X ^ (∑ i : Fin R, if i.val < j.val then ks i else 0) := by
        have hterm : ∀ c : Fin R,
            (if c.val < j.val then
              bidiagIB L ks ws a vs v0 d0 ⟨c.val + 1, by omega⟩ ⟨c.val + 2, by omega⟩
            else 1) =
            (if c.val < j.val then (-1 : Polynomial ℝ) else 1) *
              Polynomial.X ^ (if c.val < j.val then ks c else 0) := by
          intro c
          by_cases hcj : c.val < j.val
          · have h1 : c.val + 1 ≠ 0 := by omega
            have h2 : c.val + 1 ≠ R + 1 := by omega
            have h3 : c.val + 2 ≠ 0 := by omega
            have h4 : c.val + 2 ≠ c.val + 1 := by omega
            have h5 : c.val + 2 = c.val + 1 + 1 := by omega
            simp only [hcj, ↓reduceIte, bidiagIB, h1, h2, h3, h4, h5, ↓reduceDIte, Nat.add_sub_cancel]
            ring
          · simp [hcj]
        simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
        congr 1
        rw [← Finset.prod_filter, Finset.prod_const]
        congr 1
        have hcard : (Finset.univ.filter (fun c : Fin R => c.val < j.val)).card = j.val := by
          have heq : (Finset.univ.filter (fun c : Fin R => c.val < j.val)).image Fin.val = Finset.range j.val := by
            ext x
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
            constructor
            · rintro ⟨c, hc, rfl⟩; exact hc
            · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩
          rw [← Finset.card_image_of_injective _ Fin.val_injective, heq, Finset.card_range]
        exact hcard
      have hprod_ge :
          (∏ c : Fin R,
            if j.val ≤ c.val then
              bidiagIB L ks ws a vs v0 d0 ⟨c.val + 2, by omega⟩ ⟨c.val + 2, by omega⟩
            else 1) =
          (∏ i : Fin R, if j.val < i.val then (1 - Polynomial.C (ws i) * Polynomial.X ^ (ks i)) else 1) * (1 - d0) := by
        have hRpos : 0 < R := Nat.pos_of_ne_zero (by intro h0; subst h0; exact j.elim0)
        set c_last : Fin R := ⟨R - 1, by omega⟩
        have hlast_ge : j.val ≤ c_last.val := by dsimp only [c_last]; omega
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ c_last)]
        have hlast_val : bidiagIB L ks ws a vs v0 d0 ⟨c_last.val + 2, by omega⟩ ⟨c_last.val + 2, by omega⟩ = 1 - d0 := by
          have heq : c_last.val + 2 = R + 1 := by dsimp only [c_last]; omega
          simp [bidiagIB, heq]
        simp only [hlast_ge, ↓reduceIte, hlast_val, mul_comm (1 - d0)]
        congr 1
        rw [← Finset.prod_filter (p := fun c : Fin R => j.val ≤ c.val),
          ← Finset.prod_filter (p := fun i : Fin R => j.val < i.val)]
        refine Finset.prod_bij (fun c hc => ⟨c.val + 1, by
            rw [Finset.mem_filter, Finset.mem_erase] at hc
            have : c.val ≠ R - 1 := fun h => hc.1.1 (Fin.ext h)
            omega⟩) ?_ ?_ ?_ ?_
        · intro c hc
          rw [Finset.mem_filter, Finset.mem_erase] at hc
          rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by dsimp only; omega⟩
        · intro c₁ _ c₂ _ h
          ext; have := congrArg Fin.val h; dsimp only at this; omega
        · intro i hi
          rw [Finset.mem_filter] at hi
          refine ⟨⟨i.val - 1, by omega⟩, ?_, by ext; simp; omega⟩
          rw [Finset.mem_filter, Finset.mem_erase]
          refine ⟨⟨?_, Finset.mem_univ _⟩, by dsimp only; omega⟩
          intro h; have := congrArg Fin.val h; dsimp only [c_last] at this; omega
        · intro c hc
          rw [Finset.mem_filter, Finset.mem_erase] at hc
          have hne_last : c.val ≠ R - 1 := fun h => hc.1.1 (Fin.ext h)
          have h1 : c.val + 2 ≠ 0 := by omega
          have h2 : c.val + 2 ≠ R + 1 := by omega
          have hsub : c.val + 2 - 1 = c.val + 1 := by omega
          simp only [bidiagIB, h1, h2, ↓reduceDIte, ↓reduceIte, hsub]
      rw [← hprod_lt, ← hprod_ge, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun c _ => ?_
      simp only [Fin.val_succ]
      by_cases hcj : c.val < j.val
      · have h1 : c.val + 1 < j.val + 1 := by omega
        have h2 : ¬ j.val ≤ c.val := by omega
        simp [hcj, h1, h2]
      · have h1 : ¬ c.val + 1 < j.val + 1 := by omega
        have h2 : j.val ≤ c.val := by omega
        simp [hcj, h1, h2]
    simp only [Fin.val_zero, show (0 : ℕ) < j.val + 1 by omega, ↓reduceIte]
    rw [h01, hsplit_prod]
    have hsign : (-1 : Polynomial ℝ) ^ (j.val + 1) * (-1 : Polynomial ℝ) ^ j.val = -1 := by
      rw [pow_succ]
      have : (-1 : Polynomial ℝ) ^ j.val * (-1 : Polynomial ℝ) ^ j.val = 1 := by
        rw [← mul_pow]; norm_num
      linear_combination -this
    have hX : (Polynomial.X : Polynomial ℝ) * Polynomial.X ^ (L - 1) * Polynomial.X ^ (∑ i : Fin R, if i.val < j.val then ks i else 0) =
        Polynomial.X ^ (L + ∑ i : Fin R, if i.val < j.val then ks i else 0) := by
      rw [← pow_succ', show L - 1 + 1 = L by omega, ← pow_add]
    calc
      (-1 : Polynomial ℝ) ^ (j.val + 1) * -(Polynomial.X * vs j) *
          (-Polynomial.X ^ (L - 1) *
            (((-1 : Polynomial ℝ) ^ j.val * Polynomial.X ^ ∑ i : Fin R, if i.val < j.val then ks i else 0) *
              ((∏ i : Fin R, if j.val < i.val then (1 - Polynomial.C (ws i) * Polynomial.X ^ (ks i)) else 1) * (1 - d0))))
          = ((-1 : Polynomial ℝ) ^ (j.val + 1) * (-1 : Polynomial ℝ) ^ j.val) *
              (Polynomial.X * Polynomial.X ^ (L - 1) * Polynomial.X ^ ∑ i : Fin R, if i.val < j.val then ks i else 0) *
              vs j * (∏ i : Fin R, if j.val < i.val then (1 - Polynomial.C (ws i) * Polynomial.X ^ (ks i)) else 1) * (1 - d0) := by
            ring
      _ = -(Polynomial.X ^ (L + ∑ i : Fin R, if i.val < j.val then ks i else 0) * vs j *
            (∏ i : Fin R, if j.val < i.val then (1 - Polynomial.C (ws i) * Polynomial.X ^ (ks i)) else 1) * (1 - d0)) := by
            rw [hsign, hX]; ring
  rw [hT0, hTlast]
  simp_rw [hTmid, Finset.sum_neg_distrib]
  ring

/-! ### Part 4: Kernel-friendly `Nat`-bitmask reachability checker for `nnz` & `k₀` -/

/-- Build bitmask adjacency array of length `D` from edge list `(u, v)`. -/
def buildAdjMask (D : ℕ) (edges : List (ℕ × ℕ)) : Array ℕ :=
  edges.foldl (fun arr (u, v) =>
    if h : u < arr.size then arr.set u (arr[u] ||| (1 <<< v)) h else arr)
    (Array.replicate D 0)

/-- Propagate a single reachability bitmask one step along `adj` (structural recursion on `k`). -/
def stepMaskAux (adj : Array ℕ) (mask : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k + 1, acc =>
    let acc' := if (mask >>> k) &&& 1 == 1 then acc ||| adj.getD k 0 else acc
    stepMaskAux adj mask k acc'

def stepMask (D : ℕ) (adj : Array ℕ) (mask : ℕ) : ℕ :=
  stepMaskAux adj mask D 0

def iterStepMask (D : ℕ) (adj : Array ℕ) : ℕ → ℕ → ℕ
  | 0, mask => mask
  | n + 1, mask => iterStepMask D adj n (stepMask D adj mask)

/-- Boolean matrix multiplication on `Array ℕ` bitmasks of width `D`. -/
def boolMatMul (D : ℕ) (A B : Array ℕ) : Array ℕ :=
  A.map (fun row => stepMask D B row)

def idMask (D : ℕ) : Array ℕ :=
  Array.ofFn (fun i : Fin D => 1 <<< i.val)

/-- Binary exponentiation of boolean adjacency matrix by structural recursion on `fuel`. -/
def boolMatPowAux (D : ℕ) : ℕ → Array ℕ → Array ℕ → ℕ → Array ℕ
  | 0, acc, _, _ => acc
  | fuel + 1, acc, base, e =>
    if e == 0 then acc
    else
      let acc' := if e % 2 == 1 then boolMatMul D acc base else acc
      boolMatPowAux D fuel acc' (boolMatMul D base base) (e / 2)

def boolMatPow (D : ℕ) (adj : Array ℕ) (e : ℕ) : Array ℕ :=
  boolMatPowAux D (e + 1) (idMask D) adj e

def checkAllOnes (D : ℕ) (M : Array ℕ) : Bool :=
  let target := (1 <<< D) - 1
  M.size == D && M.all (fun row => row == target)

def checkBitZero (mask j : ℕ) : Bool :=
  ((mask >>> j) &&& 1) == 0

/-! ### Soundness of bitmask reachability for nonnegative real matrices -/

/-- A bitmask array `M` is a sound lower bound for `A^e` if every set bit implies `(A^e)_{ij} > 0`. -/
def MaskSoundLower {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) (M : Array ℕ) : Prop :=
  ∃ hsz : M.size = D, ∀ i j : Fin D, (((M[i.val]'(hsz ▸ i.isLt)) >>> j.val) &&& 1) = 1 → 0 < A i j

/-- A row bitmask `mask` is a sound upper bound for row `i` of `A^e` if every zero bit implies `(A^e)_{ij} = 0`. -/
def RowSoundUpper {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) (i : Fin D) (mask : ℕ) : Prop :=
  ∀ j : Fin D, ((mask >>> j.val) &&& 1) = 0 → A i j = 0

lemma and_one_eq_one_iff_testBit (x j : ℕ) :
    ((x >>> j) &&& 1 = 1) ↔ x.testBit j = true := by
  rw [Nat.testBit, Nat.and_one_is_mod]
  cases h : (x >>> j) % 2 with
  | zero => simp [h]
  | succ k =>
    have hlt : (x >>> j) % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have hk : k = 0 := by omega
    subst hk; simp [h]

lemma testBit_or_iff (a b j : ℕ) :
    (((a ||| b) >>> j) &&& 1 = 1) ↔ (((a >>> j) &&& 1 = 1) ∨ ((b >>> j) &&& 1 = 1)) := by
  simp only [and_one_eq_one_iff_testBit, Nat.testBit_or, Bool.or_eq_true]

lemma testBit_shiftLeft_one (v j : ℕ) :
    (((1 <<< v) >>> j) &&& 1 = 1) ↔ v = j := by
  rw [and_one_eq_one_iff_testBit, Nat.testBit_shiftLeft]
  by_cases hle : v ≤ j
  · simp only [hle, decide_true, Bool.true_and]
    by_cases heq : j - v = 0
    · rw [heq]; simp; omega
    · have htb : (1 : ℕ).testBit (j - v) = false := by
        cases h : (1 : ℕ).testBit (j - v)
        · rfl
        · exfalso; exact heq (Nat.testBit_one_eq_true_iff_self_eq_zero.mp h)
      simp [htb]; omega
  · simp [hle]; omega

private lemma stepMaskAux_bit_one (adj : Array ℕ) (mask : ℕ) (j : ℕ) :
    ∀ k acc : ℕ,
      (((stepMaskAux adj mask k acc >>> j) &&& 1) = 1) ↔
        (((acc >>> j) &&& 1) = 1) ∨
        ∃ m : ℕ, m < k ∧ ((mask >>> m) &&& 1) = 1 ∧ (((adj.getD m 0) >>> j) &&& 1) = 1 := by
  intro k
  induction k with
  | zero => intro acc; simp [stepMaskAux]
  | succ k ih =>
    intro acc
    simp only [stepMaskAux]
    rw [ih]
    by_cases hm : ((mask >>> k) &&& 1 == 1) = true
    · simp only [hm, ↓reduceIte, testBit_or_iff]
      have hm1 : (mask >>> k) &&& 1 = 1 := beq_iff_eq.mp hm
      constructor
      · rintro ((hacc | hadj) | ⟨m, hmk, hm_bit, hadj_m⟩)
        · exact Or.inl hacc
        · exact Or.inr ⟨k, Nat.lt_succ_self k, hm1, hadj⟩
        · exact Or.inr ⟨m, Nat.lt_succ_of_lt hmk, hm_bit, hadj_m⟩
      · rintro (hacc | ⟨m, hmk, hm_bit, hadj_m⟩)
        · exact Or.inl (Or.inl hacc)
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hmk with hlt | rfl
          · exact Or.inr ⟨m, hlt, hm_bit, hadj_m⟩
          · exact Or.inl (Or.inr hadj_m)
    · have hm0 : ¬ ((mask >>> k) &&& 1 = 1) := fun h => hm (beq_iff_eq.mpr h)
      have hmf : ((mask >>> k) &&& 1 == 1) = false := Bool.eq_false_iff.mpr hm
      simp only [hmf, Bool.false_eq_true, ↓reduceIte]
      constructor
      · rintro (hacc | ⟨m, hmk, hm_bit, hadj_m⟩)
        · exact Or.inl hacc
        · exact Or.inr ⟨m, Nat.lt_succ_of_lt hmk, hm_bit, hadj_m⟩
      · rintro (hacc | ⟨m, hmk, hm_bit, hadj_m⟩)
        · exact Or.inl hacc
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hmk with hlt | rfl
          · exact Or.inr ⟨m, hlt, hm_bit, hadj_m⟩
          · exact (hm0 hm_bit).elim

lemma stepMask_bit_one {D : ℕ} (adj : Array ℕ) (mask : ℕ) (j : ℕ) :
    (((stepMask D adj mask >>> j) &&& 1) = 1) ↔
      ∃ m : Fin D, ((mask >>> m.val) &&& 1) = 1 ∧ (((adj.getD m.val 0) >>> j) &&& 1) = 1 := by
  unfold stepMask
  rw [stepMaskAux_bit_one]
  simp only [Nat.zero_shiftRight, Nat.zero_and, zero_ne_one, false_or]
  constructor
  · rintro ⟨m, hm, h1, h2⟩; exact ⟨⟨m, hm⟩, h1, h2⟩
  · rintro ⟨m, h1, h2⟩; exact ⟨m.val, m.isLt, h1, h2⟩

lemma maskSoundLower_id {D : ℕ} : MaskSoundLower (1 : Matrix (Fin D) (Fin D) ℝ) (idMask D) := by
  refine ⟨by simp [idMask], fun i j hij => ?_⟩
  simp only [idMask, Array.getElem_ofFn, testBit_shiftLeft_one] at hij
  have heq : i = j := Fin.ext hij
  subst heq; simp

lemma maskSoundLower_mul {D : ℕ} {A B : Matrix (Fin D) (Fin D) ℝ}
    (hA_nn : ∀ i j, 0 ≤ A i j) (hB_nn : ∀ i j, 0 ≤ B i j)
    {MA MB : Array ℕ} (hMA : MaskSoundLower A MA) (hMB : MaskSoundLower B MB) :
    MaskSoundLower (A * B) (boolMatMul D MA MB) := by
  obtain ⟨hMA_sz, hMA_pos⟩ := hMA
  obtain ⟨hMB_sz, hMB_pos⟩ := hMB
  refine ⟨by simp [boolMatMul, hMA_sz], fun i j hij => ?_⟩
  simp only [boolMatMul, Array.getElem_map] at hij
  obtain ⟨m, hm1, hm2⟩ := (stepMask_bit_one MB _ j.val).mp hij
  have hget : MB.getD m.val 0 = MB[m.val]'(hMB_sz ▸ m.isLt) := by
    simp [Array.getD, hMB_sz, m.isLt]
  rw [hget] at hm2
  have hAm : 0 < A i m := hMA_pos i m hm1
  have hBm : 0 < B m j := hMB_pos m j hm2
  rw [Matrix.mul_apply]
  exact Finset.sum_pos' (fun k _ => mul_nonneg (hA_nn i k) (hB_nn k j))
    ⟨m, Finset.mem_univ m, mul_pos hAm hBm⟩

lemma matrix_pow_nonneg {D : ℕ} {A : Matrix (Fin D) (Fin D) ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    ∀ e : ℕ, ∀ i j : Fin D, 0 ≤ (A ^ e) i j
  | 0, i, j => by by_cases h : i = j <;> simp [h]
  | e + 1, i, j => by
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (matrix_pow_nonneg hA e i k) (hA k j)

private lemma maskSoundLower_powAux {D : ℕ} {A : Matrix (Fin D) (Fin D) ℝ}
    (hA_nn : ∀ i j, 0 ≤ A i j) :
    ∀ (fuel : ℕ) (acc base : Array ℕ) (e_acc e_base e : ℕ),
      e ≤ fuel →
      MaskSoundLower (A ^ e_acc) acc →
      MaskSoundLower (A ^ e_base) base →
      MaskSoundLower (A ^ (e_acc + e * e_base)) (boolMatPowAux D fuel acc base e) := by
  intro fuel
  induction fuel with
  | zero =>
    intro acc base e_acc e_base e he hacc _
    have he0 : e = 0 := by omega
    subst he0
    simpa [boolMatPowAux] using hacc
  | succ fuel ih =>
    intro acc base e_acc e_base e he hacc hbase
    unfold boolMatPowAux
    by_cases he0 : e = 0
    · subst he0; simpa using hacc
    · have hbeq : (e == 0) = false := beq_false_of_ne he0
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hbase2 : MaskSoundLower (A ^ (2 * e_base)) (boolMatMul D base base) := by
        rw [two_mul, pow_add]
        exact maskSoundLower_mul (matrix_pow_nonneg hA_nn e_base) (matrix_pow_nonneg hA_nn e_base)
          hbase hbase
      by_cases hodd : e % 2 = 1
      · have hmod : (e % 2 == 1) = true := beq_iff_eq.mpr hodd
        simp only [hmod, ↓reduceIte]
        have hacc' : MaskSoundLower (A ^ (e_acc + e_base)) (boolMatMul D acc base) := by
          rw [pow_add]
          exact maskSoundLower_mul (matrix_pow_nonneg hA_nn e_acc) (matrix_pow_nonneg hA_nn e_base)
            hacc hbase
        have hidx : e_acc + e * e_base = (e_acc + e_base) + (e / 2) * (2 * e_base) := by
          have : e = 2 * (e / 2) + 1 := by omega
          calc
            e_acc + e * e_base = e_acc + (2 * (e / 2) + 1) * e_base := by rw [← this]
            _ = (e_acc + e_base) + (e / 2) * (2 * e_base) := by ring
        rw [hidx]
        exact ih _ _ (e_acc + e_base) (2 * e_base) (e / 2) (by omega) hacc' hbase2
      · have hmod : (e % 2 == 1) = false := beq_false_of_ne hodd
        simp only [hmod, Bool.false_eq_true, ↓reduceIte]
        have hidx : e_acc + e * e_base = e_acc + (e / 2) * (2 * e_base) := by
          have : e = 2 * (e / 2) := by omega
          calc
            e_acc + e * e_base = e_acc + (2 * (e / 2)) * e_base := by rw [← this]
            _ = e_acc + (e / 2) * (2 * e_base) := by ring
        rw [hidx]
        exact ih _ _ e_acc (2 * e_base) (e / 2) (by omega) hacc hbase2

lemma maskSoundLower_pow {D : ℕ} {A : Matrix (Fin D) (Fin D) ℝ}
    (hA_nn : ∀ i j, 0 ≤ A i j) {adj : Array ℕ} (hadj : MaskSoundLower A adj) (e : ℕ) :
    MaskSoundLower (A ^ e) (boolMatPow D adj e) := by
  have h := maskSoundLower_powAux hA_nn (e + 1) (idMask D) adj 0 1 e (by omega)
    (by simpa using maskSoundLower_id) (by simpa using hadj)
  simpa [boolMatPow] using h

lemma all_pos_of_checkAllOnes {D : ℕ} {A : Matrix (Fin D) (Fin D) ℝ}
    (hA_nn : ∀ i j, 0 ≤ A i j) {adj : Array ℕ} (hadj : MaskSoundLower A adj) (e : ℕ)
    (hchk : checkAllOnes D (boolMatPow D adj e) = true) :
    ∀ i j : Fin D, 0 < (A ^ e) i j := by
  obtain ⟨hsz, hpos⟩ := maskSoundLower_pow hA_nn hadj e
  unfold checkAllOnes at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, Array.all_eq_true] at hchk
  intro i j
  refine hpos i j ?_
  have hi : i.val < (boolMatPow D adj e).size := by omega
  have hrow : (boolMatPow D adj e)[i.val]'hi = (1 <<< D) - 1 :=
    hchk.2 i.val hi
  rw [hrow, and_one_eq_one_iff_testBit]
  have h1 : 1 <<< D = 2 ^ D := by rw [Nat.shiftLeft_eq, one_mul]
  rw [h1, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true j.isLt

lemma rowSoundUpper_iter {D : ℕ} {A : Matrix (Fin D) (Fin D) ℝ}
    {adj : Array ℕ} (hadj_sz : adj.size = D)
    (hadj_ub : ∀ u v : Fin D, (((adj[u.val]'(hadj_sz ▸ u.isLt)) >>> v.val) &&& 1) = 0 → A u v = 0)
    (i : Fin D) :
    ∀ e : ℕ, RowSoundUpper (A ^ e) i (iterStepMask D adj e (1 <<< i.val)) := by
  intro e
  induction e with
  | zero =>
    intro j hj
    have hne : i ≠ j := by
      intro heq; subst heq
      have h1 : (((1 <<< i.val) >>> i.val) &&& 1) = 1 := (testBit_shiftLeft_one i.val i.val).mpr rfl
      dsimp only [iterStepMask] at hj
      rw [h1] at hj; exact absurd hj (by decide)
    simp [hne]
  | succ e ih =>
    intro j hj
    have hstep_eq : iterStepMask D adj (e + 1) (1 <<< i.val) =
        stepMask D adj (iterStepMask D adj e (1 <<< i.val)) := by
      clear ih hj
      have hgen : ∀ n mask, iterStepMask D adj (n + 1) mask = stepMask D adj (iterStepMask D adj n mask) := by
        intro n
        induction n with
        | zero => intro mask; rfl
        | succ n ihn => intro mask; exact ihn (stepMask D adj mask)
      exact hgen e (1 <<< i.val)
    rw [hstep_eq] at hj
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk_bit : ((iterStepMask D adj e (1 <<< i.val) >>> k.val) &&& 1) = 0
    · rw [ih k hk_bit, zero_mul]
    · have hk1 : ((iterStepMask D adj e (1 <<< i.val) >>> k.val) &&& 1) = 1 := by
        have hlt : ((iterStepMask D adj e (1 <<< i.val) >>> k.val) &&& 1) < 2 := by
          rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by norm_num)
        omega
      have hkj0 : (((adj[k.val]'(hadj_sz ▸ k.isLt)) >>> j.val) &&& 1) = 0 := by
        by_contra hne0
        have hkj1 : (((adj[k.val]'(hadj_sz ▸ k.isLt)) >>> j.val) &&& 1) = 1 := by
          have hlt : (((adj[k.val]'(hadj_sz ▸ k.isLt)) >>> j.val) &&& 1) < 2 := by
            rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by norm_num)
          omega
        have hget : adj.getD k.val 0 = adj[k.val]'(hadj_sz ▸ k.isLt) := by simp [Array.getD, hadj_sz, k.isLt]
        have h1 := (stepMask_bit_one adj (iterStepMask D adj e (1 <<< i.val)) j.val).mpr
          ⟨k, hk1, by rw [hget]; exact hkj1⟩
        omega
      rw [hadj_ub k j hkj0, mul_zero]

lemma zero_entry_of_checkBitZero {D : ℕ} {A : Matrix (Fin D) (Fin D) ℝ}
    {adj : Array ℕ} (hadj_sz : adj.size = D)
    (hadj_ub : ∀ u v : Fin D, (((adj[u.val]'(hadj_sz ▸ u.isLt)) >>> v.val) &&& 1) = 0 → A u v = 0)
    (e : ℕ) (i j : Fin D)
    (hchk : checkBitZero (iterStepMask D adj e (1 <<< i.val)) j.val = true) :
    (A ^ e) i j = 0 := by
  unfold checkBitZero at hchk
  exact rowSoundUpper_iter hadj_sz hadj_ub i e j (beq_iff_eq.mp hchk)

end BoyleHandelman.Proofs
