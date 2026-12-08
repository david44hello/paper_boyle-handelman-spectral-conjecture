/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import BoyleHandelman.Proofs.ExamplesData
import all BoyleHandelman.Proofs.ExamplesCore
import all BoyleHandelman.Proofs.ExamplesData
public import BoyleHandelman.Proofs.ExamplesSubdiv
import all BoyleHandelman.Proofs.ExamplesSubdiv
import all BoyleHandelman.Defs.Basic
import all BoyleHandelman.Defs.Construction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace BoyleHandelman.Proofs

open BoyleHandelman

/-! ### Part 1: Soundness of single-pass `bidiagFold` / `bidiagDetList` and generic `verify_cert` -/

lemma listToPoly_coeff {α : Type} (toReal : α → ℝ) :
    ∀ (p : List α) (m : ℕ),
      (listToPoly toReal p).coeff m = if h : m < p.length then toReal p[m] else 0
  | [], m => by simp [listToPoly]
  | c :: cs, 0 => by simp [listToPoly]
  | c :: cs, m + 1 => by
    simp only [listToPoly, Polynomial.coeff_add, Polynomial.coeff_C, Nat.succ_ne_zero, ↓reduceIte,
      zero_add, Polynomial.coeff_X_mul, listToPoly_coeff toReal cs m, List.length_cons]
    by_cases h : m < cs.length
    · have h' : m + 1 < cs.length + 1 := by omega
      simp [h, h']
    · have h' : ¬ m + 1 < cs.length + 1 := by omega
      simp [h, h']

private lemma bidiagFold_sound {α : Type} {cr : ConcreteRing α} {toReal : α → ℝ}
    (hs : ConcreteRingSound cr toReal) :
    ∀ {R : ℕ} (ks : Fin R → ℕ) (ws : Fin R → α) (vs : Fin R → List α),
      let triples := List.ofFn fun j : Fin R => (ks j, ws j, vs j)
      let res := bidiagFold cr triples
      listToPoly toReal res.1 = cyclePoly ks (fun j => toReal (ws j)) ∧
      listToPoly toReal res.2.1 =
        (∑ j : Fin R,
          Polynomial.X ^ (∑ i : Fin R, if i.val < j.val then ks i else 0) *
            listToPoly toReal (vs j) *
            (∏ i : Fin R, if j.val < i.val then
              (1 - Polynomial.C (toReal (ws i)) * Polynomial.X ^ (ks i)) else 1)) ∧
      res.2.2 = ∑ j : Fin R, ks j := by
  intro R
  induction R with
  | zero =>
    intro ks ws vs
    simp [bidiagFold, listToPoly, hs.map_one, cyclePoly]
  | succ R ih =>
    intro ks ws vs
    dsimp only
    rw [List.ofFn_succ]
    unfold bidiagFold
    obtain ⟨hP, hS, hK⟩ := ih (fun j => ks j.succ) (fun j => ws j.succ) (fun j => vs j.succ)
    refine ⟨?_, ?_, ?_⟩
    · rw [listToPoly_mulCycle hs, hP]
      unfold cyclePoly
      rw [Fin.prod_univ_succ]
    · rw [listToPoly_add hs, listToPoly_mul hs, listToPoly_shift hs, hP, hS]
      rw [Fin.sum_univ_succ]
      congr 1
      · simp only [Fin.val_zero, Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero, pow_zero, one_mul]
        congr 1
        rw [Fin.prod_univ_succ]
        simp only [Fin.val_zero, lt_irrefl, ↓reduceIte, one_mul, Fin.val_succ, Nat.zero_lt_succ]
        rfl
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hpref : (∑ i : Fin (R + 1), if i.val < j.succ.val then ks i else 0) =
            ks 0 + ∑ i : Fin R, if i.val < j.val then ks i.succ else 0 := by
          rw [Fin.sum_univ_succ]
          simp only [Fin.val_zero, Fin.val_succ, Nat.zero_lt_succ, ↓reduceIte, Nat.succ_lt_succ_iff]
        have hsuf : (∏ i : Fin (R + 1), if j.succ.val < i.val then
              (1 - Polynomial.C (toReal (ws i)) * Polynomial.X ^ (ks i)) else 1) =
            ∏ i : Fin R, if j.val < i.val then
              (1 - Polynomial.C (toReal (ws i.succ)) * Polynomial.X ^ (ks i.succ)) else 1 := by
          rw [Fin.prod_univ_succ]
          simp only [Fin.val_zero, Fin.val_succ, Nat.not_lt_zero, ↓reduceIte, one_mul, Nat.succ_lt_succ_iff]
        rw [hpref, hsuf, pow_add]; ring
    · dsimp only
      rw [hK, Fin.sum_univ_succ]

lemma bidiagDetList_sound {α : Type} {cr : ConcreteRing α} {toReal : α → ℝ}
    (hs : ConcreteRingSound cr toReal) {R : ℕ} (L : ℕ) (hL : 1 ≤ L)
    (ks : Fin R → ℕ) (ws : Fin R → α) (a : List α) (vs : Fin R → List α) (v0 d0 : List α) :
    listToPoly toReal (bidiagDetList cr L (List.ofFn fun j : Fin R => (ks j, ws j, vs j)) a v0 d0) =
      (bidiagIB L ks (fun j => toReal (ws j)) (listToPoly toReal a)
        (fun j => listToPoly toReal (vs j)) (listToPoly toReal v0) (listToPoly toReal d0)).det := by
  unfold bidiagDetList
  obtain ⟨hP, hS, hK⟩ := bidiagFold_sound hs ks ws vs
  rw [listToPoly_sub hs, listToPoly_mul hs, listToPoly_sub hs, listToPoly_mul hs,
    listToPoly_sub hs, listToPoly_sub hs, listToPoly_shift hs, listToPoly_shift hs,
    hP, hS, hK]
  have h1 : listToPoly toReal [cr.one] = 1 := by simp [listToPoly, hs.map_one]
  rw [h1, bidiagIB_det_eq L hL]
  rw [sub_mul]
  congr 1
  congr 1
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_add]; ring

/-- Structurally recursive polynomial equality for kernel `decide` (avoids well-founded recursion). -/
def polyEqFast {α : Type} (cr : ConcreteRing α) : List α → List α → Bool
  | [], qs => qs.all (fun b => cr.eqVal b cr.zero)
  | a :: ps, [] => cr.eqVal a cr.zero && ps.all (fun x => cr.eqVal x cr.zero)
  | a :: ps, b :: qs => cr.eqVal a b && polyEqFast cr ps qs

private lemma listToPoly_eq_zero_of_all {α : Type} {cr : ConcreteRing α} {toReal : α → ℝ}
    (hs : ConcreteRingSound cr toReal) :
    ∀ {p : List α}, p.all (fun x => cr.eqVal x cr.zero) = true → listToPoly toReal p = 0
  | [], _ => rfl
  | a :: ps, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [listToPoly, hs.eq_sound _ _ h.1, hs.map_zero, map_zero, zero_add,
      listToPoly_eq_zero_of_all hs h.2, mul_zero]

private lemma listToPoly_eq_of_polyEqFast {α : Type} {cr : ConcreteRing α} {toReal : α → ℝ}
    (hs : ConcreteRingSound cr toReal) :
    ∀ {p q : List α}, polyEqFast cr p q = true → listToPoly toReal p = listToPoly toReal q
  | [], qs, h => by simp [listToPoly, listToPoly_eq_zero_of_all hs h]
  | a :: ps, [], h => by
    simp only [polyEqFast, Bool.and_eq_true] at h
    simp only [listToPoly, hs.eq_sound _ _ h.1, hs.map_zero, map_zero, zero_add,
      listToPoly_eq_zero_of_all hs h.2, mul_zero]
  | a :: ps, b :: qs, h => by
    simp only [polyEqFast, Bool.and_eq_true] at h
    simp only [listToPoly, hs.eq_sound _ _ h.1, listToPoly_eq_of_polyEqFast hs h.2]

/-- Decidable certificate verification predicate checked by pure kernel `decide`. -/
def checkCert {α : Type} (cr : ConcreteRing α) (isPos isZero : α → Bool)
    (cert : CertData α) : Bool :=
  let okSizes :=
    (3 ≤ cert.L) && (2 ≤ cert.dStar) && (cert.dStar ≤ cert.L - 1) && (1 ≤ cert.k0) &&
    (cert.ks.length == cert.R) && (cert.ws.length == cert.R) && (cert.vs.length == cert.R) &&
    (cert.a.length == cert.L) && (cert.aPos.length == cert.L - 2) &&
    (cert.v0.length == cert.dStar) &&
    (cert.d0.length == cert.dStar + 1) && (cert.d0Pos.length == cert.dStar - 1) &&
    (cert.witI < cert.D) && (cert.witJ < cert.D)
  if okSizes = true then
    let ksFn : Fin cert.R → ℕ := fun j => cert.ks.getD j.val 0
    let wsFn : Fin cert.R → α := fun j => cert.ws.getD j.val cr.zero
    let vsFn : Fin cert.R → List α := fun j => cert.vs.getD j.val []
    let aPosFn : Fin (cert.L - 2) → Bool := fun p => cert.aPos.getD p.val false
    let d0PosFn : Fin (cert.dStar - 1) → Bool := fun p => cert.d0Pos.getD p.val false
    let okKs := (List.finRange cert.R).all fun j => (2 ≤ ksFn j) && (ksFn j ≤ cert.dStar)
    let okD := (∑ j : Fin cert.R, ksFn j) + 2 * cert.L + cert.dStar - 3 == cert.D
    let okWs := cert.ws.all isPos
    let okA01 := isZero (cert.a.getD 0 cr.zero) && isZero (cert.a.getD 1 cr.zero)
    let okA := (List.finRange (cert.L - 2)).all fun p =>
      if aPosFn p then isPos (cert.a.getD (p.val + 2) cr.zero)
      else isZero (cert.a.getD (p.val + 2) cr.zero)
    let okVs := (List.finRange cert.R).all fun j =>
      ((vsFn j).length == ksFn j) && (vsFn j).all isPos
    let okV0 := cert.v0.all isPos
    let okD001 := isZero (cert.d0.getD 0 cr.zero) && isZero (cert.d0.getD 1 cr.zero)
    let okD0 := (List.finRange (cert.dStar - 1)).all fun p =>
      if d0PosFn p then isPos (cert.d0.getD (p.val + 2) cr.zero)
      else isZero (cert.d0.getD (p.val + 2) cr.zero)
    let triples := (List.finRange cert.R).map fun j => (ksFn j, wsFn j, vsFn j)
    let okDet := polyEqFast cr (bidiagDetList cr cert.L triples cert.a cert.v0 cert.d0) cert.q
    let edges := subdivEdgeList cert.L cert.dStar ksFn aPosFn d0PosFn
    let okNnz := (edges.length == cert.nnz) && edges.Nodup &&
      edges.all (fun p => p.1 < cert.D && p.2 < cert.D)
    let adj := buildAdjMask cert.D edges
    let revAdj := buildRevAdjMask cert.D edges
    let okPrim := checkHubCover cert.D cert.k0 adj revAdj cert.hubSpecs
    let okWit := checkBitZero (iterStepMask cert.D adj (cert.k0 - 1) (1 <<< cert.witI)) cert.witJ
    okKs && okD && okWs && okA01 && okA && okVs && okV0 && okD001 && okD0 &&
      okDet && okNnz && okPrim && okWit
  else false

/-- Generic certificate verification theorem: turns a single `decide` call on `checkCert`
into a complete proof of `MatrixOverRNonneg`, `IsPrimitive`, `det(I - tA) = q`, `matrixNnz`,
and `HasExactPrimitivityExp`. -/
theorem verify_cert {α : Type} (cr : ConcreteRing α) (toReal : α → ℝ)
    (hs : ConcreteRingSound cr toReal) (S : Subring ℝ)
    (hmem : ∀ x : α, toReal x ∈ S)
    (isPos isZero : α → Bool)
    (hpos : ∀ x : α, isPos x = true → 0 < toReal x)
    (hzero : ∀ x : α, isZero x = true → toReal x = 0)
    (cert : CertData α)
    (hchk : checkCert cr isPos isZero cert = true) :
    ∃ A : Matrix (Fin cert.D) (Fin cert.D) ℝ,
      MatrixOverRNonneg S A ∧
      IsPrimitive A ∧
      (charMatRecip A).det = listToPoly toReal cert.q ∧
      matrixNnz A = cert.nnz ∧
      HasExactPrimitivityExp A cert.k0 := by
  unfold checkCert at hchk
  dsimp only at hchk
  split_ifs at hchk with hsz
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hsz
  rcases hsz with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hL3, hdStar2⟩, hdStar_le⟩, hk0_pos⟩, hks_len⟩, hws_len⟩, hvs_len⟩,
    ha_len⟩, haPos_len⟩, hv0_len⟩, hd0_len⟩, hd0Pos_len⟩, hwitI⟩, hwitJ⟩
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hokKs, hokD⟩, hokWs⟩, hokA01⟩, hokA⟩, hokVs⟩, hokV0⟩, hokD001⟩,
    hokD0⟩, hokDet⟩, ⟨⟨hokNnz_len, hokNodup⟩, hokBounds⟩⟩, hokPrim⟩, hokWit⟩
  let ksFn : Fin cert.R → ℕ := fun j => cert.ks.getD j.val 0
  let wsFn : Fin cert.R → α := fun j => cert.ws.getD j.val cr.zero
  let vsFn : Fin cert.R → List α := fun j => cert.vs.getD j.val []
  let aPosFn : Fin (cert.L - 2) → Bool := fun p => cert.aPos.getD p.val false
  let d0PosFn : Fin (cert.dStar - 1) → Bool := fun p => cert.d0Pos.getD p.val false
  have hks_ge2 : ∀ j : Fin cert.R, 2 ≤ ksFn j := fun j => (hokKs j).1
  have hks_le : ∀ j : Fin cert.R, ksFn j ≤ cert.dStar := fun j => (hokKs j).2
  have hws_pos : ∀ j : Fin cert.R, 0 < toReal (wsFn j) := by
    intro j
    have hj : j.val < cert.ws.length := by omega
    have hget : wsFn j = cert.ws[j.val] := List.getD_eq_getElem _ _ hj
    rw [hget]
    exact hpos _ (hokWs _ (List.getElem_mem hj))
  set aP := listToPoly toReal cert.a
  set vsP : Fin cert.R → Polynomial ℝ := fun j => listToPoly toReal (vsFn j)
  set v0P := listToPoly toReal cert.v0
  set d0P := listToPoly toReal cert.d0
  have ha_0 : aP.coeff 0 = 0 := by
    rw [listToPoly_coeff]; have h0 : 0 < cert.a.length := by omega
    simp only [h0, ↓reduceDIte]
    have hget : cert.a.getD 0 cr.zero = cert.a[0] := List.getD_eq_getElem _ _ h0
    rw [← hget]; exact hzero _ hokA01.1
  have ha_1 : aP.coeff 1 = 0 := by
    rw [listToPoly_coeff]; have h1 : 1 < cert.a.length := by omega
    simp only [h1, ↓reduceDIte]
    have hget : cert.a.getD 1 cr.zero = cert.a[1] := List.getD_eq_getElem _ _ h1
    rw [← hget]; exact hzero _ hokA01.2
  have ha_deg : ∀ m, cert.L ≤ m → aP.coeff m = 0 := by
    intro m hm; rw [listToPoly_coeff]; simp [show ¬ m < cert.a.length by omega]
  have ha_pos : ∀ p : Fin (cert.L - 2),
      (aPosFn p = true → 0 < aP.coeff (p.val + 2)) ∧ (aPosFn p = false → aP.coeff (p.val + 2) = 0) := by
    intro p
    have hlt : p.val + 2 < cert.a.length := by omega
    have hget : cert.a.getD (p.val + 2) cr.zero = cert.a[p.val + 2] := List.getD_eq_getElem _ _ hlt
    have hp := hokA p
    rw [listToPoly_coeff]; simp only [hlt, ↓reduceDIte, ← hget]
    cases h : aPosFn p
    · dsimp only [aPosFn] at h
      simp only [h, Bool.false_eq_true, ↓reduceIte] at hp
      exact ⟨fun hc => (by cases hc), fun _ => hzero _ hp⟩
    · dsimp only [aPosFn] at h
      simp only [h, ↓reduceIte] at hp
      exact ⟨fun _ => hpos _ hp, fun hc => (by cases hc)⟩
  have hvs_pos : ∀ j m, m < ksFn j → 0 < (vsP j).coeff m := by
    intro j m hm
    have hlen : (vsFn j).length = ksFn j := (hokVs j).1
    have hlt : m < (vsFn j).length := by omega
    rw [listToPoly_coeff]; simp only [hlt, ↓reduceDIte]
    exact hpos _ ((hokVs j).2 _ (List.getElem_mem hlt))
  have hvs_deg : ∀ j m, ksFn j ≤ m → (vsP j).coeff m = 0 := by
    intro j m hm
    have hlen : (vsFn j).length = ksFn j := (hokVs j).1
    rw [listToPoly_coeff]; simp [show ¬ m < (vsFn j).length by omega]
  have hv0_pos : ∀ m, m < cert.dStar → 0 < v0P.coeff m := by
    intro m hm
    have hlt : m < cert.v0.length := by omega
    rw [listToPoly_coeff]; simp only [hlt, ↓reduceDIte]
    exact hpos _ (hokV0 _ (List.getElem_mem hlt))
  have hv0_deg : ∀ m, cert.dStar ≤ m → v0P.coeff m = 0 := by
    intro m hm; rw [listToPoly_coeff]; simp [show ¬ m < cert.v0.length by omega]
  have hd0_0 : d0P.coeff 0 = 0 := by
    rw [listToPoly_coeff]; have h0 : 0 < cert.d0.length := by omega
    simp only [h0, ↓reduceDIte]
    have hget : cert.d0.getD 0 cr.zero = cert.d0[0] := List.getD_eq_getElem _ _ h0
    rw [← hget]; exact hzero _ hokD001.1
  have hd0_1 : d0P.coeff 1 = 0 := by
    rw [listToPoly_coeff]; have h1 : 1 < cert.d0.length := by omega
    simp only [h1, ↓reduceDIte]
    have hget : cert.d0.getD 1 cr.zero = cert.d0[1] := List.getD_eq_getElem _ _ h1
    rw [← hget]; exact hzero _ hokD001.2
  have hd0_deg : ∀ m, cert.dStar < m → d0P.coeff m = 0 := by
    intro m hm; rw [listToPoly_coeff]; simp [show ¬ m < cert.d0.length by omega]
  have hd0_pos : ∀ p : Fin (cert.dStar - 1),
      (d0PosFn p = true → 0 < d0P.coeff (p.val + 2)) ∧ (d0PosFn p = false → d0P.coeff (p.val + 2) = 0) := by
    intro p
    have hlt : p.val + 2 < cert.d0.length := by omega
    have hget : cert.d0.getD (p.val + 2) cr.zero = cert.d0[p.val + 2] := List.getD_eq_getElem _ _ hlt
    have hp := hokD0 p
    rw [listToPoly_coeff]; simp only [hlt, ↓reduceDIte, ← hget]
    cases h : d0PosFn p
    · dsimp only [d0PosFn] at h
      simp only [h, Bool.false_eq_true, ↓reduceIte] at hp
      exact ⟨fun hc => (by cases hc), fun _ => hzero _ hp⟩
    · dsimp only [d0PosFn] at h
      simp only [h, ↓reduceIte] at hp
      exact ⟨fun _ => hpos _ hp, fun hc => (by cases hc)⟩
  -- Build A₀ on Fin D₀ and transport to Fin cert.D via finCongr hokD!
  set A₀ := subdivMat cert.L cert.dStar hL3 hdStar2 ksFn hks_ge2 (fun j => toReal (wsFn j)) aP vsP v0P d0P
  set eD : Fin ((∑ j : Fin cert.R, ksFn j) + 2 * cert.L + cert.dStar - 3) ≃ Fin cert.D := finCongr hokD
  set A : Matrix (Fin cert.D) (Fin cert.D) ℝ := A₀.reindex eD eD
  have hA_R : MatrixOverRNonneg S A := by
    have hA0_R := subdivMat_overRNonneg S cert.L cert.dStar hL3 hdStar2 ksFn hks_ge2
      (fun j => toReal (wsFn j)) aP vsP v0P d0P
      (fun j => ⟨hmem _, (hws_pos j).le⟩)
      (fun m => by
        by_cases h0 : m = 0
        · subst h0; rw [ha_0]; exact ⟨S.zero_mem, le_rfl⟩
        · by_cases h1 : m = 1
          · subst h1; rw [ha_1]; exact ⟨S.zero_mem, le_rfl⟩
          · by_cases hL : m < cert.L
            · let p : Fin (cert.L - 2) := ⟨m - 2, by omega⟩
              have hm : p.val + 2 = m := by dsimp [p]; omega
              have hmem_m : aP.coeff m ∈ S := by
                rw [listToPoly_coeff]; split_ifs; exact hmem _; exact S.zero_mem
              refine ⟨hmem_m, ?_⟩
              rw [← hm]; cases hp : aPosFn p
              · rw [(ha_pos p).2 hp]
              · exact ((ha_pos p).1 hp).le
            · rw [ha_deg m (by omega)]; exact ⟨S.zero_mem, le_rfl⟩)
      (fun j m => by
        by_cases hm : m < ksFn j
        · refine ⟨?_, (hvs_pos j m hm).le⟩
          rw [listToPoly_coeff]; split_ifs; exact hmem _; exact S.zero_mem
        · rw [hvs_deg j m (by omega)]; exact ⟨S.zero_mem, le_rfl⟩)
      (fun m => by
        by_cases hm : m < cert.dStar
        · refine ⟨?_, (hv0_pos m hm).le⟩
          rw [listToPoly_coeff]; split_ifs; exact hmem _; exact S.zero_mem
        · rw [hv0_deg m (by omega)]; exact ⟨S.zero_mem, le_rfl⟩)
      (fun m => by
        by_cases h0 : m = 0
        · subst h0; rw [hd0_0]; exact ⟨S.zero_mem, le_rfl⟩
        · by_cases h1 : m = 1
          · subst h1; rw [hd0_1]; exact ⟨S.zero_mem, le_rfl⟩
          · by_cases hd : m ≤ cert.dStar
            · let p : Fin (cert.dStar - 1) := ⟨m - 2, by omega⟩
              have hm : p.val + 2 = m := by dsimp [p]; omega
              have hmem_m : d0P.coeff m ∈ S := by
                rw [listToPoly_coeff]; split_ifs; exact hmem _; exact S.zero_mem
              refine ⟨hmem_m, ?_⟩
              rw [← hm]; cases hp : d0PosFn p
              · rw [(hd0_pos p).2 hp]
              · exact ((hd0_pos p).1 hp).le
            · rw [hd0_deg m (by omega)]; exact ⟨S.zero_mem, le_rfl⟩)
    intro i j; exact hA0_R (eD.symm i) (eD.symm j)
  have hdet_A : (charMatRecip A).det = listToPoly toReal cert.q := by
    have hre : charMatRecip A = (charMatRecip A₀).reindex eD eD := by
      ext i j
      simp only [charMatRecip, A, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sub_apply,
        Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Equiv.apply_eq_iff_eq]
    rw [hre, Matrix.det_reindex_self]
    rw [subdivMat_det_eq_bidiagIB_det cert.L cert.dStar hL3 hdStar2 hdStar_le ksFn
      (fun j => toReal (wsFn j)) hks_ge2 hks_le aP vsP v0P d0P
      ha_0 ha_1 ha_deg hvs_deg hv0_deg hd0_0 hd0_1 hd0_deg]
    rw [← bidiagDetList_sound hs cert.L (by omega) ksFn wsFn cert.a vsFn cert.v0 cert.d0]
    rw [← List.ofFn_eq_map] at hokDet
    exact listToPoly_eq_of_polyEqFast hs hokDet
  obtain ⟨hA0_nn, hA0_pos_iff, hA0_ne_iff⟩ :=
    subdivMat_pos_iff_mem_edgeList cert.L cert.dStar hL3 hdStar2 hdStar_le ksFn hks_ge2 hks_le
      (fun j => toReal (wsFn j)) hws_pos aP aPosFn ha_pos vsP hvs_pos hvs_deg v0P hv0_pos hv0_deg
      d0P d0PosFn hd0_pos
  set edges := subdivEdgeList cert.L cert.dStar ksFn aPosFn d0PosFn
  have hA_nn : ∀ u v, 0 ≤ A u v := fun u v => hA0_nn (eD.symm u) (eD.symm v)
  have hA_pos_iff : ∀ u v : Fin cert.D, 0 < A u v ↔ (u.val, v.val) ∈ edges := by
    intro u v
    have h := hA0_pos_iff (eD.symm u) (eD.symm v)
    simpa [A, eD] using h
  have hA_ne_iff : ∀ u v : Fin cert.D, A u v ≠ 0 ↔ (u.val, v.val) ∈ edges := by
    intro u v
    have h := hA0_ne_iff (eD.symm u) (eD.symm v)
    simpa [A, eD] using h
  have hnnz : matrixNnz A = cert.nnz := by
    rw [matrixNnz_eq_of_edgeList A edges hA_ne_iff hokBounds hokNodup, hokNnz_len]
  obtain ⟨hadj_lo, hrev_lo, hadj_ub⟩ := masks_sound_of_edgeList A edges hA_pos_iff hA_ne_iff
  have hall_pos : ∀ i j : Fin cert.D, 0 < (A ^ cert.k0) i j :=
    all_pos_of_checkHubCover hA_nn hadj_lo hrev_lo cert.k0 cert.hubSpecs hokPrim
  have hzero_wit : (A ^ (cert.k0 - 1)) ⟨cert.witI, hwitI⟩ ⟨cert.witJ, hwitJ⟩ = 0 :=
    zero_entry_of_checkBitZero (buildAdjMask_size cert.D edges) hadj_ub (cert.k0 - 1)
      ⟨cert.witI, hwitI⟩ ⟨cert.witJ, hwitJ⟩ hokWit
  have hD_pos : 0 < cert.D := by omega
  have hprim : IsPrimitive A := ⟨hD_pos, hA_nn, cert.k0, hk0_pos, hall_pos⟩
  have hexact : HasExactPrimitivityExp A cert.k0 :=
    ⟨hk0_pos, hall_pos, fun _ => ⟨⟨cert.witI, hwitI⟩, ⟨cert.witJ, hwitJ⟩, hzero_wit⟩⟩
  exact ⟨A, hA_R, hprim, hdet_A, hnnz, hexact⟩

/-! ### Part 2: Section 5 Examples 1–4 (`section_5_example_1..4_proved`) -/

private lemma checkCert_C1 : checkCert dyadicRing Dyadic.isPos Dyadic.isZero certC1 = true := by
  decide +kernel

/-- Section 5, Example 1 (`ℤ[1/2]`, `D = 109`, `nnz = 211`, `k₀ = 103`). -/
theorem section_5_example_1_z_half_proved :
    let Λ : Fin 3 → ℂ := ![1, -((1 / 2 : ℝ) : ℂ), -((1 / 2 : ℝ) : ℂ)]
    ∃ A : Matrix (Fin 109) (Fin 109) ℝ,
      MatrixOverRNonneg zHalf A ∧
      IsPrimitive A ∧
      HasNonzeroSpectrum A Λ ∧
      matrixNnz A = 211 ∧
      HasExactPrimitivityExp A 103 := by
  dsimp only
  set Λ : Fin 3 → ℂ := ![1, -((1 / 2 : ℝ) : ℂ), -((1 / 2 : ℝ) : ℂ)]
  obtain ⟨A, hR, hprim, hdet, hnnz, hexact⟩ :=
    verify_cert dyadicRing Dyadic.toReal dyadicRing_sound zHalf Dyadic.toReal_mem_zHalf
      Dyadic.isPos Dyadic.isZero
      (fun _ h => Dyadic.toReal_pos_of_isPos h)
      (fun x h => by unfold Dyadic.isZero at h; simp [Dyadic.toReal, of_decide_eq_true h])
      certC1 checkCert_C1
  have h_nz : ∀ j : Fin 3, Λ j ≠ 0 := by
    intro j; fin_cases j <;> simp [Λ]
  have hq_map : (listToPoly Dyadic.toReal certC1.q).map Complex.ofRealHom = qPoly Λ := by
    unfold qPoly certC1
    rw [Fin.prod_univ_three]
    simp only [listToPoly, Dyadic.toReal, Λ, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      Polynomial.map_zero, Complex.ofRealHom_eq_coe]
    norm_num
    have hC12 : Polynomial.C (1 / 2 : ℂ) * 2 = 1 := by
      rw [show (2 : Polynomial ℂ) = Polynomial.C 2 from rfl, ← map_mul]; norm_num
    have hC12_4 : Polynomial.C (1 / 2 : ℂ) ^ 2 * 4 = 1 := by
      rw [← map_pow, show (4 : Polynomial ℂ) = Polynomial.C 4 from rfl, ← map_mul]; norm_num
    have hC34 : Polynomial.C (3 / 4 : ℂ) = 3 * Polynomial.C (1 / 2 : ℂ) ^ 2 := by
      rw [← map_pow, show (3 : Polynomial ℂ) = Polynomial.C 3 from rfl, ← map_mul]; norm_num
    have hC14 : Polynomial.C (1 / 4 : ℂ) = Polynomial.C (1 / 2 : ℂ) ^ 2 := by
      rw [← map_pow]; norm_num
    rw [hC34, hC14]
    linear_combination -Polynomial.X * hC12 + Polynomial.X ^ 2 * hC12 - Polynomial.X ^ 2 * hC12_4
  exact ⟨A, hR, hprim, hasNonzeroSpectrum_of_charMatRecip_det A Λ h_nz _ hq_map hdet, hnnz, hexact⟩

private lemma checkCert_C2 :
    checkCert (quadRing 2) (QuadInt.isPos 2) (fun x => x == QuadInt.zero) certC2 = true := by
  decide +kernel

/-- Section 5, Example 2 (`ℤ[√2]`, `D = 135`, `nnz = 268`, `k₀ = 129`). -/
theorem section_5_example_2_z_sqrt2_proved :
    let s2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
    let Λ : Fin 4 → ℂ := ![4 + s2, 1, -(2 + s2), -3]
    ∃ A : Matrix (Fin 135) (Fin 135) ℝ,
      MatrixOverRNonneg zSqrt2 A ∧
      IsPrimitive A ∧
      HasNonzeroSpectrum A Λ ∧
      matrixNnz A = 268 ∧
      HasExactPrimitivityExp A 129 := by
  dsimp only
  set s2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
  set Λ : Fin 4 → ℂ := ![4 + s2, 1, -(2 + s2), -3]
  obtain ⟨A, hR, hprim, hdet, hnnz, hexact⟩ :=
    verify_cert (quadRing 2) (QuadInt.toReal 2) (quadRing_sound 2) zSqrt2 QuadInt.toReal_mem_zSqrt2
      (QuadInt.isPos 2) (fun x => x == QuadInt.zero)
      (fun _ h => QuadInt.toReal_pos_of_isPos (by norm_num) h)
      (fun x h => by rw [beq_iff_eq.mp h]; exact QuadInt.toReal_zero 2)
      certC2 checkCert_C2
  have hs2_sq : s2 ^ 2 = 2 := by
    dsimp only [s2]; rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h_nz : ∀ j : Fin 4, Λ j ≠ 0 := by
    intro j
    fin_cases j <;> simp [Λ, s2]
    · intro h
      have hre := congrArg Complex.re h
      simp at hre
      have : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
      linarith
    · intro h
      have hre := congrArg Complex.re h
      simp at hre
      have : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
      linarith
  have hq_map : (listToPoly (QuadInt.toReal 2) certC2.q).map Complex.ofRealHom = qPoly Λ := by
    unfold qPoly certC2
    rw [Fin.prod_univ_four]
    simp only [listToPoly, QuadInt.toReal, Λ, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      Polynomial.map_zero, Complex.ofRealHom_eq_coe, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_intCast]
    have hs2_eq : ((Real.sqrt (2 : ℕ) : ℝ) : ℂ) = s2 := by simp [s2]
    rw [hs2_eq]
    simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one,
      map_add, map_neg, map_mul, map_ofNat, map_one, map_zero]
    have hC2 : Polynomial.C s2 ^ 2 = 2 := by rw [← map_pow, hs2_sq, map_ofNat]
    linear_combination (Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 - 3 * Polynomial.X ^ 4) * hC2
  exact ⟨A, hR, hprim, hasNonzeroSpectrum_of_charMatRecip_det A Λ h_nz _ hq_map hdet, hnnz, hexact⟩

private lemma checkCert_C3 :
    checkCert (quadRing 40) (QuadInt.isPos 40) (fun x => x == QuadInt.zero) certC3 = true := by
  decide +kernel

/-- Section 5, Example 3 (`ℤ[2√10]`, `D = 201`, `nnz = 395`, `k₀ = 193`). -/
theorem section_5_example_3_z_2sqrt10_proved :
    let q : Polynomial ℝ :=
      1 - Polynomial.C (2 + 2 * Real.sqrt 10) * Polynomial.X ^ 3 -
        Polynomial.X ^ 4 + Polynomial.C 2 * Polynomial.X ^ 6
    ∃ A : Matrix (Fin 201) (Fin 201) ℝ,
      MatrixOverRNonneg zTwoSqrt10 A ∧
      IsPrimitive A ∧
      (charMatRecip A).det = q ∧
      Matrix.trace A = 0 ∧
      Matrix.trace (A ^ 2) = 0 ∧
      Matrix.trace (A ^ 5) = 0 ∧
      matrixNnz A = 395 ∧
      HasExactPrimitivityExp A 193 := by
  dsimp only
  obtain ⟨A, hR, hprim, hdet, hnnz, hexact⟩ :=
    verify_cert (quadRing 40) (QuadInt.toReal 40) (quadRing_sound 40) zTwoSqrt10
      QuadInt.toReal_mem_zTwoSqrt10
      (QuadInt.isPos 40) (fun x => x == QuadInt.zero)
      (fun _ h => QuadInt.toReal_pos_of_isPos (by norm_num) h)
      (fun x h => by rw [beq_iff_eq.mp h]; exact QuadInt.toReal_zero 40)
      certC3 checkCert_C3
  have h40 : Real.sqrt ((40 : ℕ) : ℝ) = 2 * Real.sqrt 10 := by
    have : ((40 : ℕ) : ℝ) = 2 ^ 2 * 10 := by norm_num
    rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hq_eq : listToPoly (QuadInt.toReal 40) certC3.q =
      1 - Polynomial.C (2 + 2 * Real.sqrt 10) * Polynomial.X ^ 3 -
        Polynomial.X ^ 4 + Polynomial.C 2 * Polynomial.X ^ 6 := by
    unfold certC3
    simp only [listToPoly, QuadInt.toReal, h40]
    norm_num
    ring
  rw [hq_eq] at hdet
  obtain ⟨htr1, htr2, htr5⟩ := traces_zero_of_charMatRecip_det_ex3 A hdet
  exact ⟨A, hR, hprim, hdet, htr1, htr2, htr5, hnnz, hexact⟩

private lemma checkCert_C4 :
    checkCert (quadRing 2) (QuadInt.isPos 2) (fun x => x == QuadInt.zero) certC4 = true := by
  decide +kernel

/-- Section 5, Example 4 (`ℤ[√2]`, `D = 130`, `nnz = 264`, `k₀ = 124`, and `ℤ`-impossibility). -/
theorem section_5_example_4_z_sqrt2_and_z_impossibility_proved :
    let Λ : Fin 7 → ℂ :=
      ![2, 1, 1, -1 + Complex.I, -1 - Complex.I, -1 + Complex.I, -1 - Complex.I]
    powerTrace Λ 1 = 0 ∧
    powerTrace Λ 2 = 6 ∧
    powerTrace Λ 4 = 2 ∧
    (∀ (D : ℕ) (B : Matrix (Fin D) (Fin D) ℝ),
      MatrixOverRNonneg (⊥ : Subring ℝ) B → ¬ HasNonzeroSpectrum B Λ) ∧
    (∃ A : Matrix (Fin 130) (Fin 130) ℝ,
      MatrixOverRNonneg zSqrt2 A ∧
      IsPrimitive A ∧
      HasNonzeroSpectrum A Λ ∧
      matrixNnz A = 264 ∧
      HasExactPrimitivityExp A 124) := by
  dsimp only
  set Λ : Fin 7 → ℂ :=
    ![2, 1, 1, -1 + Complex.I, -1 - Complex.I, -1 + Complex.I, -1 - Complex.I]
  have hs1 : powerTrace Λ 1 = 0 := by
    simp [powerTrace, Fin.sum_univ_succ, Λ]; ring
  have hs2 : powerTrace Λ 2 = 6 := by
    simp only [powerTrace, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Λ,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination 4 * hI2
  have hs4 : powerTrace Λ 4 = 2 := by
    simp only [powerTrace, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Λ,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hI4 : Complex.I ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hI2]; norm_num
    linear_combination 24 * hI2 + 4 * hI4
  have hZ_imp : ∀ (D : ℕ) (B : Matrix (Fin D) (Fin D) ℝ),
      MatrixOverRNonneg (⊥ : Subring ℝ) B → ¬ HasNonzeroSpectrum B Λ := by
    intro D B hB_Z hspec
    have hB_nn : ∀ i j, 0 ≤ B i j := fun i j => (hB_Z i j).2
    have hB2_int : ∀ i j : Fin D, ∃ n : ℤ, (n : ℝ) = (B ^ 2) i j := by
      intro i j
      have hmem : (B ^ 2) i j ∈ (⊥ : Subring ℝ) := by
        rw [sq, Matrix.mul_apply]
        exact (⊥ : Subring ℝ).sum_mem fun k _ => (⊥ : Subring ℝ).mul_mem (hB_Z i k).1 (hB_Z k j).1
      exact Subring.mem_bot.mp hmem
    have hB2_nn : ∀ i j : Fin D, 0 ≤ (B ^ 2) i j := matrix_pow_nonneg hB_nn 2
    have hdiag_le : ∀ i : Fin D, (B ^ 2) i i ≤ (B ^ 4) i i := by
      intro i
      obtain ⟨n, hn⟩ := hB2_int i i
      have hn_nn : (0 : ℤ) ≤ n := by
        have : (0 : ℝ) ≤ (n : ℝ) := hn ▸ hB2_nn i i
        exact_mod_cast this
      have hn_le_sq : n ≤ n * n := by
        rcases eq_or_lt_of_le hn_nn with rfl | hpos
        · norm_num
        · nlinarith
      have hsq_le_diag : ((B ^ 2) i i) ^ 2 ≤ (B ^ 4) i i := by
        have h4 : B ^ 4 = B ^ 2 * B ^ 2 := by rw [← pow_add]
        rw [h4, Matrix.mul_apply, sq]
        exact Finset.single_le_sum (fun k _ => mul_nonneg (hB2_nn i k) (hB2_nn k i)) (Finset.mem_univ i)
      have hleR : (B ^ 2) i i ≤ ((B ^ 2) i i) ^ 2 := by
        rw [← hn, sq]; exact_mod_cast hn_le_sq
      linarith
    have htr_le : Matrix.trace (B ^ 2) ≤ Matrix.trace (B ^ 4) := by
      unfold Matrix.trace Matrix.diag
      exact Finset.sum_le_sum fun i _ => hdiag_le i
    have htr2 : ((Matrix.trace (B ^ 2) : ℝ) : ℂ) = 6 := by
      rw [trace_pow_eq_powerTrace hspec (by omega), hs2]
    have htr4 : ((Matrix.trace (B ^ 4) : ℝ) : ℂ) = 2 := by
      rw [trace_pow_eq_powerTrace hspec (by omega), hs4]
    have htr2R : Matrix.trace (B ^ 2) = 6 := by
      have := congrArg Complex.re htr2; simpa using this
    have htr4R : Matrix.trace (B ^ 4) = 2 := by
      have := congrArg Complex.re htr4; simpa using this
    linarith
  obtain ⟨A, hR, hprim, hdet, hnnz, hexact⟩ :=
    verify_cert (quadRing 2) (QuadInt.toReal 2) (quadRing_sound 2) zSqrt2 QuadInt.toReal_mem_zSqrt2
      (QuadInt.isPos 2) (fun x => x == QuadInt.zero)
      (fun _ h => QuadInt.toReal_pos_of_isPos (by norm_num) h)
      (fun x h => by rw [beq_iff_eq.mp h]; exact QuadInt.toReal_zero 2)
      certC4 checkCert_C4
  have h_nz : ∀ j : Fin 7, Λ j ≠ 0 := by
    intro j
    fin_cases j <;> simp [Λ]
    all_goals (intro h; have := congrArg Complex.re h; simp at this)
  have hq_map : (listToPoly (QuadInt.toReal 2) certC4.q).map Complex.ofRealHom = qPoly Λ := by
    simp only [qPoly, certC4, Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, Λ,
      Matrix.cons_val_zero, Matrix.cons_val_succ, listToPoly, QuadInt.toReal]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      Polynomial.map_zero, Complex.ofRealHom_eq_coe, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_intCast]
    have hCI2 : Polynomial.C Complex.I ^ 2 = -1 := by rw [← map_pow, Complex.I_sq, map_neg, map_one]
    have hCI : Polynomial.C Complex.I * Polynomial.C Complex.I = -1 := by rw [← sq, hCI2]
    have hpair : (1 - Polynomial.C (-1 + Complex.I) * Polynomial.X) *
        (1 - Polynomial.C (-1 - Complex.I) * Polynomial.X) =
        1 + 2 * Polynomial.X + 2 * Polynomial.X ^ 2 := by
      simp only [map_add, map_sub, map_neg, map_one]
      linear_combination -Polynomial.X ^ 2 * hCI
    rw [show (1 - Polynomial.C (-1 + Complex.I) * Polynomial.X) *
        ((1 - Polynomial.C (-1 - Complex.I) * Polynomial.X) *
        ((1 - Polynomial.C (-1 + Complex.I) * Polynomial.X) *
        (1 - Polynomial.C (-1 - Complex.I) * Polynomial.X))) =
        ((1 - Polynomial.C (-1 + Complex.I) * Polynomial.X) *
          (1 - Polynomial.C (-1 - Complex.I) * Polynomial.X)) ^ 2 by ring]
    rw [hpair]
    simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one,
      map_add, map_neg, map_mul, map_ofNat, map_one, map_zero]
    ring
  exact ⟨hs1, hs2, hs4, hZ_imp, A, hR, hprim,
    hasNonzeroSpectrum_of_charMatRecip_det A Λ h_nz _ hq_map hdet, hnnz, hexact⟩

end BoyleHandelman.Proofs
