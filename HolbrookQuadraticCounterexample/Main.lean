/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HolbrookQuadraticCounterexample.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace HolbrookQuadraticCounterexample

open Matrix

private def witnessB_q : Matrix (Fin 4) (Fin 4) ℚ := !![
  -4, 15, -4, 5;
  -1, 7, -1, 0;
  0, 0, -4, 15;
  0, 0, -1, 7]

private def witnessH_q : Matrix (Fin 4) (Fin 4) ℚ := !![
  15/2, 9/2, 1, 1/2;
  9/2, -7, 1, -1/2;
  1, 1, 11/2, 6;
  1/2, -1/2, 6, -13/2]

private def andoM_q : Matrix (Fin 8) (Fin 8) ℚ := !![
  37/2, 9/2, 1, 1/2, -4, 15, -4, 5;
  9/2, 4, 1, -1/2, -1, 7, -1, 0;
  1, 1, 33/2, 6, 0, 0, -4, 15;
  1/2, -1/2, 6, 9/2, 0, 0, -1, 7;
  -4, -1, 0, 0, 7/2, -9/2, -1, -1/2;
  15, 7, 0, 0, -9/2, 18, -1, 1/2;
  -4, -1, -4, -1, -1, -1, 11/2, -6;
  5, 0, 15, 7, -1/2, 1/2, -6, 35/2]

private def andoL_q : Matrix (Fin 8) (Fin 8) ℚ := !![
  1, 0, 0, 0, 0, 0, 0, 0;
  9/37, 1, 0, 0, 0, 0, 0, 0;
  2/37, 56/215, 1, 0, 0, 0, 0, 0;
  1/37, -46/215, 2638/6987, 1, 0, 0, 0, 0;
  -8/37, -2/215, 32/2329, 63/7117, 1, 0, 0, 0;
  30/37, 248/215, -724/6987, 6619/14234, -17235/37459, 1, 0, 0;
  -8/37, -2/215, -1624/6987, 3691/14234, -25876/37459, 20003/19978, 1, 0;
  10/37, -18/43, 6470/6987, 3227/7117, 5051/37459, -1531/1427, -22694/62423, 1]

private def andoD_q : Fin 8 → ℚ :=
  ![37/2, 215/74, 6987/430, 14234/6987, 37459/14234, 29967/37459, 62423/39956, 7014/62423]

-- General sSup helpers

private lemma exists_unit_of_pos {n : ℕ} (hn : 0 < n) : ∃ x : Fin n → ℂ, IsUnitVec x := by
  let i0 : Fin n := ⟨0, hn⟩
  refine ⟨fun i => if i = i0 then 1 else 0, ?_⟩
  unfold IsUnitVec
  rw [Finset.sum_eq_single i0]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ i0) h

private lemma norm_le_one_unit {n : ℕ} {x : Fin n → ℂ}
    (hx : IsUnitVec x) (i : Fin n) : ‖x i‖ ≤ 1 := by
  have h1 : Complex.normSq (x i) ≤ 1 := by
    rw [← hx]
    exact Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (x j)) (Finset.mem_univ i)
  rw [Complex.normSq_eq_norm_sq] at h1
  nlinarith [norm_nonneg (x i)]

private lemma bddAbove_numRadius_aux {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    BddAbove {r : ℝ | ∃ x : Fin n → ℂ, IsUnitVec x ∧
      r = ‖dotProduct (star x) (X.mulVec x)‖} := by
  refine ⟨∑ i, ∑ j, ‖X i j‖, ?_⟩
  rintro r ⟨x, hx, rfl⟩
  simp only [dotProduct, mulVec]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, Pi.star_apply, norm_star]
  have hi := norm_le_one_unit hx i
  have hrow : ‖∑ j, X i j * x j‖ ≤ ∑ j, ‖X i j‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul]
    nlinarith [norm_le_one_unit hx j, norm_nonneg (X i j)]
  nlinarith [norm_nonneg (x i), norm_nonneg (∑ j, X i j * x j)]

private lemma bddAbove_opNorm_aux {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    BddAbove {r : ℝ | ∃ x : Fin n → ℂ, IsUnitVec x ∧
      r = Real.sqrt (∑ i, Complex.normSq ((X.mulVec x) i))} := by
  refine ⟨Real.sqrt (∑ i, (∑ j, ‖X i j‖) ^ 2), ?_⟩
  rintro r ⟨y, hy, rfl⟩
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Complex.normSq_eq_norm_sq]
  apply pow_le_pow_left₀ (norm_nonneg _)
  simp only [mulVec, dotProduct]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  nlinarith [norm_le_one_unit hy j, norm_nonneg (X i j)]

private lemma le_numRadius_aux {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ)
    {x : Fin n → ℂ} (hx : IsUnitVec x) :
    ‖dotProduct (star x) (X.mulVec x)‖ ≤ numRadius X :=
  le_csSup (bddAbove_numRadius_aux X) ⟨x, hx, rfl⟩

private lemma le_opNorm_aux {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ)
    {x : Fin n → ℂ} (hx : IsUnitVec x) :
    Real.sqrt (∑ i, Complex.normSq ((X.mulVec x) i)) ≤ opNorm X :=
  le_csSup (bddAbove_opNorm_aux X) ⟨x, hx, rfl⟩

private lemma numRadius_le_of_pos {n : ℕ} (hn : 0 < n) (X : Matrix (Fin n) (Fin n) ℂ) {c : ℝ}
    (h : ∀ x : Fin n → ℂ, IsUnitVec x → ‖dotProduct (star x) (X.mulVec x)‖ ≤ c) :
    numRadius X ≤ c := by
  obtain ⟨x, hx⟩ := exists_unit_of_pos hn
  refine csSup_le ⟨_, x, hx, rfl⟩ ?_
  rintro r ⟨y, hy, rfl⟩
  exact h y hy

private lemma opNorm_le_of_pos {n : ℕ} (hn : 0 < n) (X : Matrix (Fin n) (Fin n) ℂ) {c : ℝ}
    (h : ∀ x : Fin n → ℂ, IsUnitVec x →
      Real.sqrt (∑ i, Complex.normSq ((X.mulVec x) i)) ≤ c) :
    opNorm X ≤ c := by
  obtain ⟨x, hx⟩ := exists_unit_of_pos hn
  refine csSup_le ⟨_, x, hx, rfl⟩ ?_
  rintro r ⟨y, hy, rfl⟩
  exact h y hy

private lemma opNorm_nonneg_of_pos {n : ℕ} (hn : 0 < n) (X : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ opNorm X := by
  obtain ⟨x, hx⟩ := exists_unit_of_pos hn
  exact (Real.sqrt_nonneg _).trans (le_opNorm_aux X hx)

private lemma numRadius_nonneg_of_pos {n : ℕ} (hn : 0 < n) (X : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ numRadius X := by
  obtain ⟨x, hx⟩ := exists_unit_of_pos hn
  exact (norm_nonneg _).trans (le_numRadius_aux X hx)

-- Part A: Commutativity and quadratic equation for `(witnessA, witnessB)`

private lemma witness_comm : witnessA * witnessB = witnessB * witnessA := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessA, witnessB, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

private lemma witness_quad : IsQuadratic witnessA 20 20 := by
  unfold IsQuadratic
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessA, Matrix.mul_apply, Fin.sum_univ_four]

-- Part B: Exact operator norm `opNorm witnessA = 25`

private lemma witnessA_mulVec (x : Fin 4 → ℂ) :
    witnessA.mulVec x =
      ![20 * x 0 + 9 * x 2, 20 * x 1 + 9 * x 3, 20 * x 2, 20 * x 3] := by
  ext i
  fin_cases i <;>
    simp [witnessA, mulVec, dotProduct, Fin.sum_univ_four]

private lemma witnessA_mulVec_normSq_le (x : Fin 4 → ℂ) :
    ∑ i, Complex.normSq ((witnessA.mulVec x) i) ≤ 625 * ∑ i, Complex.normSq (x i) := by
  rw [witnessA_mulVec, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im]
  norm_num
  have hsq :
      (15 * (x 0).re - 12 * (x 2).re) ^ 2 +
      (15 * (x 0).im - 12 * (x 2).im) ^ 2 +
      (15 * (x 1).re - 12 * (x 3).re) ^ 2 +
      (15 * (x 1).im - 12 * (x 3).im) ^ 2 ≥ 0 := by positivity
  nlinarith

private lemma witness_opNorm_le : opNorm witnessA ≤ 25 := by
  refine opNorm_le_of_pos (by decide) witnessA fun x hx => ?_
  rw [Real.sqrt_le_iff]
  refine ⟨by norm_num, ?_⟩
  have h := witnessA_mulVec_normSq_le x
  rw [hx, mul_one] at h
  linarith

private noncomputable def singularVecA : Fin 4 → ℂ :=
  fun i => ((1 / Real.sqrt 41 : ℝ) : ℂ) * (![4, 0, 5, 0] : Fin 4 → ℂ) i

private lemma singularVecA_isUnit : IsUnitVec singularVecA := by
  unfold IsUnitVec singularVecA
  rw [Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Complex.normSq_mul, Complex.normSq_ofReal]
  have hsq : Real.sqrt 41 * Real.sqrt 41 = 41 := Real.mul_self_sqrt (by norm_num)
  have h1 : (1 / Real.sqrt 41) * (1 / Real.sqrt 41) = (1 / 41 : ℝ) := by
    rw [div_mul_div_comm, one_mul, hsq]
  rw [h1]
  norm_num [Complex.normSq_apply]

private lemma witness_opNorm_ge : 25 ≤ opNorm witnessA := by
  have hle := le_opNorm_aux witnessA singularVecA_isUnit
  have hmv : witnessA.mulVec singularVecA =
      fun i => ((1 / Real.sqrt 41 : ℝ) : ℂ) * (![125, 0, 100, 0] : Fin 4 → ℂ) i := by
    rw [witnessA_mulVec]
    ext i
    fin_cases i <;> simp [singularVecA] <;> ring
  have hsum : ∑ i, Complex.normSq ((witnessA.mulVec singularVecA) i) = 625 := by
    rw [hmv, Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Complex.normSq_mul, Complex.normSq_ofReal]
    have hsq : Real.sqrt 41 * Real.sqrt 41 = 41 := Real.mul_self_sqrt (by norm_num)
    have h1 : (1 / Real.sqrt 41) * (1 / Real.sqrt 41) = (1 / 41 : ℝ) := by
      rw [div_mul_div_comm, one_mul, hsq]
    rw [h1]
    norm_num [Complex.normSq_apply]
  rw [hsum, show (625 : ℝ) = 25 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hle
  exact hle

private lemma witness_opNorm_eq : opNorm witnessA = 25 :=
  le_antisymm witness_opNorm_le witness_opNorm_ge

-- Part C: Exact Ando LDLᵀ certificate proving `numRadius witnessB ≤ 11`

private lemma andoD_nonneg : ∀ k : Fin 8, (0 : ℚ) ≤ andoD_q k := by
  intro k
  fin_cases k <;> simp [andoD_q] <;> norm_num

private lemma andoM_eq_ldlt :
    ∀ i j : Fin 8, andoM_q i j = ∑ k : Fin 8, andoL_q i k * andoD_q k * andoL_q j k := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [andoM_q, andoL_q, andoD_q, Fin.sum_univ_eight] <;> norm_num

private lemma andoM_block_tl :
    ∀ i j : Fin 4, andoM_q (Fin.castAdd 4 i) (Fin.castAdd 4 j) =
      (if i = j then (11 : ℚ) else 0) + witnessH_q i j := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [andoM_q, witnessH_q, Fin.castAdd] <;> norm_num

private lemma andoM_block_tr :
    ∀ i j : Fin 4, andoM_q (Fin.castAdd 4 i) (Fin.natAdd 4 j) = witnessB_q i j := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [andoM_q, witnessB_q, Fin.castAdd, Fin.natAdd]

private lemma andoM_block_bl :
    ∀ i j : Fin 4, andoM_q (Fin.natAdd 4 i) (Fin.castAdd 4 j) = witnessB_q j i := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [andoM_q, witnessB_q, Fin.castAdd, Fin.natAdd]

private lemma andoM_block_br :
    ∀ i j : Fin 4, andoM_q (Fin.natAdd 4 i) (Fin.natAdd 4 j) =
      (if i = j then (11 : ℚ) else 0) - witnessH_q i j := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [andoM_q, witnessH_q, Fin.natAdd] <;> norm_num

private lemma witnessB_eq_cast :
    ∀ i j : Fin 4, witnessB i j = ((witnessB_q i j : ℝ) : ℂ) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [witnessB, witnessB_q]

private lemma ldlt_quadForm_re_nonneg
    (M L : Matrix (Fin 8) (Fin 8) ℝ) (D : Fin 8 → ℝ)
    (hD : ∀ k, 0 ≤ D k)
    (hM : ∀ i j, M i j = ∑ k, L i k * D k * L j k)
    (z : Fin 8 → ℂ) :
    0 ≤ (∑ i : Fin 8, ∑ j : Fin 8, star (z i) * (M i j : ℂ) * z j).re := by
  have hsum :
      (∑ i : Fin 8, ∑ j : Fin 8, star (z i) * (M i j : ℂ) * z j) =
        ∑ k : Fin 8, ((D k * Complex.normSq (∑ j : Fin 8, (L j k : ℂ) * z j) : ℝ) : ℂ) := by
    calc
      ∑ i : Fin 8, ∑ j : Fin 8, star (z i) * (M i j : ℂ) * z j
          = ∑ i : Fin 8, ∑ j : Fin 8,
              ∑ k : Fin 8, (D k : ℂ) * (star ((L i k : ℂ) * z i) * ((L j k : ℂ) * z j)) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [hM i j]
            push_cast
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [star_mul', Complex.star_def, Complex.conj_ofReal]
            ring
      _ = ∑ k : Fin 8, (D k : ℂ) *
            (star (∑ i : Fin 8, (L i k : ℂ) * z i) * (∑ j : Fin 8, (L j k : ℂ) * z j)) := by
            conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [star_sum, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
      _ = ∑ k : Fin 8, ((D k * Complex.normSq (∑ j : Fin 8, (L j k : ℂ) * z j) : ℝ) : ℂ) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Complex.star_def, Complex.conj_mul', Complex.normSq_eq_norm_sq]
            push_cast
            rfl
  rw [hsum, Complex.re_sum]
  refine Finset.sum_nonneg fun k _ => ?_
  rw [Complex.ofReal_re]
  exact mul_nonneg (hD k) (Complex.normSq_nonneg _)

/-- Scaled Ando dilation bound: works for any `x : Fin 4 → ℂ` (not only unit vectors),
giving `|x* B x| ≤ r * ∑ |xᵢ|²`. -/
private lemma quadForm_le_of_ando_psd_scaled
    (M : Matrix (Fin 8) (Fin 8) ℝ) (B H : Matrix (Fin 4) (Fin 4) ℝ) (r : ℝ)
    (hr : 0 ≤ r)
    (htl : ∀ i j, M (Fin.castAdd 4 i) (Fin.castAdd 4 j) = (if i = j then r else 0) + H i j)
    (htr : ∀ i j, M (Fin.castAdd 4 i) (Fin.natAdd 4 j) = B i j)
    (hbl : ∀ i j, M (Fin.natAdd 4 i) (Fin.castAdd 4 j) = B j i)
    (hbr : ∀ i j, M (Fin.natAdd 4 i) (Fin.natAdd 4 j) = (if i = j then r else 0) - H i j)
    (hpsd : ∀ z : Fin 8 → ℂ,
      0 ≤ (∑ i : Fin 8, ∑ j : Fin 8, star (z i) * (M i j : ℂ) * z j).re)
    (x : Fin 4 → ℂ) :
    ‖dotProduct (star x) ((Matrix.of fun i j => (B i j : ℂ)).mulVec x)‖ ≤
      r * ∑ i : Fin 4, Complex.normSq (x i) := by
  set q : ℂ := dotProduct (star x) ((Matrix.of fun i j => (B i j : ℂ)).mulVec x)
  have hnx : 0 ≤ ∑ i : Fin 4, Complex.normSq (x i) :=
    Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  by_cases hq : q = 0
  · rw [hq, norm_zero]; exact mul_nonneg hr hnx
  · have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq
    have hq_ne : (‖q‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq_pos.ne'
    set α : ℂ := star q / (‖q‖ : ℂ)
    have hα_mul_star : star α * α = 1 := by
      simp only [α, star_div₀, star_star]
      rw [Complex.star_def, Complex.conj_ofReal, div_mul_div_comm,
        Complex.mul_conj', sq, div_self (mul_ne_zero hq_ne hq_ne)]
    have hαq : α * q = (‖q‖ : ℂ) := by
      simp only [α, div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul']
      rw [sq, mul_div_cancel_right₀ _ hq_ne]
    let z : Fin 8 → ℂ := fun k =>
      if hk : k.val < 4 then x ⟨k.val, hk⟩ else -α * x ⟨k.val - 4, by omega⟩
    have hz_left : ∀ i : Fin 4, z (Fin.castAdd 4 i) = x i := by
      intro i; simp [z, Fin.val_castAdd, i.isLt]
    have hz_right : ∀ i : Fin 4, z (Fin.natAdd 4 i) = -α * x i := by
      intro i; simp [z]
    have hpos := hpsd z
    have hsplit :
        (∑ i : Fin 8, ∑ j : Fin 8, star (z i) * (M i j : ℂ) * z j) =
          (∑ i : Fin 4, ∑ j : Fin 4,
            star (x i) * ((M (Fin.castAdd 4 i) (Fin.castAdd 4 j) : ℝ) : ℂ) * x j) +
          (∑ i : Fin 4, ∑ j : Fin 4,
            star (x i) * ((M (Fin.castAdd 4 i) (Fin.natAdd 4 j) : ℝ) : ℂ) * (-α * x j)) +
          (∑ i : Fin 4, ∑ j : Fin 4,
            star (-α * x i) * ((M (Fin.natAdd 4 i) (Fin.castAdd 4 j) : ℝ) : ℂ) * x j) +
          (∑ i : Fin 4, ∑ j : Fin 4,
            star (-α * x i) * ((M (Fin.natAdd 4 i) (Fin.natAdd 4 j) : ℝ) : ℂ) * (-α * x j)) := by
      have h1 : ∀ f : Fin 8 → ℂ,
          ∑ i : Fin 8, f i =
            ∑ i : Fin 4, f (Fin.castAdd 4 i) + ∑ i : Fin 4, f (Fin.natAdd 4 i) :=
        fun f => Fin.sum_univ_add (a := 4) (b := 4) f
      rw [h1]
      simp only [h1, hz_left, hz_right, Finset.sum_add_distrib]
      ring
    have h_norm_sum : (∑ i : Fin 4, star (x i) * x i) =
        ((∑ i : Fin 4, Complex.normSq (x i) : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.star_def, Complex.conj_mul', Complex.normSq_eq_norm_sq]
      push_cast
      rfl
    have h_tl_br :
        (∑ i : Fin 4, ∑ j : Fin 4,
          star (x i) * ((M (Fin.castAdd 4 i) (Fin.castAdd 4 j) : ℝ) : ℂ) * x j) +
        (∑ i : Fin 4, ∑ j : Fin 4,
          star (-α * x i) * ((M (Fin.natAdd 4 i) (Fin.natAdd 4 j) : ℝ) : ℂ) * (-α * x j)) =
        ((2 * r * ∑ i : Fin 4, Complex.normSq (x i) : ℝ) : ℂ) := by
      have hbr_simp :
          (∑ i : Fin 4, ∑ j : Fin 4,
            star (-α * x i) * ((M (Fin.natAdd 4 i) (Fin.natAdd 4 j) : ℝ) : ℂ) * (-α * x j)) =
          (∑ i : Fin 4, ∑ j : Fin 4,
            star (x i) * ((M (Fin.natAdd 4 i) (Fin.natAdd 4 j) : ℝ) : ℂ) * x j) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [star_mul, star_neg]
        linear_combination
          (star (x i) * ((M (Fin.natAdd 4 i) (Fin.natAdd 4 j) : ℝ) : ℂ) * x j) * hα_mul_star
      rw [hbr_simp, ← Finset.sum_add_distrib]
      have hcomb :
          (∑ i : Fin 4,
            ((∑ j : Fin 4, star (x i) * ((M (Fin.castAdd 4 i) (Fin.castAdd 4 j) : ℝ) : ℂ) * x j) +
            (∑ j : Fin 4, star (x i) * ((M (Fin.natAdd 4 i) (Fin.natAdd 4 j) : ℝ) : ℂ) * x j))) =
          ((2 * r : ℝ) : ℂ) * (∑ i : Fin 4, star (x i) * x i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        rw [Finset.sum_eq_single i]
        · rw [htl i i, hbr i i]; simp; ring
        · intro j _ hji
          rw [htl i j, hbr i j, ite_eq_right (Ne.symm hji)]; push_cast; ring
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hcomb, h_norm_sum]
      push_cast
      ring
    have h_tr :
        (∑ i : Fin 4, ∑ j : Fin 4,
          star (x i) * ((M (Fin.castAdd 4 i) (Fin.natAdd 4 j) : ℝ) : ℂ) * (-α * x j)) =
        -(‖q‖ : ℂ) := by
      have : (∑ i : Fin 4, ∑ j : Fin 4,
          star (x i) * ((M (Fin.castAdd 4 i) (Fin.natAdd 4 j) : ℝ) : ℂ) * (-α * x j)) =
          -α * q := by
        simp only [q, dotProduct, mulVec, Matrix.of_apply, Pi.star_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [htr i j]; ring
      rw [this, neg_mul, hαq]
    have h_bl :
        (∑ i : Fin 4, ∑ j : Fin 4,
          star (-α * x i) * ((M (Fin.natAdd 4 i) (Fin.castAdd 4 j) : ℝ) : ℂ) * x j) =
        -(‖q‖ : ℂ) := by
      have h1 : (∑ i : Fin 4, ∑ j : Fin 4,
          star (-α * x i) * ((M (Fin.natAdd 4 i) (Fin.castAdd 4 j) : ℝ) : ℂ) * x j) =
          -star (α * q) := by
        rw [Finset.sum_comm, star_mul, ← mul_neg]
        simp only [q, dotProduct, mulVec, Matrix.of_apply, Pi.star_apply,
          star_mul, star_neg, star_sum, star_star]
        simp only [Complex.star_def, Complex.conj_ofReal, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        rw [hbl i j]
        ring
      rw [h1, hαq, Complex.star_def, Complex.conj_ofReal]
    have htotal :
        (∑ i : Fin 8, ∑ j : Fin 8, star (z i) * (M i j : ℂ) * z j) =
          ((2 * r * ∑ i : Fin 4, Complex.normSq (x i) - 2 * ‖q‖ : ℝ) : ℂ) := by
      rw [hsplit]
      have hrearr :
          ∀ a b c d : ℂ, a + b + c + d = (a + d) + b + c := fun a b c d => by ring
      rw [hrearr, h_tl_br, h_tr, h_bl]
      push_cast
      ring
    rw [htotal, Complex.ofReal_re] at hpos
    linarith

private lemma witnessB_quadForm_le (x : Fin 4 → ℂ) :
    ‖dotProduct (star x) (witnessB.mulVec x)‖ ≤ 11 * ∑ i : Fin 4, Complex.normSq (x i) := by
  have hB : witnessB = Matrix.of (fun i j => (((witnessB_q i j : ℝ) : ℂ))) := by
    ext i j; exact witnessB_eq_cast i j
  rw [hB]
  let M : Matrix (Fin 8) (Fin 8) ℝ := Matrix.of fun i j => (andoM_q i j : ℝ)
  let L : Matrix (Fin 8) (Fin 8) ℝ := Matrix.of fun i j => (andoL_q i j : ℝ)
  let D : Fin 8 → ℝ := fun k => (andoD_q k : ℝ)
  let B_r : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => (witnessB_q i j : ℝ)
  let H_r : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => (witnessH_q i j : ℝ)
  refine quadForm_le_of_ando_psd_scaled M B_r H_r 11 (by norm_num) ?_ ?_ ?_ ?_ ?_ x
  · intro i j
    simp only [M, H_r, Matrix.of_apply]
    have h := congrArg (fun q : ℚ => (q : ℝ)) (andoM_block_tl i j)
    simpa [apply_ite] using h
  · intro i j
    simp only [M, B_r, Matrix.of_apply]
    exact congrArg (fun q : ℚ => (q : ℝ)) (andoM_block_tr i j)
  · intro i j
    simp only [M, B_r, Matrix.of_apply]
    exact congrArg (fun q : ℚ => (q : ℝ)) (andoM_block_bl i j)
  · intro i j
    simp only [M, H_r, Matrix.of_apply]
    have h := congrArg (fun q : ℚ => (q : ℝ)) (andoM_block_br i j)
    simpa [apply_ite] using h
  · intro z
    refine ldlt_quadForm_re_nonneg M L D ?_ ?_ z
    · intro k
      simp only [D]
      exact_mod_cast andoD_nonneg k
    · intro i j
      simp only [M, L, D, Matrix.of_apply]
      have h := congrArg (fun q : ℚ => (q : ℝ)) (andoM_eq_ldlt i j)
      simpa using h

private lemma witness_numRadius_B_le : numRadius witnessB ≤ 11 := by
  refine numRadius_le_of_pos (by decide) witnessB fun x hx => ?_
  have h := witnessB_quadForm_le x
  rwa [hx, mul_one] at h

private lemma witness_numRadius_B_pos : 0 < numRadius witnessB := by
  have he : IsUnitVec (![0, 1, 0, 0] : Fin 4 → ℂ) := by
    simp [IsUnitVec, Fin.sum_univ_four]
  have hle := le_numRadius_aux witnessB he
  have hq : dotProduct (star (![0, 1, 0, 0] : Fin 4 → ℂ))
      (witnessB.mulVec (![0, 1, 0, 0] : Fin 4 → ℂ)) = (7 : ℂ) := by
    simp [witnessB, dotProduct, mulVec, Fin.sum_univ_four]
  rw [hq] at hle
  have h7 : ‖(7 : ℂ)‖ = 7 := by norm_num
  rw [h7] at hle
  linarith

-- Part D: Lower bound `1926 / 7 ≤ numRadius (witnessA * witnessB)`

private def witnessAB : Matrix (Fin 4) (Fin 4) ℂ := !![
  -80, 300, -116, 235;
  -20, 140, -29, 63;
  0, 0, -80, 300;
  0, 0, -20, 140]

private lemma witnessA_mul_witnessB : witnessA * witnessB = witnessAB := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessA, witnessB, witnessAB, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

private def witnessIntVec : Fin 4 → ℂ := ![4, 6, 2, 7]

private lemma witnessAB_mulVec_int :
    witnessAB.mulVec witnessIntVec = ![2893, 1143, 1940, 940] := by
  ext i
  fin_cases i <;>
    simp [witnessAB, witnessIntVec, mulVec, dotProduct, Fin.sum_univ_four] <;> norm_num

private noncomputable def witnessVec : Fin 4 → ℂ :=
  fun i => ((1 / Real.sqrt 105 : ℝ) : ℂ) * witnessIntVec i

private lemma witnessVec_isUnit : IsUnitVec witnessVec := by
  unfold IsUnitVec witnessVec witnessIntVec
  rw [Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Complex.normSq_mul, Complex.normSq_ofReal]
  have hsq : Real.sqrt 105 * Real.sqrt 105 = 105 := Real.mul_self_sqrt (by norm_num)
  have h1 : (1 / Real.sqrt 105) * (1 / Real.sqrt 105) = (1 / 105 : ℝ) := by
    rw [div_mul_div_comm, one_mul, hsq]
  rw [h1]
  norm_num [Complex.normSq_apply]

private lemma witness_quadForm_AB :
    dotProduct (star witnessVec) ((witnessA * witnessB).mulVec witnessVec) =
      (((1926 : ℝ) / 7 : ℝ) : ℂ) := by
  have hmv : (witnessA * witnessB).mulVec witnessVec =
      fun i => ((1 / Real.sqrt 105 : ℝ) : ℂ) * (witnessAB.mulVec witnessIntVec i) := by
    rw [witnessA_mul_witnessB]
    ext i
    simp only [mulVec, dotProduct, witnessVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hmv, witnessAB_mulVec_int]
  have hsq : ((Real.sqrt 105 : ℝ) : ℂ) * ((Real.sqrt 105 : ℝ) : ℂ) = (105 : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 105)
  have hinv : (((1 / Real.sqrt 105 : ℝ) : ℂ)) * (((1 / Real.sqrt 105 : ℝ) : ℂ)) =
      ((1 / 105 : ℝ) : ℂ) := by
    push_cast
    rw [div_mul_div_comm, one_mul, hsq]
  have hdot :
      dotProduct (star witnessVec)
        (fun i => ((1 / Real.sqrt 105 : ℝ) : ℂ) * (![2893, 1143, 1940, 940] : Fin 4 → ℂ) i) =
      (((1 / Real.sqrt 105 : ℝ) : ℂ) * ((1 / Real.sqrt 105 : ℝ) : ℂ)) *
        dotProduct (star witnessIntVec) (![2893, 1143, 1940, 940] : Fin 4 → ℂ) := by
    simp only [dotProduct, witnessVec, Pi.star_apply, star_mul', Complex.star_def,
      Complex.conj_ofReal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hint :
      dotProduct (star witnessIntVec) (![2893, 1143, 1940, 940] : Fin 4 → ℂ) = (28890 : ℂ) := by
    simp only [dotProduct, witnessIntVec, Fin.sum_univ_four, Pi.star_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
    norm_num
  rw [hdot, hinv, hint]
  push_cast
  norm_num

private lemma witness_numRadius_AB_ge : (1926 : ℝ) / 7 ≤ numRadius (witnessA * witnessB) := by
  have hle := le_numRadius_aux (witnessA * witnessB) witnessVec_isUnit
  rw [witness_quadForm_AB, Complex.norm_real, Real.norm_of_nonneg (by norm_num)] at hle
  exact hle

-- Part E: Compared Theorems 1–3

/-- Certified explicit `4 × 4` integer counterexample `(witnessA, witnessB)`:
they commute, `(witnessA - 20 I)² = 0`, `‖witnessA‖ = 25`, `w(witnessB) ≤ 11`,
`w(witnessA * witnessB) ≥ 1926 / 7 > 275`, and `‖witnessA‖ · w(witnessB) < w(witnessA * witnessB)`. -/
theorem witness_refutes_holbrook_quadratic :
    witnessA * witnessB = witnessB * witnessA ∧
    IsQuadratic witnessA 20 20 ∧
    opNorm witnessA = 25 ∧
    numRadius witnessB ≤ 11 ∧
    (1926 : ℝ) / 7 ≤ numRadius (witnessA * witnessB) ∧
    opNorm witnessA * numRadius witnessB < numRadius (witnessA * witnessB) := by
  have hA := witness_opNorm_eq
  have hB := witness_numRadius_B_le
  have hAB := witness_numRadius_AB_ge
  refine ⟨witness_comm, witness_quad, hA, hB, hAB, ?_⟩
  rw [hA]
  linarith

/-- Refutation of Holbrook's commuting-product inequality for quadratic `A`
(Gau–Wu 2014, Section 4, p. 364): there exist `n > 0` and commuting `n × n`
complex matrices `A, B` with `A` quadratic such that `w(AB) > ‖A‖ · w(B)`. -/
theorem not_holbrook_commuting_product_quadratic :
    ¬ (∀ (n : ℕ) (_ : 0 < n) (A B : Matrix (Fin n) (Fin n) ℂ) (l₁ l₂ : ℂ),
      A * B = B * A → IsQuadratic A l₁ l₂ →
      numRadius (A * B) ≤ opNorm A * numRadius B) := by
  intro hconj
  have h := hconj 4 (by norm_num) witnessA witnessB 20 20 witness_comm witness_quad
  have hstrict := witness_refutes_holbrook_quadratic.2.2.2.2.2
  linarith

/-- Explicit quantitative lower bound `1926 / 1925 > 1` on the commuting quadratic
product ratio `w(AB) / (‖A‖ · w(B))`. -/
theorem holbrook_quadratic_ratio_exceeds :
    ∃ (n : ℕ) (_ : 0 < n) (A B : Matrix (Fin n) (Fin n) ℂ) (l₁ l₂ : ℂ),
      A * B = B * A ∧ IsQuadratic A l₁ l₂ ∧
      0 < opNorm A ∧ 0 < numRadius B ∧
      (1926 : ℝ) / 1925 * (opNorm A * numRadius B) ≤ numRadius (A * B) := by
  refine ⟨4, by norm_num, witnessA, witnessB, 20, 20, witness_comm, witness_quad, ?_,
    witness_numRadius_B_pos, ?_⟩
  · rw [witness_opNorm_eq]; norm_num
  · have hA := witness_opNorm_eq
    have hB := witness_numRadius_B_le
    have hAB := witness_numRadius_AB_ge
    rw [hA]
    linarith

-- Part F: Extension to every dimension `n ≥ 4` via `witnessA ⊕ 20 I_{n-4}`, `witnessB ⊕ 0_{n-4}`

private def padA (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j =>
    if hi : i.val < 4 then
      if hj : j.val < 4 then witnessA ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else
      if i = j then 20 else 0

private def padB (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j =>
    if hi : i.val < 4 then
      if hj : j.val < 4 then witnessB ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else 0

private lemma sum_fin_split4 {n : ℕ} (hn : 4 ≤ n) {M : Type*} [AddCommMonoid M]
    (f : Fin n → M) (hzero : ∀ k : Fin n, ¬ k.val < 4 → f k = 0) :
    ∑ k : Fin n, f k = ∑ k : Fin 4, f ⟨k.val, lt_of_lt_of_le k.isLt hn⟩ := by
  let emb : Fin 4 ↪ Fin n :=
    ⟨fun k => ⟨k.val, lt_of_lt_of_le k.isLt hn⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
  · rw [Finset.sum_map]; rfl
  · intro k _ hk
    apply hzero k
    intro hlt
    apply hk
    exact Finset.mem_map.mpr ⟨⟨k.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩

private lemma padA_mul_padB_apply {n : ℕ} (hn : 4 ≤ n) (i j : Fin n) :
    (padA n * padB n) i j =
      if hi : i.val < 4 then
        if hj : j.val < 4 then (witnessA * witnessB) ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else 0 := by
  simp only [Matrix.mul_apply, padA, padB, Matrix.of_apply]
  by_cases hi : i.val < 4
  · rw [dite_eq_left hi]
    by_cases hj : j.val < 4
    · rw [dite_eq_left hj]
      rw [sum_fin_split4 hn _ (fun k hk => by simp [hk])]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [hi, hj, k.isLt]
    · rw [dite_eq_right hj]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k.val < 4 <;> simp [hi, hj, hk]
  · rw [dite_eq_right hi]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k.val < 4
    · have hik : i ≠ k := fun h => hi (h ▸ hk)
      simp [hi, hk, hik]
    · simp [hi, hk]

private lemma padB_mul_padA_apply {n : ℕ} (hn : 4 ≤ n) (i j : Fin n) :
    (padB n * padA n) i j =
      if hi : i.val < 4 then
        if hj : j.val < 4 then (witnessB * witnessA) ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else 0 := by
  simp only [Matrix.mul_apply, padA, padB, Matrix.of_apply]
  by_cases hi : i.val < 4
  · rw [dite_eq_left hi]
    by_cases hj : j.val < 4
    · rw [dite_eq_left hj]
      rw [sum_fin_split4 hn _ (fun k hk => by simp [hk])]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [hi, hj, k.isLt]
    · rw [dite_eq_right hj]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k.val < 4 <;> simp [hi, hj, hk]
  · rw [dite_eq_right hi]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [hi]

private lemma padA_comm_padB {n : ℕ} (hn : 4 ≤ n) : padA n * padB n = padB n * padA n := by
  ext i j
  rw [padA_mul_padB_apply hn, padB_mul_padA_apply hn, witness_comm]

private lemma padA_quad {n : ℕ} (hn : 4 ≤ n) : IsQuadratic (padA n) 20 20 := by
  unfold IsQuadratic
  ext i j
  simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Matrix.zero_apply, padA, Matrix.of_apply]
  by_cases hi : i.val < 4
  · by_cases hj : j.val < 4
    · have h0 := congrFun (congrFun witness_quad ⟨i.val, hi⟩) ⟨j.val, hj⟩
      simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Matrix.zero_apply] at h0
      rw [sum_fin_split4 hn]
      · convert h0 using 1
        refine Finset.sum_congr rfl fun k _ => ?_
        have heq1 : (i = ⟨k.val, lt_of_lt_of_le k.isLt hn⟩) ↔ (⟨i.val, hi⟩ = k) := by
          simp [Fin.ext_iff]
        have heq2 : (⟨k.val, lt_of_lt_of_le k.isLt hn⟩ = j) ↔ (k = ⟨j.val, hj⟩) := by
          simp [Fin.ext_iff]
        simp [hi, hj, k.isLt, heq1, heq2]
      · intro k hk
        have hik : i ≠ k := fun h => hk (h ▸ hi)
        simp [hi, hk, hik]
    · refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k.val < 4
      · have hkj : k ≠ j := fun h => hj (h ▸ hk)
        simp [hi, hj, hk, hkj]
      · have hik : i ≠ k := fun h => hk (h ▸ hi)
        simp [hi, hk, hik]
  · refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hik : i = k
    · subst hik; simp [hi]
    · simp [hi, hik]

private lemma padA_opNorm_le {n : ℕ} (hn : 4 ≤ n) : opNorm (padA n) ≤ 25 := by
  refine opNorm_le_of_pos (by omega) (padA n) fun x hx => ?_
  rw [Real.sqrt_le_iff]
  refine ⟨by norm_num, ?_⟩
  let x4 : Fin 4 → ℂ := fun k => x ⟨k.val, lt_of_lt_of_le k.isLt hn⟩
  have hmv_lt : ∀ (i : Fin n) (hi : i.val < 4),
      ((padA n).mulVec x) i = witnessA.mulVec x4 ⟨i.val, hi⟩ := by
    intro i hi
    simp only [mulVec, dotProduct, padA, Matrix.of_apply, dite_eq_left hi]
    rw [sum_fin_split4 hn _ (fun k hk => by simp [hk])]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [k.isLt, x4]
  have hmv_ge : ∀ (i : Fin n), ¬ i.val < 4 → ((padA n).mulVec x) i = 20 * x i := by
    intro i hi
    simp only [mulVec, dotProduct, padA, Matrix.of_apply, dite_eq_right hi]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  let emb : Fin 4 ↪ Fin n :=
    ⟨fun k => ⟨k.val, lt_of_lt_of_le k.isLt hn⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let S : Finset (Fin n) := Finset.univ.map emb
  have hmemS : ∀ i : Fin n, i ∈ S ↔ i.val < 4 := by
    intro i
    simp only [S, Finset.mem_map, Finset.mem_univ, true_and, emb]
    constructor
    · rintro ⟨k, rfl⟩; exact k.isLt
    · intro hi; exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
  have hsplit_lhs : ∑ i : Fin n, Complex.normSq (((padA n).mulVec x) i) =
      (∑ k : Fin 4, Complex.normSq ((witnessA.mulVec x4) k)) +
      (∑ i ∈ Sᶜ, Complex.normSq (20 * x i)) := by
    rw [← Finset.sum_add_sum_compl S]
    congr 1
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun k _ => ?_
      change Complex.normSq (((padA n).mulVec x) ⟨k.val, lt_of_lt_of_le k.isLt hn⟩) = _
      rw [hmv_lt _ k.isLt]
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_compl, hmemS] at hi
      rw [hmv_ge i hi]
  have hsplit_rhs : ∑ i : Fin n, Complex.normSq (x i) =
      (∑ k : Fin 4, Complex.normSq (x4 k)) + (∑ i ∈ Sᶜ, Complex.normSq (x i)) := by
    rw [← Finset.sum_add_sum_compl S, Finset.sum_map]
    rfl
  have h1 := witnessA_mulVec_normSq_le x4
  have h2 : ∑ i ∈ Sᶜ, Complex.normSq (20 * x i) ≤ 625 * ∑ i ∈ Sᶜ, Complex.normSq (x i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Complex.normSq_mul]
    have h20 : Complex.normSq (20 : ℂ) = 400 := by norm_num [Complex.normSq_apply]
    rw [h20]
    nlinarith [Complex.normSq_nonneg (x i)]
  rw [hsplit_lhs]
  unfold IsUnitVec at hx
  rw [hsplit_rhs] at hx
  linarith

private lemma padB_numRadius_le {n : ℕ} (hn : 4 ≤ n) : numRadius (padB n) ≤ 11 := by
  refine numRadius_le_of_pos (by omega) (padB n) fun x hx => ?_
  let x4 : Fin 4 → ℂ := fun k => x ⟨k.val, lt_of_lt_of_le k.isLt hn⟩
  have hq : dotProduct (star x) ((padB n).mulVec x) = dotProduct (star x4) (witnessB.mulVec x4) := by
    simp only [dotProduct, mulVec, padB, Matrix.of_apply, Pi.star_apply]
    rw [sum_fin_split4 hn]
    · refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      rw [sum_fin_split4 hn _ (fun j hj => by simp [i.isLt, hj])]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [i.isLt, j.isLt, x4]
    · intro i hi
      simp [hi]
  rw [hq]
  have hle := witnessB_quadForm_le x4
  let emb : Fin 4 ↪ Fin n :=
    ⟨fun k => ⟨k.val, lt_of_lt_of_le k.isLt hn⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hsum_le : ∑ k : Fin 4, Complex.normSq (x4 k) ≤ 1 := by
    rw [← hx]
    have hmap : ∑ k : Fin 4, Complex.normSq (x4 k) =
        ∑ i ∈ Finset.univ.map emb, Complex.normSq (x i) := by
      rw [Finset.sum_map]
      rfl
    rw [hmap]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => Complex.normSq_nonneg _)
  linarith

private lemma padAB_numRadius_ge {n : ℕ} (hn : 4 ≤ n) :
    (1926 : ℝ) / 7 ≤ numRadius (padA n * padB n) := by
  let v : Fin n → ℂ := fun i => if hi : i.val < 4 then witnessVec ⟨i.val, hi⟩ else 0
  have hv_unit : IsUnitVec v := by
    unfold IsUnitVec
    rw [sum_fin_split4 hn _ (fun k hk => by simp [v, hk])]
    have : ∑ k : Fin 4, Complex.normSq (v ⟨k.val, lt_of_lt_of_le k.isLt hn⟩) =
        ∑ k : Fin 4, Complex.normSq (witnessVec k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [v, k.isLt]
    rw [this]
    exact witnessVec_isUnit
  have hle := le_numRadius_aux (padA n * padB n) hv_unit
  have hq : dotProduct (star v) ((padA n * padB n).mulVec v) =
      dotProduct (star witnessVec) ((witnessA * witnessB).mulVec witnessVec) := by
    simp only [dotProduct, mulVec, Pi.star_apply]
    rw [sum_fin_split4 hn _ (fun i hi => by simp [v, hi])]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [v, dite_eq_left i.isLt]
    congr 1
    rw [sum_fin_split4 hn _ (fun j hj => by simp [hj])]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [padA_mul_padB_apply hn]
    simp [i.isLt, j.isLt]
  rw [hq, witness_quadForm_AB, Complex.norm_real, Real.norm_of_nonneg (by norm_num)] at hle
  exact hle

/-- Holbrook's commuting-product inequality for quadratic `A` fails in every
dimension `n ≥ 4` (via direct-sum embedding `witnessA ⊕ 20 I_{n-4}`, `witnessB ⊕ 0_{n-4}`). -/
theorem holbrook_quadratic_fails_for_all_dim_ge_four (n : ℕ) (hn : 4 ≤ n) :
    ∃ (A B : Matrix (Fin n) (Fin n) ℂ) (l₁ l₂ : ℂ),
      A * B = B * A ∧ IsQuadratic A l₁ l₂ ∧
      opNorm A * numRadius B < numRadius (A * B) := by
  refine ⟨padA n, padB n, 20, 20, padA_comm_padB hn, padA_quad hn, ?_⟩
  have hA0 := opNorm_nonneg_of_pos (by omega : 0 < n) (padA n)
  have hB0 := numRadius_nonneg_of_pos (by omega : 0 < n) (padB n)
  have hA := padA_opNorm_le hn
  have hB := padB_numRadius_le hn
  have hAB := padAB_numRadius_ge hn
  have hprod : opNorm (padA n) * numRadius (padB n) ≤ 25 * 11 :=
    mul_le_mul hA hB hB0 (by norm_num)
  linarith

end HolbrookQuadraticCounterexample
