/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HolbrookQuadraticCounterexample
import Mathlib.Tactic

@[expose] public section

namespace HolbrookQuadraticCounterexample.Sanity

open Matrix HolbrookQuadraticCounterexample

/-! ### Affirmative and negative definition tests (all 6 public definitions) -/

theorem isUnitVec_pos : IsUnitVec (![1, 0] : Fin 2 → ℂ) := by
  simp [IsUnitVec, Fin.sum_univ_two]

theorem isUnitVec_neg : ¬ IsUnitVec (![0, 0] : Fin 2 → ℂ) := by
  simp [IsUnitVec, Fin.sum_univ_two]

theorem isQuadratic_pos : IsQuadratic (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) 0 0 := by
  unfold IsQuadratic
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem isQuadratic_neg : ¬ IsQuadratic (!![0, 1, 0; 0, 0, 1; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℂ) 0 0 := by
  intro h
  have h02 := congrFun (congrFun h 0) 2
  simp [Matrix.mul_apply, Fin.sum_univ_three] at h02

theorem witnessA_entry_pos : witnessA 0 2 = 9 := by
  simp [witnessA]

theorem witnessA_entry_neg : witnessA 2 0 ≠ 9 := by
  simp [witnessA]

theorem witnessB_entry_pos : witnessB 0 1 = 15 := by
  simp [witnessB]

theorem witnessB_entry_neg : witnessB 2 0 ≠ 15 := by
  simp [witnessB]

theorem opNorm_pos : opNorm witnessA = 25 :=
  witness_refutes_holbrook_quadratic.2.2.1

theorem opNorm_neg : opNorm witnessA ≠ 0 := by
  rw [witness_refutes_holbrook_quadratic.2.2.1]
  norm_num

theorem numRadius_pos : (1926 : ℝ) / 7 ≤ numRadius (witnessA * witnessB) :=
  witness_refutes_holbrook_quadratic.2.2.2.2.1

theorem numRadius_neg : numRadius witnessB ≠ 20 := by
  have h := witness_refutes_holbrook_quadratic.2.2.2.1
  linarith

/-! ### Hypothesis-satisfiability witnesses for binder-bearing theorems -/

theorem holbrook_quadratic_fails_for_all_dim_ge_four_nonvacuous :
    ∃ (n : ℕ) (_ : 4 ≤ n), True :=
  ⟨4, by decide, trivial⟩

theorem holbrook_hypotheses_nonvacuous :
    ∃ (n : ℕ) (_ : 0 < n) (A B : Matrix (Fin n) (Fin n) ℂ) (l₁ l₂ : ℂ),
      A * B = B * A ∧ IsQuadratic A l₁ l₂ :=
  ⟨4, by decide, witnessA, witnessB, 20, 20,
    witness_refutes_holbrook_quadratic.1, witness_refutes_holbrook_quadratic.2.1⟩

end HolbrookQuadraticCounterexample.Sanity
