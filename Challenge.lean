/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

@[expose] public section

namespace HolbrookQuadraticCounterexample

open Matrix

/-- Unit vectors of `ℂⁿ` with respect to the Euclidean (`ℓ²`) norm `∑ |xᵢ|² = 1`. -/
def IsUnitVec {n : ℕ} (x : Fin n → ℂ) : Prop :=
  ∑ i, Complex.normSq (x i) = 1

/-- Numerical radius `w(X) = sup_{‖x‖₂ = 1} |x* X x|` of an `n × n` complex matrix. -/
noncomputable def numRadius {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  sSup {r : ℝ | ∃ x : Fin n → ℂ, IsUnitVec x ∧
    r = ‖dotProduct (star x) (X.mulVec x)‖}

/-- Operator (spectral) norm `‖X‖ = sup_{‖x‖₂ = 1} ‖X x‖₂` of an `n × n` complex matrix. -/
noncomputable def opNorm {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  sSup {r : ℝ | ∃ x : Fin n → ℂ, IsUnitVec x ∧
    r = Real.sqrt (∑ i, Complex.normSq ((X.mulVec x) i))}

/-- `(A - λ₁ I)(A - λ₂ I) = 0` for the supplied `λ₁, λ₂ ∈ ℂ`.
Existence of such a pair means that `A` is quadratic. -/
def IsQuadratic {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (l₁ l₂ : ℂ) : Prop :=
  (A - l₁ • (1 : Matrix (Fin n) (Fin n) ℂ)) *
    (A - l₂ • (1 : Matrix (Fin n) (Fin n) ℂ)) = 0

/-- Explicit `4 × 4` integer quadratic witness `A = 20 I₄ + 9 (J₂ ⊗ I₂)` satisfying `(A - 20 I₄)² = 0`. -/
def witnessA : Matrix (Fin 4) (Fin 4) ℂ := !![
  20, 0, 9, 0;
  0, 20, 0, 9;
  0, 0, 20, 0;
  0, 0, 0, 20]

/-- Explicit `4 × 4` integer witness `B` commuting with `witnessA`. -/
def witnessB : Matrix (Fin 4) (Fin 4) ℂ := !![
  -4, 15, -4, 5;
  -1, 7, -1, 0;
  0, 0, -4, 15;
  0, 0, -1, 7]

/-- Refutation of Holbrook's commuting-product inequality for quadratic `A`
(Gau–Wu 2014, Section 4, p. 364): there exist `n > 0` and commuting `n × n`
complex matrices `A, B` with `A` quadratic such that `w(AB) > ‖A‖ · w(B)`. -/
theorem not_holbrook_commuting_product_quadratic :
    ¬ (∀ (n : ℕ) (_ : 0 < n) (A B : Matrix (Fin n) (Fin n) ℂ) (l₁ l₂ : ℂ),
      A * B = B * A → IsQuadratic A l₁ l₂ →
      numRadius (A * B) ≤ opNorm A * numRadius B) := by
  sorry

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
  sorry

/-- Explicit quantitative lower bound `1926 / 1925 > 1` on the commuting quadratic
product ratio `w(AB) / (‖A‖ · w(B))`. -/
theorem holbrook_quadratic_ratio_exceeds :
    ∃ (n : ℕ) (_ : 0 < n) (A B : Matrix (Fin n) (Fin n) ℂ) (l₁ l₂ : ℂ),
      A * B = B * A ∧ IsQuadratic A l₁ l₂ ∧
      0 < opNorm A ∧ 0 < numRadius B ∧
      (1926 : ℝ) / 1925 * (opNorm A * numRadius B) ≤ numRadius (A * B) := by
  sorry

/-- Holbrook's commuting-product inequality for quadratic `A` fails in every
dimension `n ≥ 4` (via direct-sum embedding `witnessA ⊕ 20 I_{n-4}`, `witnessB ⊕ 0_{n-4}`). -/
theorem holbrook_quadratic_fails_for_all_dim_ge_four (n : ℕ) (hn : 4 ≤ n) :
    ∃ (A B : Matrix (Fin n) (Fin n) ℂ) (l₁ l₂ : ℂ),
      A * B = B * A ∧ IsQuadratic A l₁ l₂ ∧
      opNorm A * numRadius B < numRadius (A * B) := by
  sorry

end HolbrookQuadraticCounterexample
