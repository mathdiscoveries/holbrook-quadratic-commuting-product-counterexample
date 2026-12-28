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

end HolbrookQuadraticCounterexample
