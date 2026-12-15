/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HolbrookQuadraticCounterexample

/-! ### Explicit axiom audit for all 10 core public declarations in `HolbrookQuadraticCounterexample` -/

-- 6 public definitions
#print axioms HolbrookQuadraticCounterexample.IsUnitVec
#print axioms HolbrookQuadraticCounterexample.numRadius
#print axioms HolbrookQuadraticCounterexample.opNorm
#print axioms HolbrookQuadraticCounterexample.IsQuadratic
#print axioms HolbrookQuadraticCounterexample.witnessA
#print axioms HolbrookQuadraticCounterexample.witnessB

-- 4 compared theorems (Challenge.lean / comparator.json)
#print axioms HolbrookQuadraticCounterexample.not_holbrook_commuting_product_quadratic
#print axioms HolbrookQuadraticCounterexample.witness_refutes_holbrook_quadratic
#print axioms HolbrookQuadraticCounterexample.holbrook_quadratic_ratio_exceeds
#print axioms HolbrookQuadraticCounterexample.holbrook_quadratic_fails_for_all_dim_ge_four
