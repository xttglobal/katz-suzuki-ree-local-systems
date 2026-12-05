/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossValuedClosure
import Full.Mathlib.CompletedAlgebraicClosure

/-!
# Library-facing consequences of the characteristic-free completion theorem

* `Suzuki.GrossMonodromy.geometricValuedClosureOf` : a `GeometricValuedClosure w` for every field
  `K : Type` and every nontrivial `w : Valuation K ℝ≥0`, in every characteristic. This is the
  `closure` field of `CompleteValuationTheory`, proved (`completeValuationTheory_closure`).
* `Suzuki.GrossMonodromy.grossGeometricClosureOfMathlib` : the data
  `GeometricValuedClosure (grossBaseValue n)` without any hypothesis (compare
  `grossGeometricClosure n std`, which takes `std : CompleteValuationTheory`).
-/

noncomputable section

namespace Suzuki.GrossMonodromy

open Ladic CompletedAlgClosure

/-- The completed algebraic closure `Ω w` packaged as a `GeometricValuedClosure w`. -/
def geometricValuedClosureOf {K : Type} [Field K] (w : Valuation K NNReal) [w.IsNontrivial] :
    GeometricValuedClosure w :=
  letI : Algebra K (Ω w) := (toΩ w).toAlgebra
  { Ω := Ω w
    field := inferInstance
    algebra := (toΩ w).toAlgebra
    closed := inferInstance
    value := value w
    nontrivial := inferInstance
    complete := completeSpace_withAbs (valuationRealAbsoluteValue (value w)) (fun _ => rfl)
    restrictValue := value_toΩ w
    dense := dense_withAbs (valuationRealAbsoluteValue (value w)) (fun _ => rfl)
      (dense_isAlgebraic w) }

/-- **The `closure` field of `CompleteValuationTheory`**, proved in every characteristic. -/
theorem completeValuationTheory_closure (K : Type) [Field K] (w : Valuation K NNReal)
    [w.IsNontrivial] : Nonempty (GeometricValuedClosure w) :=
  ⟨geometricValuedClosureOf w⟩

/-- The completed algebraic closure at the Gross base value, with no hypothesis. -/
def grossGeometricClosureOfMathlib (n : ℕ) : GeometricValuedClosure (grossBaseValue n) :=
  letI := grossBaseValue_nontrivial n
  geometricValuedClosureOf (grossBaseValue n)

end Suzuki.GrossMonodromy

/-! ## Axiom check -/
#print axioms Suzuki.GrossMonodromy.geometricValuedClosureOf
#print axioms Suzuki.GrossMonodromy.completeValuationTheory_closure
#print axioms Suzuki.GrossMonodromy.grossGeometricClosureOfMathlib
