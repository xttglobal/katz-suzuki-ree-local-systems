/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.QuadraticASCurveReflection

namespace Ladic
open Polynomial
set_option autoImplicit false
noncomputable section
variable (K : Type*) [Field K] [CharP K 3]
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

def quadraticASCurveCubicAction :
    Multiplicative (ZMod 3) →* (QuadraticASCurveAlgebra K ≃ₐ[K] QuadraticASCurveAlgebra K) :=
  (AlgEquiv.restrictScalarsHom K).comp (primeASDeckAction 3 (X ^ 2 : K[X]))

@[simp] theorem quadraticASCurveCubicAction_X (d : Multiplicative (ZMod 3)) :
    quadraticASCurveCubicAction K d (quadraticASCurveX K) = quadraticASCurveX K :=
  (primeASDeckAction 3 (X ^ 2 : K[X]) d).commutes X

@[simp] theorem quadraticASCurveCubicAction_Y (d : Multiplicative (ZMod 3)) :
    quadraticASCurveCubicAction K d (quadraticASCurveY K) =
      quadraticASCurveY K + algebraMap K (QuadraticASCurveAlgebra K) (primeASConstant 3 d.toAdd) := by
  have hc : primeASConstant 3 (A := K[X]) d.toAdd = C (primeASConstant 3 (A := K) d.toAdd) := by
    rw [← ZMod.natCast_zmod_val d.toAdd]
    simp only [map_natCast]
  change primeASDeckEquiv 3 (X ^ 2 : K[X]) d.toAdd (primeASGenerator 3 (X ^ 2 : K[X])) =
    primeASGenerator 3 (X ^ 2 : K[X]) + algebraMap K _ (primeASConstant 3 d.toAdd)
  rw [primeASDeckEquiv_generator, hc]
  rfl

theorem quadraticASCurveReflection_commutes (d : Multiplicative (ZMod 3)) :
    Commute (quadraticASCurveCubicAction K d) (quadraticASCurveReflection K) := by
  change _ * _ = _ * _
  apply AlgEquiv.coe_toAlgHom_injective
  apply quadraticASCurve_hom_ext <;> simp

end
end Ladic
