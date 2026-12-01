/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.PrimeASTranslation
import Mathlib.Algebra.Polynomial.AlgebraMap

/- The geometric reversal on the quadratic Artin--Schreier special
fibre, commuting with its cubic deck action. -/
noncomputable section
namespace Ladic
open Polynomial
set_option autoImplicit false
variable (K : Type*) [Field K] [CharP K 3]
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

abbrev QuadraticASCurveAlgebra := PrimeASAlgebra 3 (X ^ 2 : K[X])

def quadraticASCurveX : QuadraticASCurveAlgebra K := algebraMap K[X] _ X
def quadraticASCurveY : QuadraticASCurveAlgebra K := primeASGenerator 3 (X ^ 2 : K[X])

theorem quadraticASCurve_equation : quadraticASCurveY K ^ 3 - quadraticASCurveY K =
    quadraticASCurveX K ^ 2 := by
  exact (primeASGenerator_equation 3 (X ^ 2 : K[X])).trans (map_pow _ _ _)

theorem quadraticASPolynomial_reflection :
    (primeASPolynomial 3 (X ^ 2 : K[X])).map
      (Polynomial.algEquivAevalNegX : K[X] ≃ₐ[K] K[X]) =
        primeASPolynomial 3 (X ^ 2 : K[X]) := by
  simp only [primeASPolynomial, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  change X ^ 3 - X - C ((X ^ 2 : K[X]).comp (-X)) = _
  simp

def quadraticASCurveReflection : QuadraticASCurveAlgebra K ≃ₐ[K] QuadraticASCurveAlgebra K :=
  AdjoinRoot.mapAlgEquiv Polynomial.algEquivAevalNegX
    (primeASPolynomial 3 (X ^ 2 : K[X])) (primeASPolynomial 3 (X ^ 2 : K[X]))
    (by simpa only [quadraticASPolynomial_reflection] using
      Associated.refl (primeASPolynomial 3 (X ^ 2 : K[X])))

theorem quadraticASCurveReflection_base (f : K[X]) :
    quadraticASCurveReflection K (algebraMap K[X] _ f) = algebraMap K[X] _ (f.comp (-X)) := by
  simp only [quadraticASCurveReflection, AdjoinRoot.algebraMap_eq,
    AdjoinRoot.coe_mapAlgEquiv, AdjoinRoot.map_of]
  rfl

@[simp] theorem quadraticASCurveReflection_X :
    quadraticASCurveReflection K (quadraticASCurveX K) = -quadraticASCurveX K := by
  simpa only [quadraticASCurveX, X_comp, map_neg] using quadraticASCurveReflection_base K X

@[simp] theorem quadraticASCurveReflection_Y :
    quadraticASCurveReflection K (quadraticASCurveY K) = quadraticASCurveY K := by
  simp only [quadraticASCurveReflection, quadraticASCurveY, primeASGenerator,
    AdjoinRoot.coe_mapAlgEquiv, AdjoinRoot.map_root]

theorem quadraticASCurve_hom_ext {B : Type*} [CommRing B] [Algebra K B]
    {f g : QuadraticASCurveAlgebra K →ₐ[K] B}
    (hx : f (quadraticASCurveX K) = g (quadraticASCurveX K))
    (hy : f (quadraticASCurveY K) = g (quadraticASCurveY K)) : f = g := by
  apply AdjoinRoot.algHom_ext'
  · apply Polynomial.algHom_ext
    exact hx
  · exact hy

theorem quadraticASCurveReflection_involutive :
    quadraticASCurveReflection K * quadraticASCurveReflection K = 1 := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply quadraticASCurve_hom_ext <;> simp

end Ladic
