/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Finite polynomial algebras whose polynomial variable vanishes are
finite over the coefficient field. The scalar factorization is proved
from the original algebra maps. -/

@[expose] public noncomputable section
namespace Ladic
open Polynomial
variable {K A : Type*} [Field K] [CommRing A]
  [Algebra K A] [Algebra K[X] A] [IsScalarTower K K[X] A]

theorem polynomialFiniteOfZeroVariable [Module.Finite K[X] A]
    (hX : algebraMap K[X] A X = 0) : Module.Finite K A := by
  have he : IsScalarTower.toAlgHom K K[X] A =
      (Algebra.ofId K A).comp (Polynomial.aeval (0 : K)) := by
    apply Polynomial.algHom_ext
    simpa only [IsScalarTower.toAlgHom_apply, AlgHom.comp_apply,
      Polynomial.aeval_X, map_zero] using hX
  have hm : algebraMap K[X] A =
      (algebraMap K A).comp (Polynomial.evalRingHom (0 : K)) := by
    apply RingHom.ext
    intro p
    exact AlgHom.congr_fun he p
  letI : Algebra K[X] K := (Polynomial.evalRingHom (0 : K)).toAlgebra
  letI : IsScalarTower K[X] K A := IsScalarTower.of_algebraMap_eq' hm
  exact Module.Finite.of_restrictScalars_finite K[X] K A

end Ladic
