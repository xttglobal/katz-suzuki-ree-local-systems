/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.WittAlgebraBaseChange
import Mathlib.RingTheory.PolynomialAlgebra

/-! Extension of the constant ring of a polynomial Witt cover agrees
with extension of the coefficients of its phase. This is an isomorphism
of the scalar-extension algebra.
-/

namespace Suzuki

open Polynomial
open scoped TensorProduct

attribute [local instance] Polynomial.algebra

variable {K L : Type*} [CommRing K] [Nontrivial K] [CharP K 2]
  [CommRing L] [Nontrivial L] [CharP L 2] [Algebra K L]

noncomputable def wittPolynomialScalarEquiv (f : W₂ K[X]) :
    L ⊗[K] WittAlgebra f ≃ₐ[L] WittAlgebra (W₂.map (algebraMap K[X] L[X]) f) :=
  (Algebra.IsPushout.cancelBaseChangeAlg K L K[X] L[X] (WittAlgebra f)).symm.trans
    ((wittBaseChangeEquiv (B := L[X]) f).restrictScalars L)

end Suzuki
