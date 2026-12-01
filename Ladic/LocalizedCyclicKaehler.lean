/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.TensorProduct.Quotient

/-! A cyclic presentation of the Kähler module localizes to the quotient by
the extended ideal, via the étale base-change isomorphism. -/

@[expose] public noncomputable section
namespace Ladic
open TensorProduct

def localizedCyclicKaehlerEquiv (R A B : Type*) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    [Algebra.FormallyEtale A B] (I : Ideal A) (e : Ω[A⁄R] ≃ₗ[A] A ⧸ I) :
    Ω[B⁄R] ≃ₗ[B] B ⧸ I.map (algebraMap A B) :=
  (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A B).symm.trans
    ((AlgebraTensorModule.congr (.refl B B) e).trans
      (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B I).symm.toLinearEquiv)

end Ladic
