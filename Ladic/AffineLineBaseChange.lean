/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.RingTheory.PolynomialAlgebra

@[expose] public section

/-! The affine-line square for any coefficient homomorphism is Cartesian. -/
open CategoryTheory AlgebraicGeometry Polynomial
universe u
namespace Ladic
variable {R S : Type u} [CommRing R] [CommRing S]

theorem affineLineBaseChange_isPullback (φ : R →+* S) :
    IsPullback (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ)))
      (Spec.map (CommRingCat.ofHom (Polynomial.C : S →+* S[X])))
      (Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* R[X])))
      (Spec.map (CommRingCat.ofHom φ)) := by
  algebraize [φ, Polynomial.mapRingHom φ]
  exact (isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isPushout R S R[X] S[X])).flip
end Ladic
