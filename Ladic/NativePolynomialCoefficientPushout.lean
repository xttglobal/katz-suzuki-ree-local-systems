/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.PolynomialActualCoefficientBaseChange
import Mathlib.Algebra.Category.Ring.Constructions

/-! The coefficient square of polynomial rings is a pushout. No flatness
or reducedness of the coefficient map is required. -/
noncomputable section
namespace Ladic
open CategoryTheory CategoryTheory.Limits Polynomial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u
variable {B C : Type u} [CommRing B] [CommRing C]

theorem nativePolynomialCoefficient_isPushout (φ : B →+* C) :
    IsPushout (CommRingCat.ofHom φ) (CommRingCat.ofHom (Polynomial.C : B →+* B[X]))
      (CommRingCat.ofHom (Polynomial.C : C →+* C[X]))
      (CommRingCat.ofHom (Polynomial.mapRingHom φ)) := by
  letI := φ.toAlgebra
  letI : Algebra B[X] C[X] := (Polynomial.mapRingHom φ).toAlgebra
  letI : IsScalarTower B B[X] C[X] := IsScalarTower.of_algebraMap_eq' (by
    apply RingHom.ext
    intro b
    change Polynomial.C (φ b) = (Polynomial.C b).map φ
    exact (Polynomial.map_C φ).symm)
  letI : Algebra.IsPushout B C B[X] C[X] := {
    out := IsBaseChange.of_equiv
      (polynomialActualCoefficientBaseChangeEquiv B C).toLinearEquiv (fun p => by
        exact polynomialActualCoefficientBaseChangeEquiv_one_tmul B C p) }
  exact CommRingCat.isPushout_iff_isPushout.mpr inferInstance

/-- Cancel the polynomial coefficient square from a specified
coefficient-algebra pushout to obtain the polynomial-algebra pushout. -/
theorem nativePolynomialCoefficientPushout_cancel
    {A T : Type u} [CommRing A] [CommRing T]
    (φ : B →+* C) (a : B[X] →+* A) (t : C[X] →+* T) (c : A →+* T)
    (h : c.comp a = t.comp (Polynomial.mapRingHom φ))
    (hp : IsPushout (CommRingCat.ofHom φ)
      (CommRingCat.ofHom (a.comp Polynomial.C))
      (CommRingCat.ofHom (t.comp Polynomial.C)) (CommRingCat.ofHom c)) :
    IsPushout (CommRingCat.ofHom (Polynomial.mapRingHom φ)) (CommRingCat.ofHom a)
      (CommRingCat.ofHom t) (CommRingCat.ofHom c) := by
  have hbig : IsPushout (CommRingCat.ofHom φ)
      (CommRingCat.ofHom (Polynomial.C : B →+* B[X]) ≫ CommRingCat.ofHom a)
      (CommRingCat.ofHom (Polynomial.C : C →+* C[X]) ≫ CommRingCat.ofHom t)
      (CommRingCat.ofHom c) := hp
  exact hbig.of_top (by
    apply CommRingCat.hom_ext
    exact h.symm) (nativePolynomialCoefficient_isPushout φ)

end Ladic
