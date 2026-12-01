/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartSpecialization

/-! Transport compatible charts to their chosen constant equations. -/

noncomputable section
namespace Ree.LaurentTower
open Polynomial Ladic Katz.GaussChartSpecialization
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000

/-- Conjugating two checked ambient restrictions by the constant-model
identifications gives the ambient square for the same chosen models. -/
theorem transportReeModelSquare
    {A S S' T C : Type} [CommRing A] [CommRing S] [CommRing S'] [CommRing T] [CommRing C]
    (e : S ≃+* T) (e' : S' ≃+* T) (c : C ≃+* T)
    (i : A →+* S) (i' : A →+* S') (γ : T ≃+* T) (γ₀ : C ≃+* C) (u : A ≃+* A)
    (hmodel : γ.toRingHom.comp c.toRingHom = c.toRingHom.comp γ₀.toRingHom)
    (hambient : γ.toRingHom.comp (e.toRingHom.comp i) =
      e'.toRingHom.comp (i'.comp u.toRingHom)) :
    γ₀.toRingHom.comp ((e.trans c.symm).toRingHom.comp i) =
      (e'.trans c.symm).toRingHom.comp (i'.comp u.toRingHom) := by
  apply RingHom.ext
  intro x
  apply c.injective
  change c (γ₀ (c.symm (e (i x)))) = c (c.symm (e' (i' (u x))))
  have he : γ (c (c.symm (e (i x)))) = c (γ₀ (c.symm (e (i x)))) :=
    RingHom.congr_fun hmodel _
  rw [← he, c.apply_symm_apply, c.apply_symm_apply]
  exact RingHom.congr_fun hambient x

/-- A square on the normalized restrictions gives the corresponding
square on their transported constant equations. -/
theorem transportReePureSquare
    {A T C : Type} [CommRing A] [CommRing T] [CommRing C]
    (c : C ≃+* T) (i i' : A →+* T) (γ : T ≃+* T) (γ₀ : C ≃+* C) (u : A ≃+* A)
    (hmodel : γ.toRingHom.comp c.toRingHom = c.toRingHom.comp γ₀.toRingHom)
    (hambient : γ.toRingHom.comp i = i'.comp u.toRingHom) :
    γ₀.toRingHom.comp (c.symm.toRingHom.comp i) =
      (c.symm.toRingHom.comp i').comp u.toRingHom := by
  apply RingHom.ext
  intro x
  apply c.injective
  change c (γ₀ (c.symm (i x))) = c (c.symm (i' (u x)))
  have h : γ (c (c.symm (i x))) = c (γ₀ (c.symm (i x))) := RingHom.congr_fun hmodel _
  rw [← h, c.apply_symm_apply, c.apply_symm_apply]
  exact RingHom.congr_fun hambient x

/-- A commuting square is unchanged when its arrows are identified. -/
theorem reeModelSquare_congr {A B : Type} [CommRing A] [CommRing B]
    {c c' : A →+* B} {u u' : A →+* A} {v v' : B →+* B}
    (hc : c = c') (hu : u = u') (hv : v = v')
    (h : v'.comp c' = c'.comp u') :
    v.comp c = c.comp u := by
  subst c'
  subst u'
  subst v'
  exact h

section Coordinate
variable {L : Type} [Field L]
variable (v : Valuation L NNReal)
variable (A C : Type) [CommRing A] [Algebra L[X] A] [CommRing C] [Algebra (unitGaussCompletion v) C]
local notation "G" => unitGaussCompletion v

abbrev ReeCoordinateEquiv (f : L[X] →+* G) :=
  letI : Algebra L[X] G := f.toAlgebra
  (G ⊗[L[X]] A) ≃ₐ[G] C

def reeCoordinateRestriction (f : L[X] →+* G) (E : ReeCoordinateEquiv v A C f) :
    A →+* C := by
  letI : Algebra L[X] G := f.toAlgebra
  let I : A →ₐ[L[X]] G ⊗[L[X]] A := Algebra.TensorProduct.includeRight
  exact E.toRingHom.comp I.toRingHom

/-- Equal coordinate maps transport the chosen equivalence and preserve
its restriction to the original affine algebra. -/
theorem reeCoordinateRestriction_congr (f g : L[X] →+* G) (h : f = g)
    (E : ReeCoordinateEquiv v A C f) :
    reeCoordinateRestriction v A C g (Eq.mp (congrArg (ReeCoordinateEquiv v A C) h) E) =
      reeCoordinateRestriction v A C f E := by
  subst g
  rfl

/-- Composing the normalized algebra equivalence with another equation
change composes the corresponding restriction maps. -/
theorem reeCoordinateRestriction_trans
    {C' : Type} [CommRing C'] [Algebra (unitGaussCompletion v) C']
    (f : L[X] →+* G) (e : ReeCoordinateEquiv v A C f) (a : C ≃ₐ[G] C') :
    reeCoordinateRestriction v A C' f (e.trans a) =
      a.toRingHom.comp (reeCoordinateRestriction v A C f e) :=
  rfl

end Coordinate

end Ree.LaurentTower
