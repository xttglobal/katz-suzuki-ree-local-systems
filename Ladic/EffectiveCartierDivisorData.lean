/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IdealSheafStalkOpen
public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors

/-! Effective Cartier divisors in the affine-local nonzerodivisor formulation
(Stacks, Tags 01WR and 01WS). The underlying object is Mathlib's
quasi-coherent ideal sheaf and hence its closed subscheme. -/
@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def IsLocallyPrincipalRegularIdealSheaf {X : Scheme.{u}} (D : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧
    ∃ g : Γ(X, U.1), g ∈ nonZeroDivisors Γ(X, U.1) ∧ D.ideal U = Ideal.span {g}

structure EffectiveCartierDivisorData (X : Scheme.{u}) where
  idealSheaf : X.IdealSheafData
  locally_principal_regular : IsLocallyPrincipalRegularIdealSheaf idealSheaf

def EffectiveCartierDivisorData.closedSubscheme {X : Scheme.{u}}
    (D : EffectiveCartierDivisorData X) : Scheme := D.idealSheaf.subscheme

def EffectiveCartierDivisorData.closedImmersion {X : Scheme.{u}}
    (D : EffectiveCartierDivisorData X) : D.closedSubscheme ⟶ X := D.idealSheaf.subschemeι

instance EffectiveCartierDivisorData.isClosedImmersion {X : Scheme.{u}}
    (D : EffectiveCartierDivisorData X) : IsClosedImmersion D.closedImmersion := by
  dsimp [EffectiveCartierDivisorData.closedImmersion]
  infer_instance

theorem affineIdealSheaf_top (B : CommRingCat.{u}) (I : Ideal B) :
    (affineIdealSheaf B I).ideal ⟨⊤, isAffineOpen_top (Spec B)⟩ =
      I.map (Scheme.ΓSpecIso B).inv.hom := by
  change (I.map (Scheme.ΓSpecIso B).inv.hom).map (RingHom.id Γ(Spec B, ⊤)) = _
  exact Ideal.map_id (I := I.map (Scheme.ΓSpecIso B).inv.hom)

theorem regularPrincipalIdealSheaf_of_affine_chart {X : Scheme.{u}}
    (B : CommRingCat.{u}) (D : X.IdealSheafData) (I : Ideal B)
    (i : Spec B ⟶ X) [IsOpenImmersion i]
    (hD : D.comap i = affineIdealSheaf B I)
    (hI : ∃ g : B, g ∈ nonZeroDivisors B ∧ I = Ideal.span {g})
    (x : PrimeSpectrum B) :
    ∃ U : X.affineOpens, i x ∈ U.1 ∧
      ∃ g : Γ(X, U.1), g ∈ nonZeroDivisors Γ(X, U.1) ∧ D.ideal U = Ideal.span {g} := by
  let V : (Spec B).affineOpens := ⟨⊤, isAffineOpen_top (Spec B)⟩
  let U : X.affineOpens := ⟨i ''ᵁ V, V.2.image_of_isOpenImmersion i⟩
  let e : B ≃+* Γ(X, U.1) :=
    (Scheme.ΓSpecIso B).commRingCatIsoToRingEquiv.symm.trans
      (i.appIso V.1).commRingCatIsoToRingEquiv.symm
  have ht : (D.ideal U).map (i.appIso V.1).hom.hom =
      I.map (Scheme.ΓSpecIso B).inv.hom := by
    have h := congrArg (fun J : (Spec B).IdealSheafData => J.ideal V) hD
    rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, affineIdealSheaf_top] at h
    exact (Ideal.comap_symm (i.appIso V.1).commRingCatIsoToRingEquiv).symm.trans h
  have hU : D.ideal U = I.map e.toRingHom := by
    have h := congrArg (fun J => J.map (i.appIso V.1).inv.hom) ht
    rw [Ideal.map_map, ← CommRingCat.hom_comp, Iso.hom_inv_id] at h
    change (D.ideal U).map (RingHom.id _) = _ at h
    rw [Ideal.map_id] at h
    rw [Ideal.map_map] at h
    exact h
  obtain ⟨g, hg, hIg⟩ := hI
  refine ⟨U, ⟨x, trivial, rfl⟩, e g, ?_, ?_⟩
  · rw [← MulEquivClass.map_nonZeroDivisors e]
    exact ⟨g, hg, rfl⟩
  · rw [hU, hIg, Ideal.map_span, Set.image_singleton]
    rfl

theorem locallyPrincipalRegularIdealSheaf_of_two_charts {X : Scheme.{u}}
    (B C : CommRingCat.{u}) (D : X.IdealSheafData) (I : Ideal B) (J : Ideal C)
    (i : Spec B ⟶ X) (j : Spec C ⟶ X) [IsOpenImmersion i] [IsOpenImmersion j]
    (hi : D.comap i = affineIdealSheaf B I) (hj : D.comap j = affineIdealSheaf C J)
    (hI : ∃ g : B, g ∈ nonZeroDivisors B ∧ I = Ideal.span {g})
    (hJ : ∃ g : C, g ∈ nonZeroDivisors C ∧ J = Ideal.span {g})
    (hcover : ∀ z : X, (∃ x, i x = z) ∨ (∃ y, j y = z)) :
    IsLocallyPrincipalRegularIdealSheaf D := by
  intro z
  rcases hcover z with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · exact regularPrincipalIdealSheaf_of_affine_chart B D I i hi hI x
  · exact regularPrincipalIdealSheaf_of_affine_chart C D J j hj hJ y

end Ladic
