/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.WeaklyEtaleScheme

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Weak étaleness for a specified ring map, using the induced algebra. -/
def RingHomWeaklyEtale {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) : Prop :=
  letI := f.toAlgebra
  Algebra.WeaklyEtale R S

/-- Exact comparison of the algebraic and geometric flat-diagonal conditions. -/
theorem weaklyEtale_spec_iff {R S : CommRingCat.{u}} (φ : R ⟶ S) :
    WeaklyEtale (Spec.map φ) ↔ RingHomWeaklyEtale φ.hom := by
  constructor
  · intro h
    exact weaklyEtale_algebra_of_spec φ
  · intro h
    have h' := h
    algebraize [φ.hom]
    haveI : Algebra.WeaklyEtale R S := h'
    constructor
    · exact (HasRingHomProperty.Spec_iff (P := @Flat)).mpr
        ((RingHom.flat_algebraMap_iff).mpr inferInstance)
    · change Flat (pullback.diagonal (Spec.map (CommRingCat.ofHom (algebraMap R S))))
      rw [AlgebraicGeometry.diagonal_SpecMap R S,
        MorphismProperty.cancel_right_of_respectsIso (P := @Flat)]
      exact (HasRingHomProperty.Spec_iff (P := @Flat)).mpr
        (Algebra.WeaklyEtale.flat_lmul' R S)

/-- Weakly étale scheme morphisms have the corresponding local ring-map property. -/
instance weaklyEtale_hasRingHomProperty :
    HasRingHomProperty (@WeaklyEtale : MorphismProperty Scheme.{u}) RingHomWeaklyEtale := by
  letI := HasRingHomProperty.of_isZariskiLocalAtSource_of_isZariskiLocalAtTarget
    (@WeaklyEtale : MorphismProperty Scheme.{u})
  apply HasRingHomProperty.copy (@WeaklyEtale : MorphismProperty Scheme.{u}) rfl
  intro R S _ _ f
  exact weaklyEtale_spec_iff (CommRingCat.ofHom f)

/-- Classical étaleness is weak étaleness plus finite presentation, for ring maps. -/
theorem ringHom_etale_iff_weaklyEtale_and_finitePresentation
    {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    f.Etale ↔ RingHomWeaklyEtale f ∧ f.FinitePresentation := by
  algebraize [f]
  exact etale_iff_weaklyEtale_and_finitePresentation R S

end Ladic
