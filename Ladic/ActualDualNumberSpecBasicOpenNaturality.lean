/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ActualDualNumberSpecBasicOpenRing

/-! The principal-open structural-ring comparisons commute with the
structure-sheaf restrictions. The proof uses the localization generators,
rather than defining restrictions by transport through the comparison.
This supplies compatible affine-basis data for the structural-pushforward
comparison. -/
noncomputable section
namespace Ladic
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u
variable (R : Type u) [CommRing R]

theorem actualDualNumberBasicOpen_le {r s : R}
    (h : PrimeSpectrum.basicOpen s ≤ PrimeSpectrum.basicOpen r) :
    PrimeSpectrum.basicOpen (TrivSqZeroExt.inl s : DualNumber R) ≤
      PrimeSpectrum.basicOpen (TrivSqZeroExt.inl r : DualNumber R) := by
  exact Opens.comap_mono
    ⟨PrimeSpectrum.comap (TrivSqZeroExt.inlHom R R),
      PrimeSpectrum.continuous_comap (TrivSqZeroExt.inlHom R R)⟩ h

/-- The restriction is the preexisting scheme-presheaf map. -/
def actualAffineStructuralRestriction (U V : (Spec (CommRingCat.of R)).Opens)
    (h : V ≤ U) : Γ(Spec (CommRingCat.of R), U) →+*
      Γ(Spec (CommRingCat.of R), V) :=
  ((Spec (CommRingCat.of R)).presheaf.map (homOfLE h).op).hom

theorem actualAffineStructuralRestriction_generators
    (U V : (Spec (CommRingCat.of R)).Opens) (h : V ≤ U) (x : R) :
    actualAffineStructuralRestriction R U V h
      (algebraMap R (Γ(Spec (CommRingCat.of R), U)) x) =
      algebraMap R (Γ(Spec (CommRingCat.of R), V)) x := by
  rfl

theorem actualDualNumberSpecBasicOpenRingEquiv_naturality
    (r s : R) (h : PrimeSpectrum.basicOpen s ≤ PrimeSpectrum.basicOpen r) :
    (actualDualNumberSpecBasicOpenRingEquiv R s).toRingHom.comp
      (actualAffineStructuralRestriction (DualNumber R)
        (PrimeSpectrum.basicOpen (TrivSqZeroExt.inl r : DualNumber R))
        (PrimeSpectrum.basicOpen (TrivSqZeroExt.inl s : DualNumber R))
        (actualDualNumberBasicOpen_le R h)) =
      (dualNumberRingMap (actualAffineStructuralRestriction R
        (PrimeSpectrum.basicOpen r) (PrimeSpectrum.basicOpen s) h)).comp
          (actualDualNumberSpecBasicOpenRingEquiv R r).toRingHom := by
  apply IsLocalization.ringHom_ext
    (Submonoid.powers (TrivSqZeroExt.inl r : DualNumber R))
  apply RingHom.ext
  intro x
  change actualDualNumberSpecBasicOpenRingEquiv R s
      (actualAffineStructuralRestriction (DualNumber R) _ _ _
        (algebraMap (DualNumber R)
          (Γ(Spec (CommRingCat.of (DualNumber R)),
            PrimeSpectrum.basicOpen (TrivSqZeroExt.inl r : DualNumber R))) x)) =
    dualNumberRingMap (actualAffineStructuralRestriction R _ _ h)
      (actualDualNumberSpecBasicOpenRingEquiv R r
        (algebraMap (DualNumber R)
          (Γ(Spec (CommRingCat.of (DualNumber R)),
            PrimeSpectrum.basicOpen (TrivSqZeroExt.inl r : DualNumber R))) x))
  rw [actualAffineStructuralRestriction_generators,
    actualDualNumberSpecBasicOpenRingEquiv_generators,
    actualDualNumberSpecBasicOpenRingEquiv_generators]
  apply TrivSqZeroExt.ext
  · change algebraMap R (Γ(Spec (CommRingCat.of R), PrimeSpectrum.basicOpen s)) x.fst =
      actualAffineStructuralRestriction R _ _ h
        (algebraMap R (Γ(Spec (CommRingCat.of R), PrimeSpectrum.basicOpen r)) x.fst)
    exact (actualAffineStructuralRestriction_generators R _ _ h x.fst).symm
  · change algebraMap R (Γ(Spec (CommRingCat.of R), PrimeSpectrum.basicOpen s)) x.snd =
      actualAffineStructuralRestriction R _ _ h
        (algebraMap R (Γ(Spec (CommRingCat.of R), PrimeSpectrum.basicOpen r)) x.snd)
    exact (actualAffineStructuralRestriction_generators R _ _ h x.snd).symm

end Ladic
