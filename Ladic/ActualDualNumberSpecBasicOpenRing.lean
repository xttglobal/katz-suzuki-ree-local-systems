/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.DualNumberActualLocalizationMap
import Mathlib.AlgebraicGeometry.AffineScheme

/-! Structural rings on every original affine principal open are compared
with dual-number original sections. The target algebra map is the dual
ring map. Both rings are proved localizations of the same original dual
ring, with no comparison hypothesis. This is principal-basis data for the
whole structural sheaf iso. -/
noncomputable section
namespace Ladic
open AlgebraicGeometry CategoryTheory Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u

/-- This is the original structural coefficient action on the scheme
section ring, with the raw coefficient type made explicit. -/
noncomputable instance actualSpecStructuralAlgebra (R : Type u) [CommRing R]
    (U : (Spec (CommRingCat.of R)).Opens) :
    Algebra R (Γ(Spec (CommRingCat.of R), U)) :=
  inferInstanceAs (Algebra R ((Spec.structureSheaf R).obj.obj (op U)))

instance actualSpecStructuralAway (R : Type u) [CommRing R] (r : R) :
    IsLocalization.Away r (Γ(Spec (CommRingCat.of R), PrimeSpectrum.basicOpen r)) :=
  inferInstanceAs (IsLocalization.Away r
    ((Spec.structureSheaf R).obj.obj (op (PrimeSpectrum.basicOpen r))))

section Localization
variable (R : Type u) [CommRing R] (S : Type u) [CommRing S] [Algebra R S]

/-- Localization coefficient action, defined by the componentwise
original ring map, before the localization equivalence. -/
@[reducible] def dualNumberActualLocalizationAlgebra : Algebra (DualNumber R) (DualNumber S) :=
  (dualNumberRingMap (algebraMap R S)).toAlgebra

theorem dualNumberActualAwayIsLocalization (r : R) [IsLocalization.Away r S] :
    letI := dualNumberActualLocalizationAlgebra R S
    IsLocalization.Away (TrivSqZeroExt.inl r : DualNumber R) (DualNumber S) := by
  letI := dualNumberActualLocalizationAlgebra R S
  exact ⟨dualNumberActualAwayLocalizationMap S r⟩

end Localization

section Principal
variable (R : Type u) [CommRing R] (r : R)

def actualDualNumberSpecBasicOpenRingEquiv :
    Γ(Spec (CommRingCat.of (DualNumber R)),
      PrimeSpectrum.basicOpen (TrivSqZeroExt.inl r : DualNumber R)) ≃+*
        DualNumber (Γ(Spec (CommRingCat.of R), PrimeSpectrum.basicOpen r)) := by
  let B := Γ(Spec (CommRingCat.of R), PrimeSpectrum.basicOpen r)
  letI := dualNumberActualLocalizationAlgebra R B
  letI : IsLocalization.Away (TrivSqZeroExt.inl r : DualNumber R) (DualNumber B) :=
    dualNumberActualAwayIsLocalization R B r
  exact (IsLocalization.algEquiv
    (Submonoid.powers (TrivSqZeroExt.inl r : DualNumber R))
    (Γ(Spec (CommRingCat.of (DualNumber R)),
      PrimeSpectrum.basicOpen (TrivSqZeroExt.inl r : DualNumber R)))
    (DualNumber B)).toRingEquiv

theorem actualDualNumberSpecBasicOpenRingEquiv_generators (x : DualNumber R) :
    actualDualNumberSpecBasicOpenRingEquiv R r
      (algebraMap (DualNumber R)
        (Γ(Spec (CommRingCat.of (DualNumber R)),
          PrimeSpectrum.basicOpen (TrivSqZeroExt.inl r : DualNumber R))) x) =
      dualNumberRingMap
        (algebraMap R (Γ(Spec (CommRingCat.of R), PrimeSpectrum.basicOpen r))) x := by
  let B := Γ(Spec (CommRingCat.of R), PrimeSpectrum.basicOpen r)
  letI := dualNumberActualLocalizationAlgebra R B
  letI : IsLocalization.Away (TrivSqZeroExt.inl r : DualNumber R) (DualNumber B) :=
    dualNumberActualAwayIsLocalization R B r
  exact (IsLocalization.algEquiv
    (Submonoid.powers (TrivSqZeroExt.inl r : DualNumber R))
    (Γ(Spec (CommRingCat.of (DualNumber R)),
      PrimeSpectrum.basicOpen (TrivSqZeroExt.inl r : DualNumber R)))
    (DualNumber B)).commutes x

end Principal
end Ladic
