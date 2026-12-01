/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.IdealSheafStalkOpen
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! The ideal of an affine chart point has its maximal ideal as stalk.
This uses the chart stalk isomorphism and original prime-ideal
localization, without a field-kernel surrogate. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X : Scheme} (R : CommRingCat) (j : Spec R ⟶ X) [IsOpenImmersion j]

theorem nativeAffinePrimeIdeal_stalk_maximal (I : X.IdealSheafData)
    (P : PrimeSpectrum R)
    (hI : I.comap j = affineIdealSheaf R P.asIdeal) :
    idealSheafStalk I (j P) = IsLocalRing.maximalIdeal (X.presheaf.stalk (j P)) := by
  let e := ((asIso (j.stalkMap P)).trans (Spec.stalkIso R P)).commRingCatIsoToRingEquiv
  have hj := idealSheafStalk_comap_open I j P
  rw [hI] at hj
  have hmap : (idealSheafStalk I (j P)).map e.toRingHom =
      IsLocalRing.maximalIdeal (Localization.AtPrime P.asIdeal) := by
    change (idealSheafStalk I (j P)).map
      ((Spec.stalkIso R P).hom.hom.comp (j.stalkMap P).hom) = _
    rw [← Ideal.map_map, hj, affineIdealSheaf_stalk,
      IsLocalization.AtPrime.map_eq_maximalIdeal]
  apply IsLocalRing.eq_maximalIdeal
  apply (Ideal.isMaximal_map_iff_of_bijective e.toRingHom e.bijective).mp
  rw [hmap]
  infer_instance

end Ladic
