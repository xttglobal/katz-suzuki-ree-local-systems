/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import Mathlib.RingTheory.Localization.FractionRing

/-! A nonempty integral affine open chart identifies its original
fraction field with the function field of the integral scheme. The
original coefficient ring enters by the Spec global-section isomorphism
and chart appIso; base elements become their germs. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {R : Type} [CommRing R] [IsDomain R] {X : Scheme} [IsIntegral X]
variable (j : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion j]

theorem nativeOpenChartImageTop_nonempty :
    Nonempty (j ''ᵁ (⊤ : (Spec (CommRingCat.of R)).Opens)) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty (Spec (CommRingCat.of R)))
  exact ⟨⟨j x, ⟨x, trivial, rfl⟩⟩⟩

def nativeOpenChartRingEquiv :
    R ≃+* Γ(X, j ''ᵁ (⊤ : (Spec (CommRingCat.of R)).Opens)) :=
  ((Scheme.ΓSpecIso (CommRingCat.of R)).symm ≪≫ (j.appIso ⊤).symm).commRingCatIsoToRingEquiv

def nativeOpenChartFunctionFieldFractionEquiv : FractionRing R ≃+* X.functionField := by
  let V := j ''ᵁ (⊤ : (Spec (CommRingCat.of R)).Opens)
  letI : Nonempty V := nativeOpenChartImageTop_nonempty j
  have hV : IsAffineOpen V := (isAffineOpen_top _).image_of_isOpenImmersion j
  letI : IsFractionRing Γ(X, V) X.functionField :=
    functionField_isFractionRing_of_isAffineOpen X V hV
  exact IsFractionRing.ringEquivOfRingEquiv
    (K := FractionRing R) (L := X.functionField) (nativeOpenChartRingEquiv j)

theorem nativeOpenChartFunctionFieldFractionEquiv_base (r : R) :
    nativeOpenChartFunctionFieldFractionEquiv j (algebraMap R (FractionRing R) r) =
      letI : Nonempty (j ''ᵁ (⊤ : (Spec (CommRingCat.of R)).Opens)) :=
        nativeOpenChartImageTop_nonempty j
      X.germToFunctionField (j ''ᵁ ⊤) (nativeOpenChartRingEquiv j r) := by
  let V := j ''ᵁ (⊤ : (Spec (CommRingCat.of R)).Opens)
  letI : Nonempty V := nativeOpenChartImageTop_nonempty j
  have hV : IsAffineOpen V := (isAffineOpen_top _).image_of_isOpenImmersion j
  letI : IsFractionRing Γ(X, V) X.functionField :=
    functionField_isFractionRing_of_isAffineOpen X V hV
  exact IsFractionRing.ringEquivOfRingEquiv_algebraMap (nativeOpenChartRingEquiv j) r

end Ladic
