/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeOpenChartFunctionFieldFractionEquiv
import Ladic.NativePrincipalIdealFrameCoefficient
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! The original principal generator of an affine ideal is the exact
coefficient of its ideal-module frame on that chart. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {R : Type} [CommRing R] {X : Scheme}
  (j : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion j]

def nativeOpenChartAffineOpen : X.affineOpens :=
  ⟨j ''ᵁ (⊤ : (Spec (CommRingCat.of R)).Opens),
    (isAffineOpen_top _).image_of_isOpenImmersion j⟩

theorem nativeOpenChartPrincipalIdeal_span (D : X.IdealSheafData) (a : R)
    (hD : D.comap j = affineIdealSheaf (CommRingCat.of R) (Ideal.span {a})) :
    D.ideal (nativeOpenChartAffineOpen j) = Ideal.span {nativeOpenChartRingEquiv j a} := by
  let V : (Spec (CommRingCat.of R)).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  have h := congrArg (fun I : (Spec (CommRingCat.of R)).IdealSheafData => I.ideal V) hD
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, affineIdealSheaf_top] at h
  let φ := (j.appIso ⊤).inv.hom
  have he : (D.ideal (nativeOpenChartAffineOpen j)).comap φ =
      (Ideal.span {a}).map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom := h
  calc
    D.ideal (nativeOpenChartAffineOpen j) =
        ((D.ideal (nativeOpenChartAffineOpen j)).comap φ).map φ :=
      (Ideal.map_comap_of_surjective φ (ConcreteCategory.bijective_of_isIso
        (j.appIso ⊤).inv).2 _).symm
    _ = ((Ideal.span {a}).map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom).map φ :=
      congrArg (Ideal.map φ) he
    _ = _ := by
      rw [Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton]
      rfl

variable [IsDomain R] [IsIntegral X]

def nativeOpenChartPrincipalIdealFrameIso (D : X.IdealSheafData) (a : R) (ha : a ≠ 0)
    (hD : D.comap j = affineIdealSheaf (CommRingCat.of R) (Ideal.span {a})) :
    (idealSheafModule D).over (nativeOpenChartAffineOpen j).1 ≅
      SheafOfModules.unit (X.ringCatSheaf.over (nativeOpenChartAffineOpen j).1) := by
  letI : Nonempty (nativeOpenChartAffineOpen j).1 := nativeOpenChartImageTop_nonempty j
  have he : nativeOpenChartRingEquiv j a ≠ 0 :=
    (map_ne_zero_iff _ (nativeOpenChartRingEquiv j).injective).mpr ha
  exact nativePrincipalIdealOverFrameIso D (nativeOpenChartAffineOpen j)
    (nativeOpenChartRingEquiv j a) (mem_nonZeroDivisors_of_ne_zero he)
    (nativeOpenChartPrincipalIdeal_span j D a hD)

theorem nativeOpenChartPrincipalIdealFrame_coefficient (D : X.IdealSheafData)
    (a : R) (ha : a ≠ 0)
    (hD : D.comap j = affineIdealSheaf (CommRingCat.of R) (Ideal.span {a})) :
    nativeOverUnitEndomorphismCoefficient (nativeOpenChartAffineOpen j).1
      ((nativeOpenChartPrincipalIdealFrameIso j D a ha hD).inv ≫
        (idealSheafModuleι D).over (nativeOpenChartAffineOpen j).1) =
      nativeOpenChartRingEquiv j a := by
  letI : Nonempty (nativeOpenChartAffineOpen j).1 := nativeOpenChartImageTop_nonempty j
  have he : nativeOpenChartRingEquiv j a ≠ 0 :=
    (map_ne_zero_iff _ (nativeOpenChartRingEquiv j).injective).mpr ha
  exact nativePrincipalIdealOverFrameCoefficient D (nativeOpenChartAffineOpen j)
    (nativeOpenChartRingEquiv j a) (mem_nonZeroDivisors_of_ne_zero he)
    (nativeOpenChartPrincipalIdeal_span j D a hD)

end Ladic
