/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeOpenCartierIdealTilde
import Ladic.NativeGeometricPicardPullbackAdd

/-! A Cartier ideal which is the unit ideal on an open affine chart
restricts to the unit line. The isomorphism uses the original tilde-Gamma
ideal coordinate, not an assumed trivialization. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {R : Type} [CommRing R] {X : Scheme}

theorem affineIdealSheaf_unit :
    affineIdealSheaf (CommRingCat.of R) (⊤ : Ideal R) = ⊤ := by
  apply Scheme.IdealSheafData.ext_of_isAffine
  simp only [affineIdealSheaf_top, Ideal.map_top, Scheme.IdealSheafData.ideal_top]
  rfl

variable (j : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion j]
variable (D : EffectiveCartierDivisorData X) (hD : D.idealSheaf.comap j = ⊤)

def nativeOpenCartierIdealUnitIso :
    (Scheme.Modules.pullback j).obj (idealSheafModule D.idealSheaf) ≅
      SheafOfModules.unit (Spec (CommRingCat.of R)).ringCatSheaf := by
  have hI : D.idealSheaf.comap j = affineIdealSheaf (CommRingCat.of R) (⊤ : Ideal R) :=
    hD.trans affineIdealSheaf_unit.symm
  exact ((Scheme.Modules.restrictFunctorIsoPullback j).app
    (idealSheafModule D.idealSheaf)).symm ≪≫
    (nativeOpenCartierIdealModuleTildeIso j D ⊤ hI).symm ≪≫
    (tilde.functor (CommRingCat.of R)).mapIso
      (Submodule.topEquiv : (⊤ : Submodule R R) ≃ₗ[R] R).toModuleIso ≪≫
    tildeSelf

include hD in
theorem nativeOpenCartierIdealPicard_zero :
    nativeGeometricPicardPullback j
      (nativeGeometricPicardMk X (effectiveCartierNativeLine D)) = 0 := by
  rw [nativeGeometricPicardPullback_mk]
  exact (nativeGeometricPicardMk_eq_iff _ _ _).mpr
    ⟨nativeOpenCartierIdealUnitIso j D hD⟩

end Ladic
