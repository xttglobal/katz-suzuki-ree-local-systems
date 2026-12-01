/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NativeLineSectionOverIdealFrame
public import Ladic.NativeCartierSectionTensorCancellation

/-! Construct the inverse Cartier line directly from two affine charts
and the intrinsic zero ideal of the same monic global section. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def nativeBinaryAffineSectionInverseLineIso {X : Scheme.{u}}
    (D : EffectiveCartierDivisorData X) (M : NativeGeometricLine X)
    (s : Γ(M.val, ⊤)) [Mono (nativeGlobalSectionUnitMap M.val s)]
    {B₀ B₁ : CommRingCat.{u}}
    (f₀ : Spec B₀ ⟶ X) (f₁ : Spec B₁ ⟶ X)
    [IsOpenImmersion f₀] [IsOpenImmersion f₁]
    (e₀ : M.val.restrict f₀ ≅ SheafOfModules.unit (Spec B₀).ringCatSheaf)
    (e₁ : M.val.restrict f₁ ≅ SheafOfModules.unit (Spec B₁).ringCatSheaf)
    (cover : ∀ x : X, x ∈ f₀ ''ᵁ ⊤ ∨ x ∈ f₁ ''ᵁ ⊤)
    (hI : ∀ x, idealSheafStalk D.idealSheaf x =
      nativeGlobalLineSectionZeroIdeal M.val s x) :
    M.val ≅ (effectiveCartierInverseLine D).val := by
  let U : Bool → X.Opens := binaryOpenChartImages f₀ f₁
  let eM : ∀ i, M.val.over (U i) ≅
      SheafOfModules.unit (X.ringCatSheaf.over (U i)) := fun i => by
    cases i
    · exact schemeModuleOverUnitIso M.val (f₀ ''ᵁ ⊤) (openChartImageUnitIso f₀ M.val e₀)
    · exact schemeModuleOverUnitIso M.val (f₁ ''ᵁ ⊤) (openChartImageUnitIso f₁ M.val e₁)
  have localFrames : ∀ i, ∃ eI : (idealSheafModule D.idealSheaf).over (U i) ≅
      SheafOfModules.unit (X.ringCatSheaf.over (U i)),
      (nativeGlobalSectionUnitMap M.val s).over (U i) ≫ (eM i).hom =
        eI.inv ≫ (idealSheafModuleι D.idealSheaf).over (U i) := by
    intro i
    cases i
    · exact nativeLineSectionOverIdealFrame_exists f₀ M.val e₀ s D.idealSheaf hI
    · exact nativeLineSectionOverIdealFrame_exists f₁ M.val e₁ s D.idealSheaf hI
  choose eI fac using localFrames
  apply nativeCartierSectionInverseLineIso D M (nativeGlobalSectionUnitMap M.val s)
    U ?_ eI eM fac
  intro x
  rcases cover x with hx | hx
  · exact ⟨false, hx⟩
  · exact ⟨true, hx⟩

end Ladic
