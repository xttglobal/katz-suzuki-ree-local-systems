/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NativeLineSectionOverCoefficientIdeal
public import Ladic.CartierIdealModuleInvertible
public import Ladic.NativeModuleOverMonomorphism
public import Ladic.NativeOverUnitCoefficientRegularity

/-! A monic same-section map constructs an ideal frame with the same
coefficient, and discharges the local tensor factorization. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem nativeLineSectionOverIdealFrame_exists {B : CommRingCat.{u}}
    {Y : Scheme.{u}} (f : Spec B ⟶ Y) [IsOpenImmersion f]
    (M : Y.Modules)
    (e : M.restrict f ≅ SheafOfModules.unit (Spec B).ringCatSheaf)
    (s : Γ(M, ⊤)) [Mono (nativeGlobalSectionUnitMap M s)]
    (I : Y.IdealSheafData)
    (hI : ∀ y, idealSheafStalk I y = nativeGlobalLineSectionZeroIdeal M s y) :
    ∃ eI : (idealSheafModule I).over (f ''ᵁ ⊤) ≅
        SheafOfModules.unit (Y.ringCatSheaf.over (f ''ᵁ ⊤)),
      (nativeGlobalSectionUnitMap M s).over (f ''ᵁ ⊤) ≫
          (schemeModuleOverUnitIso M (f ''ᵁ ⊤) (openChartImageUnitIso f M e)).hom =
        eI.inv ≫ (idealSheafModuleι I).over (f ''ᵁ ⊤) := by
  let U : Y.affineOpens :=
    ⟨f ''ᵁ ⊤, (isAffineOpen_top (Spec B)).image_of_isOpenImmersion f⟩
  let eM := schemeModuleOverUnitIso M U.1 (openChartImageUnitIso f M e)
  let φ := (nativeGlobalSectionUnitMap M s).over U.1 ≫ eM.hom
  let g : Γ(Y, U.1) := nativeOverUnitEndomorphismCoefficient U.1 φ
  letI : Mono ((nativeGlobalSectionUnitMap M s).over U.1) :=
    nativeModuleOver_mono (nativeGlobalSectionUnitMap M s) U.1
  letI : Mono φ := inferInstanceAs (Mono ((nativeGlobalSectionUnitMap M s).over U.1 ≫ eM.hom))
  have hreg : g ∈ nonZeroDivisors Γ(Y, U.1) :=
    nativeOverUnitEndomorphismCoefficient_mem_nonZeroDivisors U.1 φ
  have hspan : I.ideal U = Ideal.span {g} :=
    nativeLineSectionOverCoefficientIdeal f M e s I hI
  have hg : g ∈ I.ideal U := hspan.symm ▸ Ideal.subset_span (Set.mem_singleton g)
  let frame := idealSheafModuleLocalFrame I U g hg
  letI : IsIso frame := idealSheafModuleLocalFrame_isIso I U g hg hreg hspan
  refine ⟨(asIso frame).symm, ?_⟩
  change φ = frame ≫ (idealSheafModuleι I).over U.1
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  change φ.val.app V r = (frame.val.app V r).val
  exact (nativeOverUnitEndomorphismCoefficient_apply U.1 φ V.unop r).trans
    (idealSheafModuleLocalFrame_app I U g hg V.unop r).symm

end Ladic
