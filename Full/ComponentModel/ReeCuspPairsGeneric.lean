/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.ReeCuspPairsChosen
import ReeGeometryFibre

/-! # `chart_generic` in `ComponentGeometry` form

`j₁ = originalGeometryFibreOpen n s hs = (Spec e⁻¹) ≫ affineInclusion`. For a component
`G : gluedCurve ⟶ 𝒞` whose affine piece is `affineInclusion ≫ G = Spec φQ ≫ asAffineChart`
(`sheetGeneric_affine`, `originGeneric_affine`):

* `reeGeneric_open`: `Spec (e⁻¹ ∘ φQ) ≫ asAffineChart = j₁ ≫ G`;
* `reeChartGeneric_of_ring`: from the ring-level equation
  `Spec g ≫ chart = Spec (restrict ∘ e⁻¹ ∘ φQ) ≫ asAffineChart` (the output of every chart map
  here), `Spec g ≫ chart = Spec restrict ≫ j₁ ≫ G` (the `chart_generic` field);
* `reeSheetChartGeneric` (`G = sheetGeneric hs d`) and `reeOriginChartGeneric`
  (`G = originGeneric`).
-/
noncomputable section
namespace Katz.ComponentModel
open Polynomial Ladic CategoryTheory AlgebraicGeometry Ree Ree.LaurentTower Ree.ComponentModel
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000

variable {L : Type} [Field L] [CharP L 3] (n : ℕ) (s : L) (hs : s ≠ 0)

theorem reeAffineIso_hom :
    (originalGeometryFibreAffineIso n s hs).hom =
      Spec.map (CommRingCat.ofHom (reeCurveInverse n s hs)) := rfl

theorem reeGeneric_open {X : Scheme} {R : Type} [CommRing R]
    (φQ : R →+* QuadraticLocalCurveAlgebra n s) (chartR : Spec (CommRingCat.of R) ⟶ X)
    (G : InfinityChart.gluedCurve n s hs ⟶ X)
    (hG : InfinityChart.affineInclusion n s hs ≫ G = Spec.map (CommRingCat.ofHom φQ) ≫ chartR) :
    Spec.map (CommRingCat.ofHom ((reeCurveInverse n s hs).comp φQ)) ≫ chartR =
      originalGeometryFibreOpen n s hs ≫ G := by
  rw [originalGeometryFibreOpen, Category.assoc, hG, reeAffineIso_hom, ← Category.assoc,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]

theorem reeChartGeneric_of_ring {X : Scheme} {R B T : Type} [CommRing R] [CommRing B] [CommRing T]
    (φQ : R →+* QuadraticLocalCurveAlgebra n s) (chartR : Spec (CommRingCat.of R) ⟶ X)
    (G : InfinityChart.gluedCurve n s hs ⟶ X)
    (hG : InfinityChart.affineInclusion n s hs ≫ G = Spec.map (CommRingCat.ofHom φQ) ≫ chartR)
    (g : B →+* T) (restrict : OriginalLocalFourierProductAlgebra n s →+* T)
    (chart : Spec (CommRingCat.of B) ⟶ X)
    (h : Spec.map (CommRingCat.ofHom g) ≫ chart =
      Spec.map (CommRingCat.ofHom (restrict.comp ((reeCurveInverse n s hs).comp φQ))) ≫ chartR) :
    Spec.map (CommRingCat.ofHom g) ≫ chart =
      Spec.map (CommRingCat.ofHom restrict) ≫ originalGeometryFibreOpen n s hs ≫ G := by
  rw [h, ← reeGeneric_open n s hs φQ chartR G hG, CommRingCat.ofHom_comp, Spec.map_comp,
    Category.assoc]

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]

/-- `chart_generic` for a critical sheet component. -/
theorem reeSheetChartGeneric [Infinite L] {v : Valuation L Γ} (d : SheetData v n s)
    {B T : Type} [CommRing B] [CommRing T] (g : B →+* T)
    (restrict : OriginalLocalFourierProductAlgebra n s →+* T)
    (chart : Spec (CommRingCat.of B) ⟶ asModel v.valuationSubring 3 (InfinityChart.scaleExponent n) d.F d.hdeg)
    (h : Spec.map (CommRingCat.ofHom g) ≫ chart =
      Spec.map (CommRingCat.ofHom (restrict.comp ((reeCurveInverse n s hs).comp (sheetAffineMap d)))) ≫
        asAffineChart v.valuationSubring 3 (InfinityChart.scaleExponent n) d.F d.hdeg) :
    Spec.map (CommRingCat.ofHom g) ≫ chart =
      Spec.map (CommRingCat.ofHom restrict) ≫ originalGeometryFibreOpen n s hs ≫ sheetGeneric hs d :=
  reeChartGeneric_of_ring n s hs _ _ _ (sheetGeneric_affine hs d) g restrict chart h

/-- `chart_generic` for the origin component. -/
theorem reeOriginChartGeneric {v : Valuation L Γ} (hvs : 1 < v s) {B T : Type} [CommRing B] [CommRing T]
    (g : B →+* T) (restrict : OriginalLocalFourierProductAlgebra n s →+* T)
    (chart : Spec (CommRingCat.of B) ⟶ asModel v.valuationSubring 3 (InfinityChart.scaleExponent n)
      (originModelPhaseO v n s hs hvs) (originModel_hF v n s hs hvs))
    (h : Spec.map (CommRingCat.ofHom g) ≫ chart =
      Spec.map (CommRingCat.ofHom (restrict.comp ((reeCurveInverse n s hs).comp
        (originAffineMap v n s hs hvs)))) ≫
        asAffineChart v.valuationSubring 3 (InfinityChart.scaleExponent n) _ (originModel_hF v n s hs hvs)) :
    Spec.map (CommRingCat.ofHom g) ≫ chart =
      Spec.map (CommRingCat.ofHom restrict) ≫ originalGeometryFibreOpen n s hs ≫
        originGeneric v n s hs hvs :=
  reeChartGeneric_of_ring n s hs _ _ _ (originGeneric_affine v n s hs hvs) g restrict chart h

end Katz.ComponentModel

#print axioms Katz.ComponentModel.reeSheetChartGeneric
#print axioms Katz.ComponentModel.reeOriginChartGeneric
