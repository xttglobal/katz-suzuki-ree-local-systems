/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.ReeChartMaps
import Full.ComponentModel.ReeChartFactory

/-! # The abstract chart maps for canonical chart models

`canonicalChartRings red model κ hκ : ChartRings O B T D` packages a canonical chart model
(`D` finite free over `k[X]`, reduced) with residue constants `κ`. For integral `Z, W ∈ T` with
`W³ − W = F(Z)`, `canonicalAffineChart red model m F hF Z W h hZ hW : Spec B ⟶ 𝒞` (no `κ`
needed) with `canonicalAffineChart_generic` and `canonicalAffineChart_reduce` (through
`canonicalAffineResidue … κ hκ` and the affine chart of the closed fibre).
-/
noncomputable section
namespace Katz.ComponentModel
open Polynomial Ladic CategoryTheory CategoryTheory.Limits AlgebraicGeometry Ree.ChartImage
  Katz.GaussChartSpecialization
set_option autoImplicit false
set_option quotPrecheck false
set_option linter.unusedSectionVars false

/-! ## Canonical chart models: the stable API -/

section Canonical
variable {L k : Type} [Field L] [Field k] {v : Valuation L NNReal} {c : k →+* L}
    {unit : ∀ x : k, x ≠ 0 → v (c x) = 1} {a : L} {r : Lˣ}
    {A D : Type} [CommRing A] [Algebra L[X] A] [CommRing D] [Algebra k[X] D]
    [Module.Free k[X] D] [Module.Finite k[X] D] [IsReduced D]
    (red : Katz.GaussChartSpecialization.GaussSectionReduction v c unit)
    (model : Katz.GaussChartSpecialization.ChartModelEquiv v c a r A D)

/-- The chart rings of a canonical chart model, for residue constants `κ`. -/
def canonicalChartRings (κ : IsLocalRing.ResidueField v.valuationSubring →+* D)
    (hκ : (Katz.GaussChartSpecialization.canonicalChartModel v c a r A D unit red model).reduce.comp
      (boundedConstant (c := c) (unit := unit) (D := D)) =
        κ.comp (IsLocalRing.residue v.valuationSubring)) :
    ChartRings v.valuationSubring (Katz.GaussChartSpecialization.boundedConstantPullback v c unit D)
      (Katz.GaussChartSpecialization.finitePullback v a r A) D :=
  ⟨(Katz.GaussChartSpecialization.canonicalChartModel v c a r A D unit red model).generic,
    (Katz.GaussChartSpecialization.canonicalChartModel v c a r A D unit red model).reduce,
    boundedConstant (c := c) (unit := unit) (D := D), κ, canonicalGeneric_injective' red model,
    Katz.GaussChartSpecialization.boundedChart_integrallyClosed red model, inferInstance, hκ⟩

theorem canonicalChartRings_constants (κ : IsLocalRing.ResidueField v.valuationSubring →+* D)
    (hκ : (Katz.GaussChartSpecialization.canonicalChartModel v c a r A D unit red model).reduce.comp
      (boundedConstant (c := c) (unit := unit) (D := D)) =
        κ.comp (IsLocalRing.residue v.valuationSubring)) :
    (canonicalChartRings red model κ hκ).g.comp (canonicalChartRings red model κ hκ).ι =
      chartConstant (a := a) (r := r) (A := A) :=
  generic_boundedConstant red model

section Stable
local notation "Bc" => boundedConstantPullback v c unit D
local notation "Tc" => finitePullback v a r A
local notation "g" => (canonicalChartModel v c a r A D unit red model).generic
local notation "q" => (canonicalChartModel v c a r A D unit red model).reduce
local notation "O" => v.valuationSubring
local notation "ιT" => chartConstant (v := v) (a := a) (r := r) (A := A)

variable (m : ℕ) (F : v.valuationSubring[X]) (hF : F.natDegree ≤ 3 * m)
  (Z W : finitePullback v a r A) (h : W ^ 3 - W = F.eval₂ (chartConstant (v := v) (a := a) (r := r) (A := A)) Z)
  (hZ : (canonicalChartModel v c a r A D unit red model).generic.IsIntegralElem Z)
  (hW : (canonicalChartModel v c a r A D unit red model).generic.IsIntegralElem W)

include hZ hW in
theorem canonicalAffine_integral (x : asAffineRing O 3 F) : (g).IsIntegralElem (asAffineLift ιT Z W h x) := by
  have hbase := asAffineLift_base ιT Z W h
  apply adjoinRoot_values_integral (Rb := O) g
  · intro o
    have e := RingHom.congr_fun hbase (C o)
    simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_C] at e
    change (g).IsIntegralElem (asAffineLift ιT Z W h (algebraMap O[X] _ (C o)))
    rw [e]
    exact chartConstant_integral red model o
  · have e := RingHom.congr_fun hbase X
    simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_X] at e
    change (g).IsIntegralElem (asAffineLift ιT Z W h (algebraMap O[X] _ X))
    rw [e]
    exact hZ
  · change (g).IsIntegralElem (asAffineLift ιT Z W h (primeASGenerator 3 F))
    rw [asAffineLift_generator]
    exact hW

/-- The ring map of the affine chart, `O[Z][W]/(W³ − W − F) → B`, `Z ↦ Z`, `W ↦ W`. -/
def canonicalAffineRing : asAffineRing O 3 F →+* Bc :=
  reeChartLift red model _ (canonicalAffine_integral red model F Z W h hZ hW)

/-- **The affine chart map** `Spec B ⟶ 𝒞` of a canonical chart model, for integral `Z, W`. -/
def canonicalAffineChart : Spec (CommRingCat.of Bc) ⟶ asModel O 3 m F hF :=
  Spec.map (CommRingCat.ofHom (canonicalAffineRing red model F Z W h hZ hW)) ≫ asAffineChart O 3 m F hF

theorem canonicalAffineChart_generic :
    Spec.map (CommRingCat.ofHom g) ≫ canonicalAffineChart red model m F hF Z W h hZ hW =
      Spec.map (CommRingCat.ofHom (asAffineLift ιT Z W h)) ≫ asAffineChart O 3 m F hF := by
  rw [canonicalAffineChart, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, canonicalAffineRing,
    reeChartLift_generic]

/-- The abstract affine datum of `(Z, W)`. -/
def canonicalAffineData (κ : IsLocalRing.ResidueField v.valuationSubring →+* D)
    (hκ : (q).comp (boundedConstant (c := c) (unit := unit) (D := D)) =
      κ.comp (IsLocalRing.residue v.valuationSubring)) :
    AffineData (canonicalChartRings red model κ hκ) F :=
  ⟨Z, W, by rw [canonicalChartRings_constants]; exact h, hZ, hW⟩

theorem canonicalAffineRing_eq (κ : IsLocalRing.ResidueField v.valuationSubring →+* D)
    (hκ : (q).comp (boundedConstant (c := c) (unit := unit) (D := D)) =
      κ.comp (IsLocalRing.residue v.valuationSubring)) :
    canonicalAffineRing red model F Z W h hZ hW = (canonicalAffineData red model F Z W h hZ hW κ hκ).chartRing := by
  apply RingHom.ext
  intro x
  apply canonicalGeneric_injective' red model
  have e1 := RingHom.congr_fun (reeChartLift_generic red model _ (canonicalAffine_integral red model F Z W h hZ hW)) x
  have e2 := RingHom.congr_fun ((canonicalChartRings red model κ hκ).lift_generic
    (canonicalAffineData red model F Z W h hZ hW κ hκ).genericMap
    (canonicalAffineData red model F Z W h hZ hW κ hκ).genericMap_integral) x
  simp only [RingHom.comp_apply] at e1 e2
  change g (canonicalAffineRing red model F Z W h hZ hW x) = _ at e1
  change g ((canonicalAffineData red model F Z W h hZ hW κ hκ).chartRing x) = _ at e2
  rw [e1, e2]
  change asAffineLift ιT Z W h x = asAffineLift _ Z W _ x
  have key : ∀ (ι' : O →+* Tc) (_ : ι' = ιT) (h' : W ^ 3 - W = F.eval₂ ι' Z),
      asAffineLift ιT Z W h = asAffineLift ι' Z W h' := by
    rintro _ rfl _; rfl
  rw [key _ (canonicalChartRings_constants red model κ hκ)]

/-- The residue chart of the affine chart: `κ[Z][W]/(W³ − W − F̄) → D`. -/
def canonicalAffineResidue (κ : IsLocalRing.ResidueField v.valuationSubring →+* D)
    (hκ : (q).comp (boundedConstant (c := c) (unit := unit) (D := D)) =
      κ.comp (IsLocalRing.residue v.valuationSubring)) :
    asAffineFibreRing F →+* D :=
  (canonicalAffineData red model F Z W h hZ hW κ hκ).residue

/-- **The reduction of the affine chart** factors through the affine chart of the closed fibre. -/
theorem canonicalAffineChart_reduce (κ : IsLocalRing.ResidueField v.valuationSubring →+* D)
    (hκ : (q).comp (boundedConstant (c := c) (unit := unit) (D := D)) =
      κ.comp (IsLocalRing.residue v.valuationSubring)) :
    Spec.map (CommRingCat.ofHom q) ≫ canonicalAffineChart red model m F hF Z W h hZ hW =
      (Spec.map (CommRingCat.ofHom (canonicalAffineResidue red model F Z W h hZ hW κ hκ)) ≫
        asAffineFibreChart m F hF) ≫ closedFibreInclusion (asStructure O 3 m F hF) := by
  have e := reeAffineChart_reduce hF (canonicalAffineData red model F Z W h hZ hW κ hκ)
  rw [canonicalAffineChart, canonicalAffineRing_eq red model F Z W h hZ hW κ hκ]
  exact e

end Stable

end Canonical

end Katz.ComponentModel
