/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.ResidueIdentifyCover
import Full.ComponentModel.SuzukiModel

/-! # Suzuki: closed fibre of the component model over the constants field

For `O = w.valuationSubring` and a residue identification `e : κ ≃+* GeometricConstants` which
is a retraction of the constants (`he : (residueMap e).comp componentConstants = id`), the
closed fibre of `suzukiComponent … z` is the explicit second Artin–Schreier level over
`GeometricConstants` built from the leaf phase `originalSuzukiConstantQuadraticPhase n z`:

  `suzukiClosedFibreIso … z e he :
     asCover k 2 M₀ leaf₀ _ M₁ (wittCoverG leaf₀ leaf₁) (wittCoverG' M₀ M₁ leaf₀ leaf₁) _ ≅
       closedFibre (suzukiComponentStructure … z)`

with `leafᵢ = (originalSuzukiConstantQuadraticPhase n z).coeff i`, `M₀ = compM₀`, `M₁ = compM₁`.
The reductions `compF₀_reduce`, `compF₁_reduce` say `F̄ᵢ = leafᵢ`; the base change of the Witt
parameters is `wittCoverG_baseChangeTo`, `wittCoverG'_baseChangeTo`.
-/
noncomputable section
namespace Suzuki.ComponentModel
open Suzuki Polynomial Ladic Katz.GaussChartSpecialization Katz.ComponentModel
  CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

theorem residueMap_eq_zero {O : Type} [CommRing O] [IsLocalRing O] {k : Type} [Field k]
    (e : IsLocalRing.ResidueField O ≃+* k) (q : O[X])
    (hq : ∀ j, q.coeff j ∈ IsLocalRing.maximalIdeal O) : q.map (residueMap e) = 0 := by
  ext j
  rw [coeff_map, coeff_zero, residueMap, RingHom.comp_apply,
    (IsLocalRing.residue_eq_zero_iff _).mpr (hq j), map_zero]

variable (n : ℕ) (hn : 1 ≤ n) [Fintype (SuzukiField n)ˣ]
  {Ω : Type} [Field Ω] [CharP Ω 2] [Algebra (OuterChartField n) Ω]
  (w : Valuation Ω NNReal)
  (extendsValue : ∀ x, w (algebraMap (OuterChartField n) Ω x) =
    originalSuzukiSecondRealValuation n x)
  (z : (SuzukiField n)ˣ)
  (e : IsLocalRing.ResidueField w.valuationSubring ≃+* GeometricConstants)
  (he : (residueMap e).comp (componentConstants n hn w extendsValue) = RingHom.id _)

/-- The reduced leaf phases. -/
abbrev leaf₀ : GeometricConstants[X] := (originalSuzukiConstantQuadraticPhase n z).coeff 0
abbrev leaf₁ : GeometricConstants[X] := (originalSuzukiConstantQuadraticPhase n z).coeff 1

include he in
theorem compF₀_reduce :
    (compF₀ n hn w extendsValue z).map (residueMap e) = leaf₀ n z := by
  have h0 := componentPhase_error n hn w extendsValue z 0
  change ((W₂.map (Polynomial.mapRingHom (componentConstants n hn w extendsValue))
      (originalSuzukiConstantQuadraticPhase n z) + componentError n hn w extendsValue z).coeff 0).map
        (residueMap e) = _
  rw [W₂.add_coeff_zero, Polynomial.map_add, residueMap_eq_zero e _ h0, add_zero]
  change ((leaf₀ n z).map (componentConstants n hn w extendsValue)).map (residueMap e) = _
  rw [Polynomial.map_map, he, Polynomial.map_id]

include he in
theorem compF₁_reduce :
    (compF₁ n hn w extendsValue z).map (residueMap e) = leaf₁ n z := by
  have h0 := componentPhase_error n hn w extendsValue z 0
  have h1 := componentPhase_error n hn w extendsValue z 1
  change ((W₂.map (Polynomial.mapRingHom (componentConstants n hn w extendsValue))
      (originalSuzukiConstantQuadraticPhase n z) + componentError n hn w extendsValue z).coeff 1).map
        (residueMap e) = _
  rw [W₂.add_coeff_one, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
    residueMap_eq_zero e _ h0, residueMap_eq_zero e _ h1, add_zero, mul_zero, sub_zero]
  change ((leaf₁ n z).map (componentConstants n hn w extendsValue)).map (residueMap e) = _
  rw [Polynomial.map_map, he, Polynomial.map_id]

include he in
theorem leaf₀_degree : (leaf₀ n z).natDegree ≤ 2 * compM₀ n hn w extendsValue z := by
  rw [← compF₀_reduce n hn w extendsValue z e he]
  exact natDegree_map_le.trans (compF₀_degree n hn w extendsValue z)

include he in
theorem leaf₁_degree : (leaf₁ n z).natDegree ≤ 2 * compM₁ n hn w extendsValue z := by
  rw [← compF₁_reduce n hn w extendsValue z e he]
  exact natDegree_map_le.trans (compF₁_degree n hn w extendsValue z)

/-- The compatibility for the reduced Witt parameters. -/
theorem leaf_compat :
    asInfinityOverlap (leaf₀_degree n hn w extendsValue z e he)
        (wittCoverG' (compM₀ n hn w extendsValue z) (compM₁ n hn w extendsValue z)
          (leaf₀ n z) (leaf₁ n z)) =
      asInfinityOverlap (leaf₀_degree n hn w extendsValue z e he)
          (asInfinityCoordinate GeometricConstants 2 (compM₀ n hn w extendsValue z) (leaf₀ n z)) ^
        (2 * compM₁ n hn w extendsValue z) * asAffineOverlap (wittCoverG (leaf₀ n z) (leaf₁ n z)) :=
  wittCover_compat _ _ _ _ (leaf₀_degree n hn w extendsValue z e he)
    (leaf₁_degree n hn w extendsValue z e he) (comp_scale n hn w extendsValue z)

/-- **The Suzuki closed fibre**, as the explicit second level over `GeometricConstants`. -/
def suzukiClosedFibreIso :
    asCover GeometricConstants 2 (compM₀ n hn w extendsValue z) (leaf₀ n z)
        (leaf₀_degree n hn w extendsValue z e he) (compM₁ n hn w extendsValue z)
        (wittCoverG (leaf₀ n z) (leaf₁ n z))
        (wittCoverG' (compM₀ n hn w extendsValue z) (compM₁ n hn w extendsValue z)
          (leaf₀ n z) (leaf₁ n z))
        (leaf_compat n hn w extendsValue z e he) ≅
      Ree.ChartImage.closedFibre (suzukiComponentStructure n hn w extendsValue z) :=
  residueIdentifyCoverIso e 2 _ _ _ _ _ _ _ (leaf₀ n z) (compF₀_reduce n hn w extendsValue z e he)
    _ _ _ _
    (wittCoverG_baseChangeTo e _ _ _ _ _ (compF₁_reduce n hn w extendsValue z e he))
    (wittCoverG'_baseChangeTo e _ _ _ _ _ _ _ (compF₁_reduce n hn w extendsValue z e he))

theorem suzukiClosedFibreIso_inclusion :
    (suzukiClosedFibreIso n hn w extendsValue z e he).hom ≫
        Ree.ChartImage.closedFibreInclusion (suzukiComponentStructure n hn w extendsValue z) =
      residueIdentifyCoverMap e 2 _ _ _ _ _ _ _ (leaf₀ n z)
        (compF₀_reduce n hn w extendsValue z e he) _ _ _ _
        (wittCoverG_baseChangeTo e _ _ _ _ _ (compF₁_reduce n hn w extendsValue z e he))
        (wittCoverG'_baseChangeTo e _ _ _ _ _ _ _ (compF₁_reduce n hn w extendsValue z e he)) :=
  residueIdentifyCoverIso_inclusion _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem suzukiClosedFibreIso_structure :
    (suzukiClosedFibreIso n hn w extendsValue z e he).hom ≫
        pullback.snd (suzukiComponentStructure n hn w extendsValue z)
          (Spec.map (CommRingCat.ofHom (IsLocalRing.residue w.valuationSubring))) =
      asCoverStructure GeometricConstants 2 (compM₀ n hn w extendsValue z) (leaf₀ n z)
          (leaf₀_degree n hn w extendsValue z e he) (compM₁ n hn w extendsValue z)
          (wittCoverG (leaf₀ n z) (leaf₁ n z))
          (wittCoverG' (compM₀ n hn w extendsValue z) (compM₁ n hn w extendsValue z)
            (leaf₀ n z) (leaf₁ n z))
          (leaf_compat n hn w extendsValue z e he) ≫
        Spec.map (CommRingCat.ofHom (e : IsLocalRing.ResidueField w.valuationSubring →+* _)) :=
  residueIdentifyCoverIso_structure _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem suzukiClosedFibreIso_affineChart :
    asCoverAffineChart GeometricConstants 2 (compM₀ n hn w extendsValue z) (leaf₀ n z)
          (leaf₀_degree n hn w extendsValue z e he) (compM₁ n hn w extendsValue z)
          (wittCoverG (leaf₀ n z) (leaf₁ n z))
          (wittCoverG' (compM₀ n hn w extendsValue z) (compM₁ n hn w extendsValue z)
            (leaf₀ n z) (leaf₁ n z))
          (leaf_compat n hn w extendsValue z e he) ≫
        (suzukiClosedFibreIso n hn w extendsValue z e he).hom ≫
          Ree.ChartImage.closedFibreInclusion (suzukiComponentStructure n hn w extendsValue z) =
      Spec.map (CommRingCat.ofHom (coverABaseChange 2 (compG n hn w extendsValue z)
        (wittCoverG (leaf₀ n z) (leaf₁ n z))
        (asAffineBaseChangeTo e 2 _ (leaf₀ n z) (compF₀_reduce n hn w extendsValue z e he))
        (wittCoverG_baseChangeTo e _ _ _ _ _ (compF₁_reduce n hn w extendsValue z e he)))) ≫
        asCoverAffineChart _ 2 _ _ (compF₀_degree n hn w extendsValue z) _
          (compG n hn w extendsValue z) (compG' n hn w extendsValue z)
          (comp_compat n hn w extendsValue z) :=
  residueIdentifyCoverIso_affineChart _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem suzukiClosedFibreIso_infinityChart :
    asCoverInfinityChart GeometricConstants 2 (compM₀ n hn w extendsValue z) (leaf₀ n z)
          (leaf₀_degree n hn w extendsValue z e he) (compM₁ n hn w extendsValue z)
          (wittCoverG (leaf₀ n z) (leaf₁ n z))
          (wittCoverG' (compM₀ n hn w extendsValue z) (compM₁ n hn w extendsValue z)
            (leaf₀ n z) (leaf₁ n z))
          (leaf_compat n hn w extendsValue z e he) ≫
        (suzukiClosedFibreIso n hn w extendsValue z e he).hom ≫
          Ree.ChartImage.closedFibreInclusion (suzukiComponentStructure n hn w extendsValue z) =
      Spec.map (CommRingCat.ofHom (coverBBaseChange 2
        (asInfinityCoordinate _ 2 (compM₀ n hn w extendsValue z) (compF₀ n hn w extendsValue z))
        (compM₁ n hn w extendsValue z) (compG' n hn w extendsValue z)
        (asInfinityCoordinate GeometricConstants 2 (compM₀ n hn w extendsValue z) (leaf₀ n z))
        (wittCoverG' (compM₀ n hn w extendsValue z) (compM₁ n hn w extendsValue z)
          (leaf₀ n z) (leaf₁ n z))
        (asInfinityBaseChangeTo e 2 _ _ (leaf₀ n z) (compF₀_reduce n hn w extendsValue z e he))
        (asInfinityBaseChangeTo_coordinate e 2 _ _ _ (compF₀_reduce n hn w extendsValue z e he))
        (wittCoverG'_baseChangeTo e _ _ _ _ _ _ _ (compF₁_reduce n hn w extendsValue z e he)))) ≫
        asCoverInfinityChart _ 2 _ _ (compF₀_degree n hn w extendsValue z) _
          (compG n hn w extendsValue z) (compG' n hn w extendsValue z)
          (comp_compat n hn w extendsValue z) :=
  residueIdentifyCoverIso_infinityChart _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

end Suzuki.ComponentModel

#print axioms Suzuki.ComponentModel.suzukiClosedFibreIso
#print axioms Suzuki.ComponentModel.suzukiClosedFibreIso_affineChart
#print axioms Suzuki.ComponentModel.suzukiClosedFibreIso_infinityChart
#print axioms Suzuki.ComponentModel.suzukiClosedFibreIso_structure
