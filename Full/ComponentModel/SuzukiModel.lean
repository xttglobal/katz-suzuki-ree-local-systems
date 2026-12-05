/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.SuzukiChart
import Full.ComponentModel.SuzukiCover

/-! # The Suzuki component model `𝒞_z` and its affine chart

`suzukiComponent z = asCover O 2 m F₀ hF M G G' hG`, the length-two Witt cover
of `ℙ¹_O` in the disc coordinate `w` of the selected outer disc of `z`, with
`(F₀, F₁) = componentPhase z`, `m = natDegree F₀`, `M = natDegree F₁ + 3m`.
It is proper over `Spec O` (`asCoverStructure_proper`).

* `suzukiAffineMap z : coverARing 2 G →+* A`: `Z ↦ w = (x − c_z)/r`,
  `Y₀ ↦ Y₀^gen − y₀`, `Y₁ ↦ (Y^gen − y)₁` (the generic Witt solution corrected by the
  polynomial coboundary).
* `suzukiGenericAffine z : Spec A ⟶ 𝒞_z`, the map of the generic affine curve
  into the affine chart (input of `outerNormalization_extend`).
* `suzukiOwnChartLift_exists`: the chart `Spec B_z` lifts through the generic map,
  `generic ∘ χ = restrict ∘ suzukiAffineMap`.
-/
noncomputable section
namespace Suzuki.ComponentModel
open Suzuki Polynomial Ladic Katz.GaussChartSpecialization Katz.ComponentModel
  CategoryTheory AlgebraicGeometry
open scoped TensorProduct
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

variable (n : ℕ) (hn : 1 ≤ n) [Fintype (SuzukiField n)ˣ]
  {Ω : Type} [Field Ω] [CharP Ω 2] [Algebra (OuterChartField n) Ω]
  (w : Valuation Ω NNReal)
  (extendsValue : ∀ x, w (algebraMap (OuterChartField n) Ω x) =
    originalSuzukiSecondRealValuation n x)
  (z : (SuzukiField n)ˣ)

local notation "O" => w.valuationSubring
local notation "A" => OuterGeometricAlgebra n Ω

/-- Level-one phase. -/
abbrev compF₀ : O[X] := (componentPhase n hn w extendsValue z).coeff 0
/-- Level-two phase. -/
abbrev compF₁ : O[X] := (componentPhase n hn w extendsValue z).coeff 1
/-- Level-one scale exponent. -/
abbrev compM₀ : ℕ := (compF₀ n hn w extendsValue z).natDegree
/-- Level-two scale exponent. -/
abbrev compM₁ : ℕ := (compF₁ n hn w extendsValue z).natDegree + 3 * compM₀ n hn w extendsValue z

theorem compF₀_degree : (compF₀ n hn w extendsValue z).natDegree ≤ 2 * compM₀ n hn w extendsValue z := by
  unfold compM₀; omega

theorem compF₁_degree : (compF₁ n hn w extendsValue z).natDegree ≤ 2 * compM₁ n hn w extendsValue z := by
  unfold compM₁; omega

theorem comp_scale : 3 * compM₀ n hn w extendsValue z ≤ 2 * compM₁ n hn w extendsValue z := by
  unfold compM₁; omega

/-- Second-level parameters. -/
abbrev compG : asAffineRing O 2 (compF₀ n hn w extendsValue z) :=
  wittCoverG (compF₀ n hn w extendsValue z) (compF₁ n hn w extendsValue z)

abbrev compG' : asInfinityRing O 2 (compM₀ n hn w extendsValue z) (compF₀ n hn w extendsValue z) :=
  wittCoverG' (compM₀ n hn w extendsValue z) (compM₁ n hn w extendsValue z)
    (compF₀ n hn w extendsValue z) (compF₁ n hn w extendsValue z)

theorem comp_compat :
    asInfinityOverlap (compF₀_degree n hn w extendsValue z) (compG' n hn w extendsValue z) =
      asInfinityOverlap (compF₀_degree n hn w extendsValue z)
          (asInfinityCoordinate O 2 (compM₀ n hn w extendsValue z) (compF₀ n hn w extendsValue z)) ^
        (2 * compM₁ n hn w extendsValue z) * asAffineOverlap (compG n hn w extendsValue z) :=
  wittCover_compat _ _ _ _ (compF₀_degree n hn w extendsValue z) (compF₁_degree n hn w extendsValue z)
    (comp_scale n hn w extendsValue z)

/-- **The component model `𝒞_z`.** -/
abbrev suzukiComponent : Scheme :=
  asCover O 2 (compM₀ n hn w extendsValue z) (compF₀ n hn w extendsValue z)
    (compF₀_degree n hn w extendsValue z) (compM₁ n hn w extendsValue z)
    (compG n hn w extendsValue z) (compG' n hn w extendsValue z) (comp_compat n hn w extendsValue z)

/-- Its structure map to `Spec O` (proper: `asCoverStructure_proper`). -/
abbrev suzukiComponentStructure : suzukiComponent n hn w extendsValue z ⟶ Spec (.of O) :=
  asCoverStructure O 2 (compM₀ n hn w extendsValue z) (compF₀ n hn w extendsValue z)
    (compF₀_degree n hn w extendsValue z) (compM₁ n hn w extendsValue z)
    (compG n hn w extendsValue z) (compG' n hn w extendsValue z) (comp_compat n hn w extendsValue z)

/-- The affine chart ring `O[Z][Y₀][Y₁]/(…)`. -/
abbrev compAffineRing := coverARing 2 (compG n hn w extendsValue z)

/-- The integral polynomials in the disc coordinate, inside `A`. -/
abbrev compBase : O[X] →+* A :=
  (algebraMap (Polynomial Ω) A).comp (discCoord w (outerGeometricCentre n hn z) (outerGeometricScale n))

/-- The corrected generic Witt solution. -/
abbrev compSol : W₂ A := componentSolution n hn w extendsValue z

theorem compSol_zero :
    (compSol n hn w extendsValue z).coeff 0 ^ 2 + (compSol n hn w extendsValue z).coeff 0 =
      compBase n hn w z (compF₀ n hn w extendsValue z) := by
  letI := discAlgebra n hn w z
  exact witt_solution_first _ _ (componentSolution_equation n hn w extendsValue z)

theorem compSol_one :
    (compSol n hn w extendsValue z).coeff 1 ^ 2 + (compSol n hn w extendsValue z).coeff 1 +
        (compSol n hn w extendsValue z).coeff 0 ^ 2 + (compSol n hn w extendsValue z).coeff 0 ^ 3 =
      compBase n hn w z (compF₁ n hn w extendsValue z) := by
  letI := discAlgebra n hn w z
  exact witt_solution_second _ _ (componentSolution_equation n hn w extendsValue z)

/-- Level one: `asAffineRing → A`. -/
def compLevelOne : asAffineRing O 2 (compF₀ n hn w extendsValue z) →+* A :=
  AdjoinRoot.lift (compBase n hn w z) ((compSol n hn w extendsValue z).coeff 0) (by
    have h2 : (2 : A) = 0 := CharTwo.two_eq_zero
    simp only [primeASPolynomial, eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C]
    linear_combination compSol_zero n hn w extendsValue z -
      (compSol n hn w extendsValue z).coeff 0 * h2)

/-- **The affine chart map** `coverARing 2 G → A`. -/
def suzukiAffineMap : compAffineRing n hn w extendsValue z →+* A :=
  AdjoinRoot.lift (compLevelOne n hn w extendsValue z) ((compSol n hn w extendsValue z).coeff 1) (by
    have h1 : compLevelOne n hn w extendsValue z (compG n hn w extendsValue z) =
        compBase n hn w z (compF₁ n hn w extendsValue z) -
          (compSol n hn w extendsValue z).coeff 0 ^ 2 - (compSol n hn w extendsValue z).coeff 0 ^ 3 := by
      unfold compG wittCoverG compLevelOne
      rw [map_sub, map_sub, map_pow, map_pow, AdjoinRoot.lift_root]
      congr 2
      exact AdjoinRoot.lift_of _
    have h2 : (2 : A) = 0 := CharTwo.two_eq_zero
    simp only [primeASPolynomial, eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C]
    rw [h1]
    linear_combination compSol_one n hn w extendsValue z -
      (compSol n hn w extendsValue z).coeff 1 * h2)

theorem suzukiAffineMap_base :
    (suzukiAffineMap n hn w extendsValue z).comp (algebraMap O[X] (compAffineRing n hn w extendsValue z)) =
      compBase n hn w z := by
  rw [IsScalarTower.algebraMap_eq O[X] (asAffineRing O 2 (compF₀ n hn w extendsValue z))
    (compAffineRing n hn w extendsValue z), ← RingHom.comp_assoc]
  ext q
  · simp [suzukiAffineMap, compLevelOne]
  · simp [suzukiAffineMap, compLevelOne]

/-- The generic affine curve into the component model, through its affine chart. -/
def suzukiGenericAffine : Spec (.of A) ⟶ suzukiComponent n hn w extendsValue z :=
  Spec.map (CommRingCat.ofHom (suzukiAffineMap n hn w extendsValue z)) ≫
    asCoverAffineChart O 2 (compM₀ n hn w extendsValue z) (compF₀ n hn w extendsValue z)
      (compF₀_degree n hn w extendsValue z) (compM₁ n hn w extendsValue z)
      (compG n hn w extendsValue z) (compG' n hn w extendsValue z) (comp_compat n hn w extendsValue z)

instance compAffineRing_integral : Algebra.IsIntegral O[X] (compAffineRing n hn w extendsValue z) := by
  haveI : Module.Finite O[X] (compAffineRing n hn w extendsValue z) :=
    Module.Finite.trans (asAffineRing O 2 (compF₀ n hn w extendsValue z)) _
  exact Algebra.IsIntegral.of_finite _ _

variable (dense : Dense {x : WithAbs (valuationRealAbsoluteValue w) |
    IsAlgebraic (OuterChartField n) x.ofAbs})

/-- **Own chart lift**: `Spec B_z → Spec (coverARing 2 G)`. -/
theorem suzukiOwnChartLift_exists :
    ∃ χ : compAffineRing n hn w extendsValue z →+*
        boundedConstantPullback w (outerGeometricConstants n)
          (outerGeometricSmoothCharts n w extendsValue hn (selectedOuterChartEquiv n hn) dense).constantsUnit
          (OuterSpecialAlgebra n z),
      (Suzuki.ChartImage.suzukiChartModels n hn w extendsValue dense z).generic.comp χ =
        (Suzuki.ChartImage.suzukiChartModels n hn w extendsValue dense z).restrict.comp
          (suzukiAffineMap n hn w extendsValue z) :=
  discChartLift (originalSuzukiConstantQuadraticPhase n z)
    (outerGeometricGaussReduction n w extendsValue hn (selectedOuterChartEquiv n hn) dense)
    (outerGeometricChartEquiv n w (extendsValue := extendsValue) hn z (selectedOuterChartEquiv n hn z))
    (suzukiAffineMap n hn w extendsValue z) (suzukiAffineMap_base n hn w extendsValue z)

end Suzuki.ComponentModel

#print axioms Suzuki.ComponentModel.suzukiGenericAffine
#print axioms Suzuki.ComponentModel.suzukiOwnChartLift_exists
