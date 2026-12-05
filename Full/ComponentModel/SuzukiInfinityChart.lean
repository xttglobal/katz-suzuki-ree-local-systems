/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.SuzukiStructure
import Full.ComponentModel.SuzukiSeparation
import Full.ComponentModel.GaussChartLift
import GaussChartFlatness

/-! # The other discs land in the infinity chart of `𝒞_k`

Fix `j ≠ k`. On the generic chart ring `T_j = K⟨w_j⟩ ⊗ A` of the disc `j`, the
coordinate `w_k = β + w_j` (`β = outerShift j k`, `|β| > 1`) is a unit whose
inverse `g` lies in `O⟨w_j⟩` (`gaussShift_inverse`). Hence the restriction of
the affine chart map of `𝒞_k`,

`ρ = restrict_j ∘ suzukiAffineMap k : coverARing 2 G → T_j`,

extends over the overlap ring (`T ↦ g`): `overlapToChart`, with
`overlapToChart ∘ coverAOverlap = ρ` (`overlapToChart_affine`). Its
composite with the infinity overlap map is `infinityToChart`, which sends the
infinity coordinate to `g`; the infinity ring is integral over `O[s]`, so
`infinityToChart` lifts through the generic map of the chart model of `j`
(`suzukiOtherChartLift_exists`, by `gaussChartLift`). -/
noncomputable section
namespace Suzuki.ComponentModel
open Suzuki Polynomial Ladic Katz.GaussChartSpecialization Katz.ComponentModel
  CategoryTheory AlgebraicGeometry
open scoped TensorProduct LaurentPolynomial
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

section Generic
variable {L k₀ : Type} [Field L] [Field k₀] [CharP L 2] [CharP k₀ 2]
  {v : Valuation L NNReal} {c : k₀ →+* L}
  {unit : ∀ x : k₀, x ≠ 0 → v (c x) = 1} {a : L} {r : Lˣ}
  {B : Type} [CommRing B] [Algebra L[X] B] (φ : W₂ k₀[X])

set_option synthInstance.maxHeartbeats 2000000 in
theorem canonicalRestrict_algebraMap (red : GaussSectionReduction v c unit)
    (chosen : ChartModelEquiv v c a r B (WittAlgebra φ)) (q : L[X]) :
    (canonicalChartModel v c a r B (WittAlgebra φ) unit red chosen).restrict (algebraMap L[X] B q) =
      algebraMap (unitGaussCompletion v) (finitePullback v a r B) (coordinate v a r q) := by
  letI : Algebra L[X] (unitGaussCompletion v) := (coordinate v a r).toAlgebra
  change (Algebra.TensorProduct.includeRight : B →ₐ[L[X]] unitGaussCompletion v ⊗[L[X]] B)
    (algebraMap L[X] B q) = _
  rw [AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply]
  rfl

end Generic

variable (n : ℕ) (hn : 1 ≤ n) [Fintype (SuzukiField n)ˣ]
  {Ω : Type} [Field Ω] [CharP Ω 2] [Algebra (OuterChartField n) Ω]
  (w : Valuation Ω NNReal)
  (extendsValue : ∀ x, w (algebraMap (OuterChartField n) Ω x) =
    originalSuzukiSecondRealValuation n x)
  (dense : Dense {x : WithAbs (valuationRealAbsoluteValue w) |
    IsAlgebraic (OuterChartField n) x.ofAbs})
  {j k : (SuzukiField n)ˣ} (hne : j ≠ k)

local notation "O" => w.valuationSubring
local notation "A" => OuterGeometricAlgebra n Ω
local notation "Tj" => finitePullback w (outerGeometricCentre n hn j) (outerGeometricScale n) A

variable (j) in
/-- The restriction `A → T_j` of the chart model of `j`. -/
abbrev chartRestrict : A →+* Tj :=
  (Suzuki.ChartImage.suzukiChartModels n hn w extendsValue dense j).restrict

local notation "restrictj" => chartRestrict n hn w extendsValue dense j

/-- Restriction to the chart `j` of polynomials in `x`. -/
theorem restrict_algebraMap (q : Polynomial Ω) :
    restrictj (algebraMap (Polynomial Ω) A q) =
      algebraMap (unitGaussCompletion w) Tj
        (coordinate w (outerGeometricCentre n hn j) (outerGeometricScale n) q) :=
  canonicalRestrict_algebraMap _ _ _ q

theorem restrict_comp :
    (restrictj).comp (algebraMap (Polynomial Ω) A) =
      (algebraMap (unitGaussCompletion w) Tj).comp
        (coordinate w (outerGeometricCentre n hn j) (outerGeometricScale n)) :=
  RingHom.ext (restrict_algebraMap n hn w extendsValue dense)

/-- The coordinate of the disc `k`, seen on the chart of `j`. -/
theorem coordinate_discCoord_other :
    (coordinate w (outerGeometricCentre n hn j) (outerGeometricScale n)).comp
      (discCoord w (outerGeometricCentre n hn k) (outerGeometricScale n)) =
      (polynomialUnitGaussEmbedding w).comp
        (((Polynomial.aeval (C (outerShift n hn j k) + X)).toRingHom).comp
          (Polynomial.mapRingHom w.valuationSubring.subtype)) := by
  apply Polynomial.ringHom_ext
  · intro x
    simp [discCoord, coordinate]
  · simp only [discCoord, coordinate, RingHom.comp_apply, Polynomial.coe_mapRingHom,
      Polynomial.map_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, map_mul, aeval_C,
      map_sub]
    simp only [Polynomial.algebraMap_eq, outerShift]
    have hr : ((outerGeometricScale n : Ωˣ) : Ω) ≠ 0 := (outerGeometricScale n : Ωˣ).ne_zero
    rw [← map_sub, ← map_mul]
    congr 1
    have h1 : C ((outerGeometricScale n : Ωˣ) : Ω)⁻¹ * C ((outerGeometricScale n : Ωˣ) : Ω) = 1 := by
      rw [← C_mul, inv_mul_cancel₀ hr, C_1]
    rw [C_mul, C_sub]
    linear_combination X * h1

include extendsValue hne in
theorem otherInverse_exists :
    ∃ g : unitGaussCompletion w,
      g * polynomialUnitGaussEmbedding w (C (outerShift n hn j k) + X) = 1 ∧ ‖g‖ < 1 :=
  gaussShift_inverse w (outerShift n hn j k) (outerShift_gt_one n hn w extendsValue hne)

/-- The inverse `g = 1/w_k` on the chart `j`. -/
def otherInverse : unitGaussCompletion w :=
  Classical.choose (otherInverse_exists n hn w extendsValue hne)

theorem otherInverse_spec :
    otherInverse n hn w extendsValue hne *
        polynomialUnitGaussEmbedding w (C (outerShift n hn j k) + X) = 1 ∧
      ‖otherInverse n hn w extendsValue hne‖ < 1 :=
  Classical.choose_spec (otherInverse_exists n hn w extendsValue hne)

/-- `g` as an element of `O⟨w_j⟩`. -/
def otherInverseIntegral : integralGauss w :=
  ⟨otherInverse n hn w extendsValue hne, (otherInverse_spec n hn w extendsValue hne).2.le⟩

/-- `O[s] → O⟨w_j⟩`, `s ↦ g`. -/
def otherGamma : O[X] →+* integralGauss w :=
  Polynomial.eval₂RingHom (integralGaussCoefficient w) (otherInverseIntegral n hn w extendsValue hne)

/-- `O[s] → T_j`, `s ↦ g`. -/
abbrev otherBase : O[X] →+* Tj :=
  ((algebraMap (unitGaussCompletion w) Tj).comp (integralGauss w).subtype).comp
    (otherGamma n hn w extendsValue hne)

/-- The restricted affine chart map. -/
abbrev otherRho : compAffineRing n hn w extendsValue k →+* Tj :=
  (restrictj).comp (suzukiAffineMap n hn w extendsValue k)

theorem otherRho_base :
    (otherRho n hn w extendsValue dense (k := k)).comp
        (algebraMap O[X] (compAffineRing n hn w extendsValue k)) =
      (algebraMap (unitGaussCompletion w) Tj).comp
        ((polynomialUnitGaussEmbedding w).comp
          (((Polynomial.aeval (C (outerShift n hn j k) + X)).toRingHom).comp
            (Polynomial.mapRingHom w.valuationSubring.subtype))) := by
  rw [RingHom.comp_assoc, suzukiAffineMap_base, compBase, ← RingHom.comp_assoc,
    restrict_comp, RingHom.comp_assoc, coordinate_discCoord_other]

/-- The coordinate `w_k` on the chart `j` is the inverse of `s ↦ g`. -/
theorem otherBase_mul_X :
    otherBase n hn w extendsValue hne X *
        (otherRho n hn w extendsValue dense (k := k)) (algebraMap O[X] _ X) = 1 := by
  have e1 : otherBase n hn w extendsValue hne X =
      algebraMap (unitGaussCompletion w) Tj (otherInverse n hn w extendsValue hne) := by
    simp [otherBase, otherGamma, otherInverseIntegral]
  have e2 : (otherRho n hn w extendsValue dense (k := k)) (algebraMap O[X] _ X) =
      algebraMap (unitGaussCompletion w) Tj
        (polynomialUnitGaussEmbedding w (C (outerShift n hn j k) + X)) := by
    rw [← RingHom.comp_apply _ (algebraMap O[X] _), otherRho_base]
    simp
  rw [e1, e2, ← RingHom.map_mul, (otherInverse_spec n hn w extendsValue hne).1, RingHom.map_one]

theorem otherBase_C (o : O) :
    otherBase n hn w extendsValue hne (C o) =
      (otherRho n hn w extendsValue dense (k := k)) (algebraMap O[X] _ (C o)) := by
  rw [← RingHom.comp_apply _ (algebraMap O[X] _), otherRho_base]
  simp [otherBase, otherGamma]
  rfl

end Suzuki.ComponentModel
