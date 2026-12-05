/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.SuzukiInfinityChart
import Full.ComponentModel.SuzukiOverlapLift

/-! # Charts of the other discs into the infinity chart of `𝒞_k`

For `j ≠ k`: the overlap ring of `𝒞_k` maps to `T_j` (`overlapToChart`), compatibly
with the affine chart (`overlapToChart_affine`); the infinity chart ring maps by
`infinityToChart`, whose value on `O[s]` is `s ↦ g ∈ O⟨w_j⟩`. Hence
(`suzukiOtherChartLift_exists`) a lift `χ : coverBRing → B_j` through the generic map,
and the scheme-level chart compatibility `suzukiOtherChart_generic`:
`Spec T_j → Spec B_j → 𝒞_k` equals `Spec T_j → Spec A → 𝒞_k` (the generic affine map). -/
noncomputable section
namespace Suzuki.ComponentModel
open Suzuki Polynomial Ladic Katz.GaussChartSpecialization Katz.ComponentModel
  CategoryTheory AlgebraicGeometry
open scoped TensorProduct LaurentPolynomial
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

variable (n : ℕ) (hn : 1 ≤ n) [Fintype (SuzukiField n)ˣ]
  {Ω : Type} [Field Ω] [CharP Ω 2] [Algebra (OuterChartField n) Ω]
  (w : Valuation Ω NNReal)
  (extendsValue : ∀ x, w (algebraMap (OuterChartField n) Ω x) =
    originalSuzukiSecondRealValuation n x)
  (dense : Dense {x : WithAbs (valuationRealAbsoluteValue w) |
    IsAlgebraic (OuterChartField n) x.ofAbs})
  {j k : (SuzukiField n)ˣ} (hne : j ≠ k)

local notation "𝒪" => w.valuationSubring
local notation "A" => OuterGeometricAlgebra n Ω
local notation "Tj" => finitePullback w (outerGeometricCentre n hn j) (outerGeometricScale n) A
local notation "F0" => compF₀ n hn w extendsValue k
local notation "m0" => compM₀ n hn w extendsValue k
local notation "hF0" => compF₀_degree n hn w extendsValue k

/-- `g` as a unit of `T_j`, with inverse `w_k`. -/
def otherUnit : Tjˣ where
  val := otherBase n hn w extendsValue hne X
  inv := (otherRho n hn w extendsValue dense (k := k)) (algebraMap 𝒪[X] _ X)
  val_inv := otherBase_mul_X n hn w extendsValue dense hne
  inv_val := by rw [mul_comm]; exact otherBase_mul_X n hn w extendsValue dense hne

/-- The constants `𝒪 → T_j`. -/
abbrev constJ : 𝒪 →+* Tj :=
  (otherRho n hn w extendsValue dense (k := k)).comp
    ((algebraMap 𝒪[X] (compAffineRing n hn w extendsValue k)).comp C)

theorem otherRho_base_eval :
    (otherRho n hn w extendsValue dense (k := k)).comp
        (algebraMap 𝒪[X] (compAffineRing n hn w extendsValue k)) =
      Polynomial.eval₂RingHom (constJ n hn w extendsValue dense (j := j) (k := k))
        ((otherUnit n hn w extendsValue dense hne)⁻¹ : Tjˣ) := by
  apply Polynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_C]
  · simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_X]
    rfl

theorem otherBase_eval :
    Polynomial.eval₂RingHom (constJ n hn w extendsValue dense (j := j) (k := k))
        ((otherUnit n hn w extendsValue dense hne : Tjˣ) : Tj) =
      otherBase n hn w extendsValue hne := by
  apply Polynomial.ringHom_ext
  · intro a
    rw [coe_eval₂RingHom, eval₂_C, otherBase_C n hn w extendsValue dense hne a]
    rfl
  · rw [coe_eval₂RingHom, eval₂_X]
    rfl

/-- The level-one root in the affine chart ring. -/
abbrev rootY₀ : compAffineRing n hn w extendsValue k :=
  algebraMap (asAffineRing 𝒪 2 F0) (compAffineRing n hn w extendsValue k)
    (AdjoinRoot.root (primeASPolynomial 2 F0))

theorem rootY₀_equation :
    rootY₀ n hn w extendsValue (k := k) ^ 2 - rootY₀ n hn w extendsValue (k := k) =
      algebraMap 𝒪[X] (compAffineRing n hn w extendsValue k) F0 := by
  have h := AdjoinRoot.eval₂_root (primeASPolynomial 2 F0)
  rw [primeASPolynomial_eval₂] at h
  have h2 := congrArg (algebraMap (asAffineRing 𝒪 2 F0) (compAffineRing n hn w extendsValue k)) h
  rw [map_zero, map_sub, map_sub, map_pow] at h2
  rw [IsScalarTower.algebraMap_apply 𝒪[X] (asAffineRing 𝒪 2 F0) (compAffineRing n hn w extendsValue k)]
  exact sub_eq_zero.mp h2

theorem levelOne_relation :
    (otherRho n hn w extendsValue dense (k := k)) (rootY₀ n hn w extendsValue (k := k)) ^ 2 -
        (otherRho n hn w extendsValue dense (k := k)) (rootY₀ n hn w extendsValue (k := k)) =
      Polynomial.eval₂ (constJ n hn w extendsValue dense (j := j) (k := k))
        (((otherUnit n hn w extendsValue dense hne)⁻¹ : Tjˣ) : Tj) F0 := by
  rw [← coe_eval₂RingHom, ← otherRho_base_eval n hn w extendsValue dense hne]
  have h := congrArg (otherRho n hn w extendsValue dense (j := j) (k := k))
    (rootY₀_equation n hn w extendsValue (k := k))
  rw [RingHom.map_sub, RingHom.map_pow] at h
  exact h

/-- The overlap ring of level one, into `T_j` (`T ↦ g`, `W ↦ Y₀`). -/
def levelOneToChart : asOverlapRing 𝒪 2 F0 →+* Tj :=
  szOverlapLift (constJ n hn w extendsValue dense (j := j) (k := k))
    (otherUnit n hn w extendsValue dense hne)
    ((otherRho n hn w extendsValue dense (k := k)) (rootY₀ n hn w extendsValue (k := k)))
    (levelOne_relation n hn w extendsValue dense hne)

theorem levelOneToChart_affine :
    (levelOneToChart n hn w extendsValue dense hne).comp asAffineOverlap =
      (otherRho n hn w extendsValue dense (k := k)).comp
        (algebraMap (asAffineRing 𝒪 2 F0) (compAffineRing n hn w extendsValue k)) := by
  rw [levelOneToChart, szOverlapLift_affine]
  apply szAdjoinRoot_ringHom_ext
  · change (szAffineLift _ _ _ _).comp (algebraMap 𝒪[X] (asAffineRing 𝒪 2 F0)) =
      ((otherRho n hn w extendsValue dense (k := k)).comp
        (algebraMap (asAffineRing 𝒪 2 F0) (compAffineRing n hn w extendsValue k))).comp
          (algebraMap 𝒪[X] (asAffineRing 𝒪 2 F0))
    rw [szAffineLift_base, RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq,
      otherRho_base_eval n hn w extendsValue dense hne]
  · exact szAffineLift_generator _ _ _ _

local notation "Gk" => compG n hn w extendsValue k

/-- The level-two root in the affine chart ring. -/
abbrev rootY₁ : compAffineRing n hn w extendsValue k := AdjoinRoot.root (primeASPolynomial 2 Gk)

theorem rootY₁_equation :
    rootY₁ n hn w extendsValue (k := k) ^ 2 - rootY₁ n hn w extendsValue (k := k) =
      algebraMap (asAffineRing 𝒪 2 F0) (compAffineRing n hn w extendsValue k) Gk := by
  have h := AdjoinRoot.eval₂_root (primeASPolynomial 2 Gk)
  rw [primeASPolynomial_eval₂] at h
  exact sub_eq_zero.mp h

/-- The overlap ring of `𝒞_k`, into `T_j`. -/
def overlapToChart : coverCRing (asAffineOverlap (O := w.valuationSubring) (p := 2) (F := F0)) 2 Gk →+* Tj :=
  AdjoinRoot.lift (levelOneToChart n hn w extendsValue dense hne)
    ((otherRho n hn w extendsValue dense (k := k)) (rootY₁ n hn w extendsValue (k := k))) (by
    have hG := RingHom.congr_fun (levelOneToChart_affine n hn w extendsValue dense hne) Gk
    rw [RingHom.comp_apply, RingHom.comp_apply] at hG
    have hY := congrArg (otherRho n hn w extendsValue dense (j := j) (k := k))
      (rootY₁_equation n hn w extendsValue (k := k))
    rw [RingHom.map_sub, RingHom.map_pow] at hY
    rw [primeASPolynomial_eval₂, hG, ← hY, sub_self])

theorem overlapToChart_of :
    (overlapToChart n hn w extendsValue dense hne).comp
      (algebraMap (asOverlapRing 𝒪 2 F0)
        (coverCRing (asAffineOverlap (O := w.valuationSubring) (p := 2) (F := F0)) 2 Gk)) =
      levelOneToChart n hn w extendsValue dense hne :=
  AdjoinRoot.lift_comp_of _

theorem overlapToChart_affine :
    (overlapToChart n hn w extendsValue dense hne).comp
        (coverAOverlap (asAffineOverlap (O := w.valuationSubring) (p := 2) (F := F0)) 2 Gk) =
      otherRho n hn w extendsValue dense (k := k) := by
  apply szAdjoinRoot_ringHom_ext
  · change (overlapToChart n hn w extendsValue dense hne).comp
        ((coverAOverlap (asAffineOverlap (O := w.valuationSubring) (p := 2) (F := F0)) 2 Gk).comp
          (algebraMap (asAffineRing 𝒪 2 F0) (compAffineRing n hn w extendsValue k))) =
      (otherRho n hn w extendsValue dense (k := k)).comp
        (algebraMap (asAffineRing 𝒪 2 F0) (compAffineRing n hn w extendsValue k))
    rw [coverAOverlap_base, ← RingHom.comp_assoc, overlapToChart_of n hn w extendsValue dense hne,
      levelOneToChart_affine n hn w extendsValue dense hne]
  · have hr : coverAOverlap (asAffineOverlap (O := w.valuationSubring) (p := 2) (F := F0)) 2 Gk
        (AdjoinRoot.root (primeASPolynomial 2 Gk)) = AdjoinRoot.root _ := by
      letI := (asAffineOverlap (O := w.valuationSubring) (p := 2) (F := F0)).toAlgebra
      exact primeASTensorForward_generator 2 (B := asOverlapRing 𝒪 2 F0) Gk
    rw [RingHom.comp_apply, hr, overlapToChart, AdjoinRoot.lift_root]

local notation "Rinf" => coverBRing 2 (asInfinityCoordinate 𝒪 2 m0 F0) (compM₁ n hn w extendsValue k)
  (compG' n hn w extendsValue k)

/-- The infinity chart ring of `𝒞_k`, into `T_j`. -/
def infinityToChart : Rinf →+* Tj :=
  (overlapToChart n hn w extendsValue dense hne).comp
    (coverBOverlap asAffineOverlap (asInfinityOverlap hF0) 2 (asInfinityCoordinate 𝒪 2 m0 F0)
      (asInfinityCoordinate_isUnit hF0) (compM₁ n hn w extendsValue k) Gk
      (compG' n hn w extendsValue k) (comp_compat n hn w extendsValue k))

theorem infinityToChart_base :
    (infinityToChart n hn w extendsValue dense hne).comp (algebraMap 𝒪[X] Rinf) =
      ((algebraMap (unitGaussCompletion w) Tj).comp (integralGauss w).subtype).comp
        (otherGamma n hn w extendsValue hne) := by
  have e : (infinityToChart n hn w extendsValue dense hne).comp (algebraMap 𝒪[X] Rinf) =
      ((infinityToChart n hn w extendsValue dense hne).comp
        (algebraMap (asInfinityRing 𝒪 2 m0 F0) Rinf)).comp
          (algebraMap 𝒪[X] (asInfinityRing 𝒪 2 m0 F0)) := by
    rw [IsScalarTower.algebraMap_eq 𝒪[X] (asInfinityRing 𝒪 2 m0 F0) Rinf]; rfl
  have e2 : (infinityToChart n hn w extendsValue dense hne).comp
        (algebraMap (asInfinityRing 𝒪 2 m0 F0) Rinf) =
      (overlapToChart n hn w extendsValue dense hne).comp
        ((algebraMap (asOverlapRing 𝒪 2 F0)
          (coverCRing (asAffineOverlap (O := w.valuationSubring) (p := 2) (F := F0)) 2 Gk)).comp
            (asInfinityOverlap hF0)) := by
    rw [infinityToChart, RingHom.comp_assoc, coverBOverlap_base]
  have h1 : (overlapToChart n hn w extendsValue dense hne).comp
      (algebraMap (asOverlapRing 𝒪 2 F0)
        (coverCRing (asAffineOverlap (O := w.valuationSubring) (p := 2) (F := F0)) 2 Gk)) =
      levelOneToChart n hn w extendsValue dense hne := overlapToChart_of n hn w extendsValue dense hne
  rw [e, e2, ← RingHom.comp_assoc, h1, RingHom.comp_assoc, asInfinityOverlap_base,
    ← RingHom.comp_assoc, levelOneToChart, szOverlapLift_base, szLaurentEval_laurent,
    otherBase_eval n hn w extendsValue dense hne]

instance infinityRing_integral : Algebra.IsIntegral 𝒪[X] Rinf := by
  haveI : Module.Finite 𝒪[X] Rinf := Module.Finite.trans (asInfinityRing 𝒪 2 m0 F0) _
  exact Algebra.IsIntegral.of_finite _ _

/-- **Chart lift** for `j ≠ k`, into the infinity chart of `𝒞_k`. -/
theorem suzukiOtherChartLift_exists :
    ∃ χ : Rinf →+*
        boundedConstantPullback w (outerGeometricConstants n)
          (outerGeometricSmoothCharts n w extendsValue hn (selectedOuterChartEquiv n hn) dense).constantsUnit
          (OuterSpecialAlgebra n j),
      (Suzuki.ChartImage.suzukiChartModels n hn w extendsValue dense j).generic.comp χ =
        infinityToChart n hn w extendsValue dense hne :=
  gaussChartLift (originalSuzukiConstantQuadraticPhase n j)
    (outerGeometricGaussReduction n w extendsValue hn (selectedOuterChartEquiv n hn) dense)
    (outerGeometricChartEquiv n w (extendsValue := extendsValue) hn j (selectedOuterChartEquiv n hn j))
    (infinityToChart n hn w extendsValue dense hne) (otherGamma n hn w extendsValue hne)
    (infinityToChart_base n hn w extendsValue dense hne)

theorem spec_ofHom_comp {R S U : Type} [CommRing R] [CommRing S] [CommRing U] (f : R →+* S)
    (g : S →+* U) :
    Spec.map (CommRingCat.ofHom (g.comp f)) =
      Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom f) := by
  rw [CommRingCat.ofHom_comp, Spec.map_comp]

/-- **Scheme-level chart compatibility** for `j ≠ k`: the infinity chart of `𝒞_k`
receives the chart `j` compatibly with the generic affine map. -/
theorem suzukiOtherChart_generic (χ : Rinf →+*
      boundedConstantPullback w (outerGeometricConstants n)
        (outerGeometricSmoothCharts n w extendsValue hn (selectedOuterChartEquiv n hn) dense).constantsUnit
        (OuterSpecialAlgebra n j))
    (hχ : (Suzuki.ChartImage.suzukiChartModels n hn w extendsValue dense j).generic.comp χ =
      infinityToChart n hn w extendsValue dense hne) :
    Spec.map (CommRingCat.ofHom (Suzuki.ChartImage.suzukiChartModels n hn w extendsValue dense j).generic) ≫
        Spec.map (CommRingCat.ofHom χ) ≫
          asCoverInfinityChart 𝒪 2 m0 F0 hF0 (compM₁ n hn w extendsValue k) Gk
            (compG' n hn w extendsValue k) (comp_compat n hn w extendsValue k) =
      Spec.map (CommRingCat.ofHom (Suzuki.ChartImage.suzukiChartModels n hn w extendsValue dense j).restrict) ≫
        suzukiGenericAffine n hn w extendsValue k := by
  rw [← Category.assoc, ← spec_ofHom_comp, hχ, infinityToChart, spec_ofHom_comp, Category.assoc]
  change _ ≫ asCoverToInfinity 𝒪 2 m0 F0 hF0 _ Gk _ _ ≫ _ = _
  rw [← asCoverCharts_agree, ← Category.assoc]
  change Spec.map (CommRingCat.ofHom (overlapToChart n hn w extendsValue dense hne)) ≫
      Spec.map (CommRingCat.ofHom (coverAOverlap asAffineOverlap 2 Gk)) ≫ _ = _
  rw [← Category.assoc, ← spec_ofHom_comp, overlapToChart_affine, suzukiGenericAffine, ← Category.assoc,
    ← spec_ofHom_comp]

end Suzuki.ComponentModel

#print axioms Suzuki.ComponentModel.suzukiOtherChartLift_exists
#print axioms Suzuki.ComponentModel.suzukiOtherChart_generic
