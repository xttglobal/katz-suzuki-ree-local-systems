/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalProperCubicAlgebraBaseChangeCharts
import Ladic.SchemeBinaryGeometry
import Ladic.CubicMumfordBranchCartierEquations
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso

/-! Integrality of the unchanged proper cubic and its constant base
change. Both original chart embeddings and the original overlap are
retained. -/
noncomputable section
namespace Ree.InfinityChart
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Ladic Polynomial
open scoped nonZeroDivisors
variable {K : Type} [Field K] [CharP K 3]

theorem originalCubicOverlap_isDomain (n : ℕ) (s : K) (hs : s ≠ 0) :
    IsDomain (OverlapAlgebra n s) := by
  let A := QuadraticLocalCurveAlgebra n s
  letI : IsDomain A := quadraticLocalCurveAlgebra_isDomain n s hs
  letI : Algebra A (OverlapAlgebra n s) := (affineOverlapMap n s).toAlgebra
  letI := affineOverlapMap_localization n s
  have hx : algebraMap K[X] A X ≠ 0 := by
    simpa only [map_zero] using (primeASAlgebra_base_injective 3 (quadraticLocalCubicPhase n s)).ne
      Polynomial.X_ne_zero
  exact IsLocalization.Away.isDomain (OverlapAlgebra n s) hx

theorem originalCubicInfinityCoordinate_regular (n : ℕ) (s : K) :
    algebraMap K[X] (CoordinateAlgebra n s) X ∈ (CoordinateAlgebra n s)⁰ := by
  let b := (AdjoinRoot.powerBasis' (equation_monic n s)).basis
  apply mem_nonZeroDivisors_iff_left.mpr
  intro f hf
  have hs : (X : K[X]) • f = 0 := by simpa only [Algebra.smul_def] using hf
  apply b.repr.injective
  apply Finsupp.ext
  intro i
  have hi := congrArg (fun z : CoordinateAlgebra n s => b.repr z i) hs
  have hz : b.repr f i = 0 := monic_X.mul_right_eq_zero_iff.mp (by simpa using hi)
  simpa only [map_zero, Finsupp.zero_apply] using hz

theorem originalCubicInfinity_isDomain (n : ℕ) (s : K) (hs : s ≠ 0) :
    IsDomain (CoordinateAlgebra n s) := by
  let C := CoordinateAlgebra n s
  let O := OverlapAlgebra n s
  letI : IsDomain O := originalCubicOverlap_isDomain n s hs
  letI : Algebra C O := (infinityOverlapMap n s hs).toAlgebra
  letI := infinityOverlapMap_localization n s hs
  have hi : Function.Injective (infinityOverlapMap n s hs) :=
    IsLocalization.injective O
      (Submonoid.powers_le.mpr (originalCubicInfinityCoordinate_regular n s))
  exact Function.Injective.isDomain (infinityOverlapMap n s hs) hi

theorem originalCubicGluedCurve_integral (n : ℕ) (s : K) (hs : s ≠ 0) :
    IsIntegral (gluedCurve n s hs) := by
  letI := quadraticLocalCurveAlgebra_isDomain n s hs
  letI := originalCubicInfinity_isDomain n s hs
  letI := originalCubicOverlap_isDomain n s hs
  letI : IsIntegral (quadraticLocalCurve n s) := quadraticLocalCurve_isIntegral n s hs
  letI : IsIntegral (chart n s) := inferInstanceAs (IsIntegral (Spec _))
  letI : IsOpenImmersion (affineInclusion n s hs) := (chartInclusions_open n s hs).1
  letI : IsOpenImmersion (infinityInclusion n s hs) := (chartInclusions_open n s hs).2
  haveI : Nonempty (overlap n s) := by
    change Nonempty (Spec (CommRingCat.of (OverlapAlgebra n s)))
    infer_instance
  let z : overlap n s := Classical.choice inferInstance
  apply integral_of_binaryCover (affineInclusion n s hs) (infinityInclusion n s hs)
    (chartInclusions_cover n s hs)
  refine ⟨(toAffine n s) z, (toInfinity n s hs) z, ?_⟩
  exact congrArg (fun f : overlap n s ⟶ gluedCurve n s hs => f z)
    (chartInclusions_agree n s hs)

theorem originalProperCubic_integral (n : ℕ) (s : K) (hs : s ≠ 0) :
    IsIntegral (properCubicScheme n s hs) := by
  letI := originalCubicGluedCurve_integral n s hs
  exact IsIntegral.of_isIso (eqToIso (properCubicScheme_eq n s hs)).inv

theorem originalProperCubicConstantBaseChange_integral (n : ℕ) (s : K) (hs : s ≠ 0) :
    IsIntegral (originalProperCubicAlgebraBaseChangeScheme n s hs K) := by
  letI := originalProperCubic_integral n s hs
  have hid : Spec.map (CommRingCat.ofHom (algebraMap K K)) =
      𝟙 (Spec (CommRingCat.of K)) := by
    change Spec.map (𝟙 (CommRingCat.of K)) = _
    exact Spec.map_id _
  letI : IsIso (Spec.map (CommRingCat.ofHom (algebraMap K K))) := by
    rw [hid]
    infer_instance
  letI : IsIso (originalProperCubicAlgebraBaseChangeProjection n s hs K) := by
    change IsIso (pullback.fst _ _)
    infer_instance
  exact IsIntegral.of_isIso (inv (originalProperCubicAlgebraBaseChangeProjection n s hs K))

end Ree.InfinityChart
