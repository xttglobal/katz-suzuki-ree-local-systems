/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeResiduePresentation
import ReeDiscSeparation
import Ree.LaurentFiniteConstants
import Ladic.SchemeBinarySource
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Fintype.Option
import Mathlib.LinearAlgebra.Basis.Prod

/-! The case-specific smooth, separated finite family of original Ree
charts over the common geometric field. -/
noncomputable section
namespace Ree.LaurentTower

open Ladic Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Katz.GaussChartSpecialization
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000

instance finiteConstantUnits (n : ℕ) : Fintype (FiniteConstants n)ˣ := by
  classical
  infer_instance

abbrev ChartLabels (n : ℕ) := Option ((FiniteConstants n)ˣ × FiniteConstants n)

/-- On the same W-line, the origin has degree six with one elliptic
component, and a critical chart has degree six with two components. -/
def ReeChartResidue (n : ℕ) (k : Type) [Field k] : ChartLabels n → Type
  | none => OriginResidue k
  | some _ => CriticalResidue k

instance reeChartResidueCommRing (n : ℕ) (k : Type) [Field k] (i : ChartLabels n) :
    CommRing (ReeChartResidue n k i) := by
  cases i with
  | none => exact inferInstanceAs (CommRing (OriginResidue k))
  | some i => exact inferInstanceAs (CommRing (CriticalResidue k))

instance reeChartResidueAlgebra (n : ℕ) (k : Type) [Field k] (i : ChartLabels n) :
    Algebra k[X] (ReeChartResidue n k i) := by
  cases i with
  | none => exact inferInstanceAs (Algebra k[X] (OriginResidue k))
  | some i => exact inferInstanceAs (Algebra k[X] (CriticalResidue k))

private theorem gaussianAlgebraSmooth (k : Type) [Field k] [CharP k 3] :
    Algebra.Smooth k (QuadraticASCurveAlgebra k) := by
  letI : Algebra.Smooth k k[X] := ⟨inferInstance, inferInstance⟩
  letI : Algebra.Smooth k[X] (QuadraticASCurveAlgebra k) := ⟨inferInstance, inferInstance⟩
  exact Algebra.Smooth.comp k k[X] (QuadraticASCurveAlgebra k)

private theorem reeChartResidue_smooth (n : ℕ) (k : Type) [Field k] [CharP k 3]
    (i : ChartLabels n) :
    Smooth (Spec.map (CommRingCat.ofHom ((algebraMap k[X] (ReeChartResidue n k i)).comp
      (Polynomial.C : k →+* k[X])))) := by
  have hGauss := gaussianAlgebraSmooth k
  cases i with
  | none =>
    change Smooth (Spec.map (CommRingCat.ofHom
      ((algebraMap k[X] (OriginResidue k)).comp (algebraMap k k[X]))))
    rw [← IsScalarTower.algebraMap_eq]
    exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
      (RingHom.smooth_algebraMap.mpr (Algebra.Smooth.of_equiv (originResidueGaussianEquiv k).symm))
  | some j =>
    let B := QuadraticASCurveAlgebra k
    let Xg := Spec (CommRingCat.of B)
    let p := Spec.map (CommRingCat.ofHom (algebraMap k (CriticalResidue k)))
    let u := coprodSpec B B
    have hcover (z : (Xg ⨿ Xg : Scheme)) :
        (∃ x, (coprod.inl : Xg ⟶ Xg ⨿ Xg) x = z) ∨
          (∃ x, (coprod.inr : Xg ⟶ Xg ⨿ Xg) x = z) := by
      obtain ⟨x, rfl⟩ := (coprodMk Xg Xg).surjective z
      cases x with
      | inl y => exact Or.inl ⟨y, (coprodMk_inl Xg Xg y).symm⟩
      | inr y => exact Or.inr ⟨y, (coprodMk_inr Xg Xg y).symm⟩
    have hp : Smooth (u ≫ p) := by
      apply property_of_binary_source (@Smooth) coprod.inl coprod.inr hcover
      · rw [← Category.assoc, coprodSpec_inl, ← Spec.map_comp]
        exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
          (RingHom.smooth_algebraMap.mpr hGauss)
      · rw [← Category.assoc, coprodSpec_inr, ← Spec.map_comp]
        exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
          (RingHom.smooth_algebraMap.mpr hGauss)
    change Smooth (Spec.map (CommRingCat.ofHom
      ((algebraMap k[X] (CriticalResidue k)).comp (algebraMap k k[X]))))
    rw [← IsScalarTower.algebraMap_eq]
    exact (MorphismProperty.cancel_left_of_respectsIso (@Smooth) u p).mp hp

variable {n : ℕ} (hn : 1 ≤ n)
variable {L k : Type} [Field L] [CharP L 3] [IsAlgClosed L] [Field k] [CharP k 3]
    [Algebra (firstField n) L]
variable (v : Valuation L NNReal) [(firstCoordinateValuation n).HasExtension v]
variable (constants : k →+* L) (tower : Extension n →+* L)
variable (ht : ∀ x : firstField n, tower (x : Extension n) = algebraMap (firstField n) L x)
local notation "s" => tower (originalClusterS n)
local notation "A" => OriginalLocalFourierProductAlgebra n s

include ht in
theorem geometryChart_pole_value : 1 < v s := by
  change 1 < v (tower (originalFirstClusterS n : Extension n))
  rw [ht]
  simpa only [map_one] using
    (Valuation.HasExtension.val_map_lt_iff (firstCoordinateValuation n) v 1
      (originalFirstClusterS n)).mpr (by
        simpa only [map_one] using originalFirstClusterS_value_gt_one n)

private theorem geometryChart_pole_ne_zero : s ≠ 0 := by
  apply (map_ne_zero tower).mpr
  intro hz
  apply originalFirstClusterS_ne_zero n
  exact Subtype.ext hz

local notation "Labels" => ((FiniteConstants n)ˣ × FiniteConstants n)

private def geometryCriticalCentre (i : Labels) : L :=
  tower (originalExactCriticalCenter hn i.1 i.2 : Extension n)

include ht in
private theorem geometryCriticalChart (i : Labels) :
    ∃ r : Lˣ, s ^ (3 * h n + 2) * (geometryCriticalCentre hn tower i) ^ (m n - 2) * (r : L)^2 = -1 ∧
      HasConstantModel v constants (geometryCriticalCentre hn tower i) r A (CriticalResidue k) := by
  apply originalCritical_hasConstantModel v constants hn i.1 i.2 tower
    (geometryChart_pole_value v tower ht)
  rw [ht]
  exact (Valuation.HasExtension.val_map_eq_one_iff (firstCoordinateValuation n) v _).mpr
    (originalExactCriticalCenter_value hn i.1 i.2)

def geometryCentres (i : ChartLabels n) : L :=
  i.elim 0 (geometryCriticalCentre hn tower)

def geometryCriticalScales (i : Labels) : Lˣ :=
  Classical.choose (geometryCriticalChart hn v constants tower ht i)

theorem geometryCriticalScale_normalized (i : Labels) :
    s ^ (3 * h n + 2) * (geometryCentres hn tower (some i)) ^ (m n - 2) *
      (geometryCriticalScales hn v constants tower ht i : L)^2 = -1 :=
  (Classical.choose_spec (geometryCriticalChart hn v constants tower ht i)).1

def geometryScales (i : ChartLabels n) : Lˣ :=
  i.elim (Units.mk0 ((s ^ a n)⁻¹)
    (inv_ne_zero (pow_ne_zero _ (geometryChart_pole_ne_zero tower))))
    (geometryCriticalScales hn v constants tower ht)

private theorem geometryCharts_separated (i j : ChartLabels n) (hne : i ≠ j) :
    v (geometryScales hn v constants tower ht i : L) <
      v (geometryCentres hn tower i - geometryCentres hn tower j) := by
  let b := geometryCriticalScales hn v constants tower ht
  have eqS : s = algebraMap (firstField n) L (originalFirstClusterS n) := ht (originalFirstClusterS n)
  have hb (p : Labels) :
      (algebraMap (firstField n) L (originalFirstClusterS n)) ^ (3 * h n + 2) *
        (algebraMap (firstField n) L (originalExactCriticalCenter hn p.1 p.2)) ^ (m n - 2) *
        (b p : L)^2 = -1 := by
    rw [← eqS, ← ht]
    exact (Classical.choose_spec (geometryCriticalChart hn v constants tower ht p)).1
  have hcent (p : ChartLabels n) : geometryCentres hn tower p = originalReeDiscCentre hn p := by
    cases p with
    | none => rfl
    | some p => exact ht (originalExactCriticalCenter hn p.1 p.2)
  have hscale (p : ChartLabels n) :
      (geometryScales hn v constants tower ht p : L) = (originalReeDiscScale b p : L) := by
    cases p with
    | some p => rfl
    | none =>
      change ((s ^ a n)⁻¹) = ((algebraMap (firstField n) L (originalFirstClusterS n) ^ a n)⁻¹)
      rw [eqS]
  rw [hcent, hcent, hscale]
  exact originalReeDiscs_separated hn v b hb i j hne

/-- The family satisfies the finite smooth constant-chart hypotheses of the
shared specialization comparison. -/
theorem originalReeSmoothConstantCharts
    (constantsUnit : ∀ x : k, x ≠ 0 → v (constants x) = 1)
    (residueId : ∃ e : k ≃+* IsLocalRing.ResidueField v.valuationSubring,
      ∀ x : k, ∃ hx : constants x ∈ v.valuationSubring,
        IsLocalRing.residue v.valuationSubring ⟨constants x, hx⟩ = e x) :
    SmoothConstantCharts v constants (geometryCentres hn tower)
      (geometryScales hn v constants tower ht) A (ReeChartResidue n k) := by
  refine ⟨constantsUnit, residueId, inferInstance, ?_, ?_, reeChartResidue_smooth n k, ?_,
    geometryCharts_separated hn v constants tower ht⟩
  · intro i
    cases i with
    | none => exact inferInstanceAs (Module.Free k[X] (OriginResidue k))
    | some i => exact inferInstanceAs (Module.Free k[X] (CriticalResidue k))
  · intro i
    cases i with
    | none => exact inferInstanceAs (Module.Finite k[X] (OriginResidue k))
    | some i => exact inferInstanceAs (Module.Finite k[X] (CriticalResidue k))
  · intro i
    cases i with
    | none =>
      exact originalOrigin_hasConstantModel v constants n s
        (geometryChart_pole_ne_zero tower) (geometryChart_pole_value v tower ht)
    | some p =>
      exact (Classical.choose_spec (geometryCriticalChart hn v constants tower ht p)).2

end Ree.LaurentTower
