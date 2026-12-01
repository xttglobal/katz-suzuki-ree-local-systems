/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalProperCubicNormOverlapGeometry
import Ree.CurveCoherentMayerVietoris
import Ree.ReeOverlapDeck
import Ladic.ActualSpecAlgebraBaseChangeNaturality

/-! The same original proper cubic charts retain their scalar structures
and cover the unchanged proper curve. These maps determine the arbitrary
coefficient-algebra base-change charts. -/
noncomputable section
namespace Ree.InfinityChart
open CategoryTheory AlgebraicGeometry Ladic Polynomial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {K : Type} [Field K] [CharP K 3]
  (n : ℕ) (s : K) (hs : s ≠ 0)

local instance : IsOpenImmersion (originalProperCubicAffineChartInclusion n s hs) := by
  letI : IsOpenImmersion (affineInclusion n s hs) := (chartInclusions_open n s hs).1
  unfold originalProperCubicAffineChartInclusion
  infer_instance

local instance : IsOpenImmersion (originalProperCubicInfinityChartInclusion n s hs) := by
  letI : IsOpenImmersion (infinityInclusion n s hs) := (chartInclusions_open n s hs).2
  unfold originalProperCubicInfinityChartInclusion
  infer_instance

theorem originalProperCubicAffineChart_scalar :
    originalProperCubicAffineChartInclusion n s hs ≫ properCubicStructure n s hs =
      Spec.map (CommRingCat.ofHom (algebraMap K (QuadraticLocalCurveAlgebra n s))) := by
  rw [← properCubicStructure_transport n s hs]
  unfold originalProperCubicAffineChartInclusion
  rw [Category.assoc, Iso.inv_hom_id_assoc, affineInclusion_structure]
  change Spec.map (CommRingCat.ofHom (algebraMap K[X] (QuadraticLocalCurveAlgebra n s))) ≫
    Spec.map (CommRingCat.ofHom (algebraMap K K[X])) = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← IsScalarTower.algebraMap_eq K K[X] (QuadraticLocalCurveAlgebra n s)]

theorem originalProperCubicInfinityChart_scalar :
    originalProperCubicInfinityChartInclusion n s hs ≫ properCubicStructure n s hs =
      Spec.map (CommRingCat.ofHom (algebraMap K (CoordinateAlgebra n s))) := by
  rw [← properCubicStructure_transport n s hs]
  unfold originalProperCubicInfinityChartInclusion
  rw [Category.assoc, Iso.inv_hom_id_assoc, infinityInclusion_structure]
  change Spec.map (CommRingCat.ofHom (algebraMap K[X] (CoordinateAlgebra n s))) ≫
    Spec.map (CommRingCat.ofHom (algebraMap K K[X])) = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← IsScalarTower.algebraMap_eq K K[X] (CoordinateAlgebra n s)]

def originalProperCubicOverlapChartInclusion :
    overlap n s ⟶ properCubicScheme n s hs :=
  toAffine n s ≫ originalProperCubicAffineChartInclusion n s hs

theorem originalProperCubicOverlapChart_scalar :
    originalProperCubicOverlapChartInclusion n s hs ≫ properCubicStructure n s hs =
      Spec.map (CommRingCat.ofHom (algebraMap K (OverlapAlgebra n s))) := by
  unfold originalProperCubicOverlapChartInclusion
  rw [Category.assoc, originalProperCubicAffineChart_scalar]
  have ht : toAffine n s = Spec.map (CommRingCat.ofHom (affineToOverlapAlg n s).toRingHom) := rfl
  rw [ht]
  exact actualSpecAlgebraMap_structure K (QuadraticLocalCurveAlgebra n s)
    (OverlapAlgebra n s) (affineToOverlapAlg n s)

theorem originalProperCubicScalarCharts_cover :
    (originalProperCubicAffineChartInclusion n s hs).opensRange ⊔
      (originalProperCubicInfinityChartInclusion n s hs).opensRange = ⊤ := by
  let E := eqToIso (properCubicScheme_eq n s hs)
  ext z
  constructor
  · intro _
    trivial
  · intro _
    have he : E.inv (E.hom z) = z := by
      have h := congrArg (fun a : properCubicScheme n s hs ⟶ properCubicScheme n s hs => a z)
        E.hom_inv_id
      change E.inv (E.hom z) = z at h
      exact h
    rcases chartInclusions_cover n s hs (E.hom z) with ha | hb
    · rcases ha with ⟨a, ha⟩
      left
      refine ⟨a, ?_⟩
      change E.inv (affineInclusion n s hs a) = z
      exact (congrArg E.inv ha).trans he
    · rcases hb with ⟨b, hb⟩
      right
      refine ⟨b, ?_⟩
      change E.inv (infinityInclusion n s hs b) = z
      exact (congrArg E.inv hb).trans he

end Ree.InfinityChart
