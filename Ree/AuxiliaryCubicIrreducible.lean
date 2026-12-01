/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.ReeCurveGluing
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.Topology.DenseEmbedding

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Polynomial
namespace Ree.InfinityChart
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {K : Type} [Field K] [CharP K 3]

/-- The infinity chart has no component supported at its coordinate zero:
its coordinate algebra is free over K[u], so localization at u is injective. -/
theorem infinityOverlapMap_injective (n : ℕ) (s : K) (hs : s ≠ 0) :
    Function.Injective (infinityOverlapMap n s hs) := by
  letI := (infinityOverlapMap n s hs).toAlgebra
  letI := infinityOverlapMap_localization n s hs
  intro a b hab
  have hab' : algebraMap (CoordinateAlgebra n s) (OverlapAlgebra n s) a =
      algebraMap (CoordinateAlgebra n s) (OverlapAlgebra n s) b := hab
  obtain ⟨⟨c, hc⟩, hcEq⟩ :=
    (IsLocalization.eq_iff_exists
      (Submonoid.powers (algebraMap K[X] (CoordinateAlgebra n s) X))
      (OverlapAlgebra n s)).mp hab'
  obtain ⟨k, rfl⟩ := hc
  have hk : (X : K[X]) ^ k ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
  apply (IsSMulRegular.of_ne_zero (M := CoordinateAlgebra n s) hk)
  simpa only [Algebra.smul_def, map_pow] using hcEq

/-- The overlap is dense in the infinity chart. -/
theorem toInfinity_denseRange (n : ℕ) (s : K) (hs : s ≠ 0) :
    DenseRange (toInfinity n s hs) := by
  change DenseRange (PrimeSpectrum.comap (infinityOverlapMap n s hs))
  apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
  rw [(RingHom.injective_iff_ker_eq_bot _).mp (infinityOverlapMap_injective n s hs)]
  exact bot_le

/-- The original affine cubic chart is dense in the proper auxiliary
curve, including the chart at infinity. -/
theorem affineInclusion_denseRange (n : ℕ) (s : K) (hs : s ≠ 0) :
    DenseRange (affineInclusion n s hs) := by
  intro z
  rcases chartInclusions_cover n s hs z with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · exact subset_closure (Set.mem_range_self x)
  · refine (toInfinity_denseRange n s hs).induction_on
      (p := fun y => infinityInclusion n s hs y ∈
        closure (Set.range (affineInclusion n s hs))) y
      (isClosed_closure.preimage (infinityInclusion n s hs).continuous) ?_
    intro t
    have h := congrArg (fun f : overlap n s ⟶ gluedCurve n s hs => f t)
      (chartInclusions_agree n s hs)
    change affineInclusion n s hs (toAffine n s t) =
      infinityInclusion n s hs (toInfinity n s hs t) at h
    rw [← h]
    exact subset_closure (Set.mem_range_self (toAffine n s t))

/-- Irreducibility of the glued auxiliary curve follows from its proved
integral affine chart and the proved density of that chart. -/
theorem gluedCurve_irreducible (n : ℕ) (s : K) (hs : s ≠ 0) :
    IrreducibleSpace (gluedCurve n s hs) := by
  letI := quadraticLocalCurve_isIntegral n s hs
  apply (irreducibleSpace_def (gluedCurve n s hs)).mpr
  have h : IsIrreducible (Set.range (affineInclusion n s hs)) := by
    simpa only [Set.image_univ] using
      (IrreducibleSpace.isIrreducible_univ (quadraticLocalCurve n s)).image
        (affineInclusion n s hs) (affineInclusion n s hs).continuous.continuousOn
  change IsIrreducible (Set.univ : Set (gluedCurve n s hs))
  rw [← (affineInclusion_denseRange n s hs).closure_range]
  exact h.closure

end Ree.InfinityChart
