/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.ActualProperBoundaryReflection
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! The reduced infinity origin has exactly the support of the original
chart's U=0 fiber. The V-cube equation proves this on all prime ideals;
the nonreduced U=0 fiber is not asserted to be fixed by reflection. -/

noncomputable section
namespace Ree.InfinityChart
open CategoryTheory AlgebraicGeometry Polynomial Ladic
variable {K : Type} [Field K] [CharP K 3]
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem infinityOrigin_surjective (n : ℕ) (s : K) :
    Function.Surjective (infinityOrigin n s) := by
  intro c
  exact ⟨algebraMap K (CoordinateAlgebra n s) c,
    (infinityOrigin n s).commutes c⟩

theorem properInfinityOriginInclusion_structure
    (n : ℕ) (s : K) (hs : s ≠ 0) :
    properInfinityOriginInclusion n s hs ≫ gluedStructure n s hs = 𝟙 _ := by
  change (Spec.map (CommRingCat.ofHom (infinityOrigin n s).toRingHom) ≫
    infinityInclusion n s hs) ≫ gluedStructure n s hs = _
  rw [Category.assoc, infinityInclusion_structure]
  have he : infinityStructure n s =
      Spec.map (CommRingCat.ofHom (algebraMap K (CoordinateAlgebra n s))) := by
    change Spec.map (CommRingCat.ofHom
        (algebraMap K[X] (CoordinateAlgebra n s))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K K[X])) = _
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact (IsScalarTower.algebraMap_eq K K[X] (CoordinateAlgebra n s)).symm
  rw [he, ← Spec.map_comp]
  have hc : CommRingCat.ofHom (algebraMap K (CoordinateAlgebra n s)) ≫
      CommRingCat.ofHom (infinityOrigin n s).toRingHom = 𝟙 (CommRingCat.of K) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c
    exact (infinityOrigin n s).commutes c
  rw [hc, Spec.map_id]

instance properInfinityOriginInclusion_isClosedImmersion
    (n : ℕ) (s : K) (hs : s ≠ 0) :
    IsClosedImmersion (properInfinityOriginInclusion n s hs) :=
  isClosedImmersion_of_comp_eq_id (gluedStructure n s hs)
    (properInfinityOriginInclusion n s hs)
    (properInfinityOriginInclusion_structure n s hs)

theorem infinityOrigin_kernel_le_prime_iff
    (n : ℕ) (s : K) (p : Ideal (CoordinateAlgebra n s)) [hp : p.IsPrime] :
    RingHom.ker (infinityOrigin n s).toRingHom ≤ p ↔ infinityU n s ∈ p := by
  constructor
  · intro h
    exact h (infinityOrigin_U n s)
  · intro hu
    have huPow : infinityU n s ^ (2 * scaleExponent n) ∈ p :=
      p.pow_mem_of_mem hu (2 * scaleExponent n)
        (Nat.mul_pos (by decide) (scaleExponent_pos n))
    have ht : algebraMap K[X] (CoordinateAlgebra n s)
        (X * (quadraticLocalCubicPhase n s).reverse) ∈ p := by
      rw [map_mul]
      exact p.mul_mem_right _ hu
    have hvPow : infinityV n s ^ 3 ∈ p := by
      rw [sub_eq_iff_eq_add.mp (infinity_equation n s)]
      exact p.add_mem ht (p.mul_mem_right _ huPow)
    have hv : infinityV n s ∈ p := hp.mem_of_pow_mem 3 hvPow
    let q := Ideal.Quotient.mkₐ K p
    have hq : q = (Algebra.ofId K (CoordinateAlgebra n s ⧸ p)).comp
        (infinityOrigin n s) := by
      apply infinity_hom_ext n s
      · simp only [AlgHom.comp_apply, infinityOrigin_U, map_zero]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hu
      · simp only [AlgHom.comp_apply, infinityOrigin_V, map_zero]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hv
    intro y hy
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q y = 0
    rw [hq, AlgHom.comp_apply]
    change algebraMap K (CoordinateAlgebra n s ⧸ p) (infinityOrigin n s y) = 0
    change infinityOrigin n s y = 0 at hy
    rw [hy, map_zero]

theorem infinityOrigin_range_eq_zeroLocus (n : ℕ) (s : K) :
    Set.range (PrimeSpectrum.comap (infinityOrigin n s).toRingHom) =
      PrimeSpectrum.zeroLocus {infinityU n s} := by
  rw [_root_.range_comap_of_surjective _ _ (infinityOrigin_surjective n s)]
  ext p
  simp only [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
  exact infinityOrigin_kernel_le_prime_iff n s p.asIdeal

end Ree.InfinityChart
