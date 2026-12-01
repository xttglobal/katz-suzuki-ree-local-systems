/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.QuadraticASProperInfinityPoint
import Ladic.NativeAffinePrimeIdealStalkMaximal
import Ladic.NativeOpenCartierIdealUnit
import Ladic.NativeCartierPointEquationIrreducible
import Ladic.NativeRationalFunctionDvrUnitNeighborhood

/- The rational infinity point of the same proper Gaussian curve, as a
full effective Cartier ideal. Its stalk is the maximal ideal, so rational
transition orders use its own local equation. -/
noncomputable section
namespace Ladic.GaussianProper
open CategoryTheory AlgebraicGeometry
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {K : Type} [Field K] [CharP K 3]

instance infinityQuotient_finite : Module.Finite K (InfinityAlgebra K ⧸ originIdeal) :=
  Module.Finite.equiv (originResidueEquiv (K := K)).symm.toLinearEquiv

def infinityIdeal : (curve (K := K)).IdealSheafData :=
  (nativeAffineFiniteQuotientInclusion (infinityInclusion (K := K)) originIdeal).ker

theorem infinityIdeal_chart : (infinityIdeal (K := K)).comap infinityInclusion =
    affineIdealSheaf (CommRingCat.of (InfinityAlgebra K)) originIdeal :=
  nativeAffineQuotient_kernel_extension_restrict _ (infinityInclusion (K := K))

theorem infinityQuotient_point
    (y : Spec (CommRingCat.of (InfinityAlgebra K ⧸ originIdeal))) :
    nativeAffineFiniteQuotientInclusion (infinityInclusion (K := K)) originIdeal y =
      infinityPoint := by
  apply congrArg (infinityInclusion (K := K))
  apply PrimeSpectrum.ext
  refine ((inferInstance : (originIdeal (K := K)).IsMaximal).eq_of_le
    (PrimeSpectrum.isPrime _).ne_top ?_).symm
  intro a ha
  change Ideal.Quotient.mk originIdeal a ∈ y.asIdeal
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
  exact y.asIdeal.zero_mem

theorem infinityIdeal_support :
    (↑(infinityIdeal (K := K)).support : Set (curve (K := K))) = {infinityPoint} := by
  rw [infinityIdeal, nativeAffineFiniteQuotient_kernel_support (K := K)
    (infinityInclusion (K := K)) (structureMap (K := K)) infinityInclusion_structure]
  apply Set.ext
  intro x
  constructor
  · rintro ⟨y, rfl⟩
    exact infinityQuotient_point y
  · intro hx
    obtain ⟨y⟩ := (inferInstance : Nonempty
      (Spec (CommRingCat.of (InfinityAlgebra K ⧸ originIdeal))))
    exact ⟨y, (infinityQuotient_point y).trans hx.symm⟩

theorem infinityIdeal_affine : (infinityIdeal (K := K)).comap affineInclusion = ⊤ := by
  apply (Scheme.IdealSheafData.support_eq_bot_iff _).mp
  apply TopologicalSpace.Closeds.ext
  rw [Scheme.IdealSheafData.support_comap]
  ext P
  change affineInclusion (K := K) P ∈
    (↑(infinityIdeal (K := K)).support : Set (curve (K := K))) ↔ False
  rw [infinityIdeal_support, Set.mem_singleton_iff]
  exact ⟨fun hp => infinityPoint_not_mem_affine ⟨P, hp⟩, False.elim⟩

theorem infinityIdeal_regular : IsLocallyPrincipalRegularIdealSheaf
    (infinityIdeal (K := K)) := by
  apply nativeAffineIdealCartierRegular (infinityInclusion (K := K))
    infinityIdeal originIdeal originIdeal_ne_bot infinityIdeal_chart
  intro x hx
  exact nativeAffineFiniteQuotient_kernel_stalk_top (K := K)
    (infinityInclusion (K := K)) (structureMap (K := K)) infinityInclusion_structure
    originIdeal x hx

def infinityCartier : EffectiveCartierDivisorData (curve (K := K)) :=
  ⟨infinityIdeal, infinityIdeal_regular⟩

def infinityLine : NativeGeometricLine (curve (K := K)) :=
  effectiveCartierNativeLine (infinityCartier (K := K))

theorem infinityIdeal_stalk_maximal :
    idealSheafStalk (infinityIdeal (K := K)) infinityPoint =
      IsLocalRing.maximalIdeal ((curve (K := K)).presheaf.stalk infinityPoint) :=
  nativeAffinePrimeIdeal_stalk_maximal (CommRingCat.of (InfinityAlgebra K))
    (infinityInclusion (K := K)) infinityIdeal originPoint infinityIdeal_chart

theorem infinityLine_affine_zero : nativeGeometricPicardPullback
    (affineInclusion (K := K)) (nativeGeometricPicardMk _ infinityLine) = 0 :=
  nativeOpenCartierIdealPicard_zero affineInclusion infinityCartier infinityIdeal_affine

theorem cartierTransition_normalization
    (f : (curve (K := K)).functionField) (hf : f ≠ 0) :
    ∃ (U : (curve (K := K)).affineOpens) (hx : infinityPoint ∈ U.1)
      (g : Γ(curve (K := K), U.1)),
      g ∈ nonZeroDivisors Γ(curve (K := K), U.1) ∧
      (infinityIdeal (K := K)).ideal U = Ideal.span {g} ∧
      ∃ (k : ℤ) (V : (curve (K := K)).Opens) (hv : infinityPoint ∈ V)
        (v : Γ(curve (K := K), V)), IsUnit v ∧
        f = algebraMap ((curve (K := K)).presheaf.stalk infinityPoint)
          (curve (K := K)).functionField
          ((curve (K := K)).presheaf.germ V infinityPoint hv v) *
          algebraMap ((curve (K := K)).presheaf.stalk infinityPoint)
            (curve (K := K)).functionField
            ((curve (K := K)).presheaf.germ U.1 infinityPoint hx g) ^ k := by
  obtain ⟨U, hx, g, hreg, hg⟩ := infinityIdeal_regular (K := K) infinityPoint
  have hπ := nativeCartierPointEquation_irreducible infinityIdeal infinityPoint
    (infinityIdeal_stalk_maximal (K := K)) U hx g hg
  obtain ⟨k, V, hv, v, hu, he⟩ := nativeRationalFunction_dvrUnitNeighborhood
    infinityPoint ((curve (K := K)).presheaf.germ U.1 infinityPoint hx g) hπ f hf
  exact ⟨U, hx, g, hreg, hg, k, V, hv, v, hu, he⟩

end Ladic.GaussianProper
