/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.QuadraticASProperInfinityCartier
import Ladic.NativeCartierIdealPowers
import Ladic.NativeOpenChartPrincipalIdealFrame
import Ladic.NativeIdealFrameTransitionCoefficient

/- The doubled infinity Cartier line has full chart frames: one on the
affine chart and t on the infinity chart. The origin ideal satisfies
(t,z)^2=(t), proved from z^2=t-t^3. This is the ramification comparison
needed to compute the norm degree. -/
noncomputable section
namespace Ladic.GaussianProper
open Polynomial CategoryTheory AlgebraicGeometry
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {K : Type} [Field K] [CharP K 3]

theorem originIdeal_square : originIdeal (K := K) ^ 2 =
    Ideal.span {algebraMap K[X] (InfinityAlgebra K) X} := by
  let t := algebraMap K[X] (InfinityAlgebra K) X
  let z := quadraticKummerGenerator (X - X ^ 3 : K[X])
  have ht : t ∈ originIdeal (K := K) := by
    rw [originIdeal_eq_span]
    exact Ideal.subset_span (Set.mem_insert _ _)
  have hz : z ∈ originIdeal (K := K) := by
    rw [originIdeal_eq_span]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hE : z * z = t - t ^ 3 := by
    calc
      _ = z ^ 2 := (pow_two z).symm
      _ = algebraMap K[X] (InfinityAlgebra K) (X - X ^ 3) :=
        quadraticKummerGenerator_equation _
      _ = _ := by rw [map_sub, map_pow]
  have hts : t ∈ (Ideal.span {t} : Ideal (InfinityAlgebra K)) :=
    Ideal.subset_span (Set.mem_singleton _)
  apply le_antisymm
  · rw [originIdeal_eq_span]
    change (Ideal.span {t, z} : Ideal (InfinityAlgebra K)) ^ 2 ≤ Ideal.span {t}
    rw [pow_two (Ideal.span {t, z} : Ideal (InfinityAlgebra K)),
      Ideal.span_pair_mul_span_pair]
    apply Ideal.span_le.mpr
    intro a ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact (Ideal.span {t}).mul_mem_left t hts
    · exact (Ideal.span {t}).mul_mem_right z hts
    · exact (Ideal.span {t}).mul_mem_left z hts
    · rw [hE]
      apply (Ideal.span {t}).sub_mem hts
      exact (Ideal.span {t}).pow_mem_of_mem hts 3 (by decide)
  · apply Ideal.span_le.mpr
    intro a ha
    rcases ha with rfl
    have hzz : z * z ∈ originIdeal (K := K) ^ 2 := by
      rw [pow_two (originIdeal (K := K))]
      exact Ideal.mul_mem_mul hz hz
    have htt : t * t ∈ originIdeal (K := K) ^ 2 := by
      rw [pow_two (originIdeal (K := K))]
      exact Ideal.mul_mem_mul ht ht
    have ht3 : t ^ 3 ∈ originIdeal (K := K) ^ 2 := by
      rw [pow_succ t 2, pow_two t]
      exact (originIdeal (K := K) ^ 2).mul_mem_right t htt
    have h := (originIdeal (K := K) ^ 2).add_mem hzz ht3
    rwa [hE, sub_add_cancel] at h

private theorem ideal_comap_power_equiv {R S : Type} [CommRing R] [CommRing S]
    (e : R ≃+* S) (I : Ideal S) (k : ℕ) :
    (I ^ k).comap e.toRingHom = (I.comap e.toRingHom) ^ k := by
  calc
    (I ^ k).comap e.toRingHom = (I ^ k).map e.symm.toRingHom :=
      (Ideal.map_symm e).symm
    _ = (I.map e.symm.toRingHom) ^ k := Ideal.map_pow e.symm.toRingHom I k
    _ = (I.comap e.toRingHom) ^ k :=
      congrArg (fun J : Ideal R => J ^ k) (Ideal.map_symm e)

private theorem openIdealPower_comap {R : Type} [CommRing R] {X : Scheme}
    (j : Spec (.of R) ⟶ X) [IsOpenImmersion j] (I : X.IdealSheafData) (k : ℕ) :
    (I ^ k).comap j = (I.comap j) ^ k := by
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
    Scheme.IdealSheafData.ideal_pow, Pi.pow_apply,
    Scheme.IdealSheafData.ideal_pow, Pi.pow_apply,
    Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  exact ideal_comap_power_equiv (j.appIso ⊤).symm.commRingCatIsoToRingEquiv _ k

private theorem affineIdeal_power {R : Type} [CommRing R] (I : Ideal R) (k : ℕ) :
    affineIdealSheaf (.of R) I ^ k = affineIdealSheaf (.of R) (I ^ k) := by
  apply Scheme.IdealSheafData.ext_of_isAffine
  simp only [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, affineIdealSheaf_top, Ideal.map_pow]

theorem infinitySquaredIdeal_affine : (infinityIdeal (K := K) ^ 2).comap affineInclusion =
    affineIdealSheaf (.of (AffineAlgebra K)) (Ideal.span {1}) := by
  rw [openIdealPower_comap, infinityIdeal_affine]
  simp only [Ideal.span_singleton_one, affineIdealSheaf_unit]
  change (1 : (affine (K := K)).IdealSheafData) ^ 2 = 1
  exact one_pow 2

theorem infinitySquaredIdeal_infinity : (infinityIdeal (K := K) ^ 2).comap infinityInclusion =
    affineIdealSheaf (.of (InfinityAlgebra K))
      (Ideal.span {algebraMap K[X] (InfinityAlgebra K) X}) := by
  rw [openIdealPower_comap, infinityIdeal_chart, affineIdeal_power, originIdeal_square]

def infinitySquaredAffineFrame : (idealSheafModule (infinityIdeal (K := K) ^ 2)).over
    (nativeOpenChartAffineOpen (affineInclusion (K := K))).1 ≅
      SheafOfModules.unit ((curve (K := K)).ringCatSheaf.over
        (nativeOpenChartAffineOpen (affineInclusion (K := K))).1) :=
  nativeOpenChartPrincipalIdealFrameIso affineInclusion (infinityIdeal ^ 2) 1 one_ne_zero
    infinitySquaredIdeal_affine

def infinitySquaredInfinityFrame : (idealSheafModule (infinityIdeal (K := K) ^ 2)).over
    (nativeOpenChartAffineOpen (infinityInclusion (K := K))).1 ≅
      SheafOfModules.unit ((curve (K := K)).ringCatSheaf.over
        (nativeOpenChartAffineOpen (infinityInclusion (K := K))).1) :=
  nativeOpenChartPrincipalIdealFrameIso infinityInclusion (infinityIdeal ^ 2)
    (algebraMap K[X] (InfinityAlgebra K) X)
    (fun h => X_ne_zero ((FaithfulSMul.algebraMap_injective K[X] (InfinityAlgebra K))
      (h.trans (map_zero _).symm))) infinitySquaredIdeal_infinity

theorem infinitySquaredAffineFrame_coefficient :
    nativeOverUnitEndomorphismCoefficient
      (nativeOpenChartAffineOpen (affineInclusion (K := K))).1
      ((infinitySquaredAffineFrame (K := K)).inv ≫
        (idealSheafModuleι (infinityIdeal (K := K) ^ 2)).over
          (nativeOpenChartAffineOpen (affineInclusion (K := K))).1) = 1 := by
  exact (nativeOpenChartPrincipalIdealFrame_coefficient affineInclusion
    (infinityIdeal ^ 2) 1 one_ne_zero infinitySquaredIdeal_affine).trans
      (map_one (nativeOpenChartRingEquiv (affineInclusion (K := K))))

theorem infinitySquaredInfinityFrame_coefficient :
    nativeOverUnitEndomorphismCoefficient
      (nativeOpenChartAffineOpen (infinityInclusion (K := K))).1
      ((infinitySquaredInfinityFrame (K := K)).inv ≫
        (idealSheafModuleι (infinityIdeal (K := K) ^ 2)).over
          (nativeOpenChartAffineOpen (infinityInclusion (K := K))).1) =
        nativeOpenChartRingEquiv (infinityInclusion (K := K))
          (algebraMap K[X] (InfinityAlgebra K) X) :=
  nativeOpenChartPrincipalIdealFrame_coefficient infinityInclusion (infinityIdeal ^ 2)
    (algebraMap K[X] (InfinityAlgebra K) X)
    (fun h => X_ne_zero ((FaithfulSMul.algebraMap_injective K[X] (InfinityAlgebra K))
      (h.trans (map_zero _).symm))) infinitySquaredIdeal_infinity

theorem infinitySquaredFrame_transition_equation
    {W : (curve (K := K)).Opens}
    (i : W ⟶ (nativeOpenChartAffineOpen (affineInclusion (K := K))).1)
    (j : W ⟶ (nativeOpenChartAffineOpen (infinityInclusion (K := K))).1) :
    nativeOverUnitEndomorphismCoefficient W
      ((localLineRefinementIso (idealSheafModule (infinityIdeal (K := K) ^ 2)) i
        infinitySquaredAffineFrame).inv ≫
          (localLineRefinementIso (idealSheafModule (infinityIdeal (K := K) ^ 2)) j
            infinitySquaredInfinityFrame).hom) *
      (curve (K := K)).presheaf.map j.op
        (nativeOpenChartRingEquiv (infinityInclusion (K := K))
          (algebraMap K[X] (InfinityAlgebra K) X)) = 1 := by
  simpa only [map_one] using nativeIdealFrameTransition_coefficient
    (infinityIdeal (K := K) ^ 2) i j infinitySquaredAffineFrame infinitySquaredInfinityFrame
    1 (nativeOpenChartRingEquiv (infinityInclusion (K := K))
      (algebraMap K[X] (InfinityAlgebra K) X)) infinitySquaredAffineFrame_coefficient
        infinitySquaredInfinityFrame_coefficient

end Ladic.GaussianProper
