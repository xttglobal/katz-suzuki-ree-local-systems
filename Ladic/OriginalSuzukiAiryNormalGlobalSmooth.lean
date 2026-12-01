/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.OriginalSuzukiAiryInfinityNormalizationFibre
import Ladic.OriginalSuzukiAiryInfinityNativeSmoothness

/-! Smoothness of the same original normal proper Airy cover. The finite
ramification budget exhausts its infinity fibre. Every other point belongs
to the original etale Witt affine chart, while the infinity structure stalk
is formally smooth by its explicit two-equation origin presentation. -/
noncomputable section
namespace Suzuki
open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {K : Type} [Field K] [CharP K 2]

theorem originalAiryNormalAffineToGlobal_structure (n : ℕ) (a : K) :
    originalAiryNormalAffineToGlobal n a ≫ originalAiryNormalGlobalStructureMap n a =
      Spec.map (CommRingCat.ofHom (algebraMap K (OriginalAiryAffineAlgebra n a))) := by
  have hh := (originalAiryNormalGlobalCover_affine_cartesian (K := K) n a).w
  change originalAiryNormalAffineToGlobal n a ≫ originalAiryNormalGlobalCoverMap n a =
    originalAiryAffineCoverMap n a ≫ OriginalAiryReciprocalBase.infinity at hh
  unfold originalAiryNormalGlobalStructureMap
  rw [← Category.assoc, hh, Category.assoc, OriginalAiryReciprocalBase.infinity_structure]
  change Spec.map (CommRingCat.ofHom (algebraMap K[X] (OriginalAiryAffineAlgebra n a))) ≫
    Spec.map (CommRingCat.ofHom (C : K →+* K[X])) = _
  rw [← Spec.map_comp]
  apply congrArg (fun z : K →+* OriginalAiryAffineAlgebra n a => Spec.map (CommRingCat.ofHom z))
  apply RingHom.ext
  intro c
  change algebraMap K[X] (OriginalAiryAffineAlgebra n a) (algebraMap K K[X] c) = _
  exact (IsScalarTower.algebraMap_apply K K[X] (OriginalAiryAffineAlgebra n a) c).symm

instance originalAiryNormalGlobalStructureMap_smooth (n : ℕ) (a : K) :
    Smooth (originalAiryNormalGlobalStructureMap n a) := by
  let s := originalAiryNormalGlobalStructureMap (K := K) n a
  let j := originalAiryNormalAffineToGlobal (K := K) n a
  let A := OriginalAiryAffineAlgebra n a
  letI : IsOpenImmersion j := originalAiryNormalAffineToGlobal_open n a
  letI : LocallyOfFinitePresentation s := inferInstance
  letI : Algebra.Smooth K K[X] := ⟨inferInstance, inferInstance⟩
  letI : Algebra.Smooth K A := Algebra.Smooth.comp K K[X] A
  letI : Smooth (j ≫ s) := by
    rw [originalAiryNormalAffineToGlobal_structure]
    exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
      (RingHom.smooth_algebraMap.mpr inferInstance)
  apply Scheme.Hom.smoothLocus_eq_top_iff.mp
  apply TopologicalSpace.Opens.ext
  ext x
  constructor
  · intro _
    trivial
  · intro _
    obtain (⟨y, hy⟩ | hx) := originalAiryNormalGlobal_affine_or_infinity n a x
    · have hy' : y ∈ (j ≫ s).smoothLocus := by
        rw [Scheme.Hom.smoothLocus_eq_top]
        trivial
      have hjy : j y ∈ s.smoothLocus := by
        change y ∈ j ⁻¹ᵁ s.smoothLocus
        rw [Scheme.Hom.preimage_smoothLocus_eq]
        exact hy'
      exact hy ▸ hjy
    · rw [hx]
      exact originalAiryInfinityNativeStructureStalk_formallySmooth n a

def originalAiryNormalCoefficientFibre (n : ℕ) (a : K)
    (L : Type) [Field L] [Algebra K L] : Scheme :=
  pullback (originalAiryNormalGlobalStructureMap n a)
    (Spec.map (CommRingCat.ofHom (algebraMap K L)))

def originalAiryNormalCoefficientFibreStructure (n : ℕ) (a : K)
    (L : Type) [Field L] [Algebra K L] :
    originalAiryNormalCoefficientFibre n a L ⟶ Spec (.of L) :=
  pullback.snd (originalAiryNormalGlobalStructureMap n a)
    (Spec.map (CommRingCat.ofHom (algebraMap K L)))

theorem originalAiryNormalCoefficientFibre_smooth_proper (n : ℕ) (a : K)
    (L : Type) [Field L] [Algebra K L] :
    Smooth (originalAiryNormalCoefficientFibreStructure n a L) ∧
      IsProper (originalAiryNormalCoefficientFibreStructure n a L) := by
  change Smooth (pullback.snd (originalAiryNormalGlobalStructureMap n a)
    (Spec.map (CommRingCat.ofHom (algebraMap K L)))) ∧
    IsProper (pullback.snd (originalAiryNormalGlobalStructureMap n a)
      (Spec.map (CommRingCat.ofHom (algebraMap K L))))
  exact ⟨inferInstance, inferInstance⟩

end Suzuki
