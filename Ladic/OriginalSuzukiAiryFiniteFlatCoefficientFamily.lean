/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.OriginalSuzukiAiryNativePicardNorm
import Ladic.OriginalSuzukiAiryNormalGlobalSmooth
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-! The same original rank-four Airy cover is finite flat over its
reciprocal base. This follows from the finite free algebras on its two
Cartesian charts, including the intrinsic inverse normalization. Every
base change of this cover is finite flat. Its coefficient family is
smooth proper over arbitrary coefficient rings, including nonreduced and
zero rings. -/
noncomputable section
namespace Suzuki
open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {K : Type} [Field K] [CharP K 2]

private theorem originalAiryNormalInverseCover_flat (n : ℕ) (a : K) :
    Flat (originalAiryNormalInverseCoverMap n a) := by
  rw [originalAiryNormalInverseCoverMap, Flat.SpecMap_iff]
  change (algebraMap K[X] (OriginalAiryIntrinsicInverseNormalization n a)).Flat
  letI : Module.Free K[X] (OriginalAiryIntrinsicInverseNormalization n a) :=
    OriginalAiryNativeNorm.inverseNormalization_free n a
  have hf : Module.Flat K[X] (OriginalAiryIntrinsicInverseNormalization n a) :=
    Module.Flat.of_free
  exact RingHom.flat_algebraMap_iff.mpr hf

private theorem originalAiryPositiveCover_flat (n : ℕ) (a : K) :
    Flat (originalAiryAffineCoverMap n a) := by
  rw [originalAiryAffineCoverMap, Flat.SpecMap_iff]
  change (algebraMap K[X] (OriginalAiryAffineAlgebra n a)).Flat
  letI : Module.Free K[X] (OriginalAiryAffineAlgebra n a) := wittAlgebra_free _
  have hf : Module.Flat K[X] (OriginalAiryAffineAlgebra n a) := Module.Flat.of_free
  exact RingHom.flat_algebraMap_iff.mpr hf

/-- Flatness belongs to the original normal proper Airy cover, through
its two rank-four affine charts. -/
instance originalAiryNormalGlobalCoverMap_flat (n : ℕ) (a : K) :
    Flat (originalAiryNormalGlobalCoverMap n a) :=
  Ladic.property_of_binary_pullbacks (@Flat)
    OriginalAiryReciprocalBase.affine OriginalAiryReciprocalBase.infinity
    OriginalAiryReciprocalBase.covered (originalAiryNormalGlobalCoverMap n a)
    (originalAiryNormalInverseToGlobal n a) (originalAiryNormalAffineToGlobal n a)
    (originalAiryNormalInverseCoverMap n a) (originalAiryAffineCoverMap n a)
    (originalAiryNormalGlobalCover_inverse_cartesian n a)
    (originalAiryNormalGlobalCover_affine_cartesian n a)
    (originalAiryNormalInverseCover_flat n a) (originalAiryPositiveCover_flat n a)

/-- Arbitrary scheme base changes retain the original finite flat cover.
In particular this applies to the reciprocal base over every coefficient ring. -/
theorem originalAiryNormalGlobalCover_baseChange_finite_flat (n : ℕ) (a : K)
    (T : Scheme) (g : T ⟶ OriginalAiryReciprocalBase.base (K := K)) :
    IsFinite (pullback.snd (originalAiryNormalGlobalCoverMap n a) g) ∧
      Flat (pullback.snd (originalAiryNormalGlobalCoverMap n a) g) :=
  ⟨inferInstance, inferInstance⟩

def originalAiryNormalCoefficientFamily (n : ℕ) (a : K)
    (B : Type) [CommRing B] [Algebra K B] : Scheme :=
  pullback (originalAiryNormalGlobalStructureMap n a)
    (Spec.map (CommRingCat.ofHom (algebraMap K B)))

def originalAiryNormalCoefficientFamilyStructure (n : ℕ) (a : K)
    (B : Type) [CommRing B] [Algebra K B] :
    originalAiryNormalCoefficientFamily n a B ⟶ Spec (.of B) :=
  pullback.snd (originalAiryNormalGlobalStructureMap n a)
    (Spec.map (CommRingCat.ofHom (algebraMap K B)))

/-- Smooth properness of the Airy family holds over arbitrary coefficient
rings, without reducedness, field, or nontriviality hypotheses. -/
theorem originalAiryNormalCoefficientFamily_smooth_proper (n : ℕ) (a : K)
    (B : Type) [CommRing B] [Algebra K B] :
    Smooth (originalAiryNormalCoefficientFamilyStructure n a B) ∧
      IsProper (originalAiryNormalCoefficientFamilyStructure n a B) := by
  change Smooth (pullback.snd (originalAiryNormalGlobalStructureMap n a)
    (Spec.map (CommRingCat.ofHom (algebraMap K B)))) ∧
    IsProper (pullback.snd (originalAiryNormalGlobalStructureMap n a)
      (Spec.map (CommRingCat.ofHom (algebraMap K B))))
  exact ⟨inferInstance, inferInstance⟩

end Suzuki
