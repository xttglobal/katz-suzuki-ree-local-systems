/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.OriginalSuzukiAiryNormalizedInverseChart
import Ladic.OriginalSuzukiAiryFiniteProperGlobalCover

/-! A normal finite proper global cover of the original Airy phase: glue its
unchanged positive Witt algebra to its intrinsic inverse Dedekind
normalization through their same original Laurent cover. The resulting map to
the monic model retains the original affine chart and coordinates. Geometric
nearby cycles and their character ranks remain separate. -/
noncomputable section
namespace Suzuki
open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
variable {K : Type} [Field K] [CharP K 2]

private theorem normalPositiveBase_eq :
    Ree.InfinityChart.RationalBase.positive (K := K) =
      OriginalAiryReciprocalBase.positive (K := K) := by
  unfold Ree.InfinityChart.RationalBase.positive OriginalAiryReciprocalBase.positive
  congr 1
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro c
    change Polynomial.eval₂ LaurentPolynomial.C (LaurentPolynomial.T 1) (C c) =
      Polynomial.toLaurent (C c)
    rw [Polynomial.eval₂_C, Polynomial.toLaurent_C]
  · change Polynomial.eval₂ LaurentPolynomial.C (LaurentPolynomial.T 1) (X : K[X]) =
      Polynomial.toLaurent (X : K[X])
    rw [Polynomial.eval₂_X, Polynomial.toLaurent_X]

private theorem normalPositive_cartesian (n : ℕ) (a : K) :
    IsPullback (originalAiryLaurentToAffine n a) (originalAiryLaurentCoverMap n a)
      (originalAiryAffineCoverMap n a) (OriginalAiryReciprocalBase.positive (K := K)) := by
  rw [← normalPositiveBase_eq]
  exact originalAiryAffineCover_cartesian n a

def originalAiryNormalGlobalScheme (n : ℕ) (a : K) : Scheme :=
  pushout (originalAiryLaurentToNormalInverse n a) (originalAiryLaurentToAffine n a)

def originalAiryNormalInverseToGlobal (n : ℕ) (a : K) :
    originalAiryNormalInverseScheme n a ⟶ originalAiryNormalGlobalScheme n a := pushout.inl _ _

def originalAiryNormalAffineToGlobal (n : ℕ) (a : K) :
    originalAiryAffineScheme n a ⟶ originalAiryNormalGlobalScheme n a := pushout.inr _ _

instance originalAiryNormalInverseToGlobal_open (n : ℕ) (a : K) :
    IsOpenImmersion (originalAiryNormalInverseToGlobal n a) :=
  (Ladic.binaryGluing_open (originalAiryLaurentToNormalInverse n a) (originalAiryLaurentToAffine n a)).1

instance originalAiryNormalAffineToGlobal_open (n : ℕ) (a : K) :
    IsOpenImmersion (originalAiryNormalAffineToGlobal n a) :=
  (Ladic.binaryGluing_open (originalAiryLaurentToNormalInverse n a) (originalAiryLaurentToAffine n a)).2

private theorem normalGlobal_gluing_condition (n : ℕ) (a : K) :
    originalAiryLaurentToNormalInverse n a ≫
        (originalAiryNormalInverseCoverMap n a ≫ OriginalAiryReciprocalBase.affine) =
      originalAiryLaurentToAffine n a ≫
        (originalAiryAffineCoverMap n a ≫ OriginalAiryReciprocalBase.infinity) := by
  rw [← Category.assoc, (originalAiryNormalInverseCover_cartesian n a).w,
    ← Category.assoc, (normalPositive_cartesian n a).w]
  simp only [Category.assoc]
  exact congrArg (fun f => originalAiryLaurentCoverMap n a ≫ f)
    (pushout.condition (f := OriginalAiryReciprocalBase.negative)
      (g := OriginalAiryReciprocalBase.positive))

def originalAiryNormalGlobalCoverMap (n : ℕ) (a : K) :
    originalAiryNormalGlobalScheme n a ⟶ OriginalAiryReciprocalBase.base (K := K) :=
  pushout.desc (originalAiryNormalInverseCoverMap n a ≫ OriginalAiryReciprocalBase.affine)
    (originalAiryAffineCoverMap n a ≫ OriginalAiryReciprocalBase.infinity)
    (normalGlobal_gluing_condition n a)

private theorem normalInverseToGlobal_cover (n : ℕ) (a : K) :
    originalAiryNormalInverseToGlobal n a ≫ originalAiryNormalGlobalCoverMap n a =
      originalAiryNormalInverseCoverMap n a ≫ OriginalAiryReciprocalBase.affine :=
  pushout.inl_desc _ _ _

private theorem normalAffineToGlobal_cover (n : ℕ) (a : K) :
    originalAiryNormalAffineToGlobal n a ≫ originalAiryNormalGlobalCoverMap n a =
      originalAiryAffineCoverMap n a ≫ OriginalAiryReciprocalBase.infinity :=
  pushout.inr_desc _ _ _

theorem originalAiryNormalGlobalCover_inverse_cartesian (n : ℕ) (a : K) :
    IsPullback (originalAiryNormalInverseToGlobal n a) (originalAiryNormalInverseCoverMap n a)
      (originalAiryNormalGlobalCoverMap n a) (OriginalAiryReciprocalBase.affine (K := K)) :=
  Ladic.binaryGluing_pullback_left
    (originalAiryLaurentToNormalInverse n a) (originalAiryLaurentToAffine n a)
    OriginalAiryReciprocalBase.negative OriginalAiryReciprocalBase.positive
    (originalAiryNormalInverseCoverMap n a) (originalAiryAffineCoverMap n a)
    (originalAiryLaurentCoverMap n a) (originalAiryNormalGlobalCoverMap n a)
    (normalInverseToGlobal_cover n a) (normalAffineToGlobal_cover n a)
    (normalPositive_cartesian n a)

theorem originalAiryNormalGlobalCover_affine_cartesian (n : ℕ) (a : K) :
    IsPullback (originalAiryNormalAffineToGlobal n a) (originalAiryAffineCoverMap n a)
      (originalAiryNormalGlobalCoverMap n a) (OriginalAiryReciprocalBase.infinity (K := K)) :=
  Ladic.binaryGluing_pullback_right
    (originalAiryLaurentToNormalInverse n a) (originalAiryLaurentToAffine n a)
    OriginalAiryReciprocalBase.negative OriginalAiryReciprocalBase.positive
    (originalAiryNormalInverseCoverMap n a) (originalAiryAffineCoverMap n a)
    (originalAiryLaurentCoverMap n a) (originalAiryNormalGlobalCoverMap n a)
    (normalInverseToGlobal_cover n a) (normalAffineToGlobal_cover n a)
    (originalAiryNormalInverseCover_cartesian n a)

instance originalAiryNormalGlobalCoverMap_finite (n : ℕ) (a : K) :
    IsFinite (originalAiryNormalGlobalCoverMap n a) :=
  Ladic.property_of_binary_pullbacks (@IsFinite)
    OriginalAiryReciprocalBase.affine OriginalAiryReciprocalBase.infinity
    OriginalAiryReciprocalBase.covered (originalAiryNormalGlobalCoverMap n a)
    (originalAiryNormalInverseToGlobal n a) (originalAiryNormalAffineToGlobal n a)
    (originalAiryNormalInverseCoverMap n a) (originalAiryAffineCoverMap n a)
    (originalAiryNormalGlobalCover_inverse_cartesian n a) (originalAiryNormalGlobalCover_affine_cartesian n a)
    (originalAiryNormalInverseCoverMap_finite n a) (originalAiryAffineCoverMap_finite n a)

def originalAiryNormalGlobalStructureMap (n : ℕ) (a : K) :
    originalAiryNormalGlobalScheme n a ⟶ Spec (.of K) :=
  originalAiryNormalGlobalCoverMap n a ≫ OriginalAiryReciprocalBase.structureMap

instance originalAiryNormalGlobalStructureMap_proper (n : ℕ) (a : K) :
    IsProper (originalAiryNormalGlobalStructureMap n a) := by
  unfold originalAiryNormalGlobalStructureMap
  infer_instance

theorem originalAiryNormalGlobal_dedekind_charts (n : ℕ) (a : K) :
    IsDedekindDomain (OriginalAiryIntrinsicInverseNormalization n a) ∧
      IsDedekindDomain (OriginalAiryAffineAlgebra n a) := ⟨inferInstance, inferInstance⟩

def originalAiryNormalInverseToMonic (n : ℕ) (a : K) :
    originalAiryNormalInverseScheme n a ⟶ originalAiryInverseScheme n a :=
  Spec.map (CommRingCat.ofHom (originalAiryNormalInverseToMonicHom n a).toRingHom)

private theorem normalInverseToMonic_overlap (n : ℕ) (a : K) :
    originalAiryLaurentToNormalInverse n a ≫ originalAiryNormalInverseToMonic n a =
      originalAiryLaurentToInverse n a := by
  change Spec.map (CommRingCat.ofHom (originalAiryNormalOverlapHom n a)) ≫
      Spec.map (CommRingCat.ofHom (originalAiryNormalInverseToMonicHom n a).toRingHom) =
    Spec.map (CommRingCat.ofHom (originalAiryInverseChartForward n a))
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact originalAiryNormalInverseToMonicHom_overlap n a

def originalAiryNormalGlobalToMonic (n : ℕ) (a : K) :
    originalAiryNormalGlobalScheme n a ⟶ originalAiryGlobalScheme n a :=
  pushout.desc (originalAiryNormalInverseToMonic n a ≫ originalAiryInverseToGlobal n a)
    (originalAiryAffineToGlobal n a) (by
      rw [← Category.assoc, normalInverseToMonic_overlap]
      exact pushout.condition)

theorem originalAiryNormalGlobalToMonic_affine (n : ℕ) (a : K) :
    originalAiryNormalAffineToGlobal n a ≫ originalAiryNormalGlobalToMonic n a =
      originalAiryAffineToGlobal n a :=
  pushout.inr_desc _ _ _

end Suzuki
