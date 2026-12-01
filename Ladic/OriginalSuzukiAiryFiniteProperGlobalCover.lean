/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.OriginalSuzukiAiryInverseChartScheme
import Ladic.SchemeBinaryPullback
import Ladic.SchemeBinaryDescent

/-! A finite proper global model of the original Airy Witt cover. The inverse
monic chart maps to the negative coordinate chart (inl), and its original
positive Witt chart maps to the positive chart (inr). Both inverse images are
proved cartesian from the coefficient pushouts. The inverse model may be
singular; normalization, semistable reduction and nearby cohomology are
subsequent mathematical requirements. -/
noncomputable section
namespace Suzuki
open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
variable {K : Type} [Field K] [CharP K 2]

private theorem airyPositiveBase_eq :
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

private theorem airyPositive_cartesian (n : ℕ) (a : K) :
    IsPullback (originalAiryLaurentToAffine n a) (originalAiryLaurentCoverMap n a)
      (originalAiryAffineCoverMap n a) (OriginalAiryReciprocalBase.positive (K := K)) := by
  rw [← airyPositiveBase_eq]
  exact originalAiryAffineCover_cartesian n a

def originalAiryGlobalScheme (n : ℕ) (a : K) : Scheme :=
  pushout (originalAiryLaurentToInverse n a) (originalAiryLaurentToAffine n a)

def originalAiryInverseToGlobal (n : ℕ) (a : K) :
    originalAiryInverseScheme n a ⟶ originalAiryGlobalScheme n a := pushout.inl _ _

def originalAiryAffineToGlobal (n : ℕ) (a : K) :
    originalAiryAffineScheme n a ⟶ originalAiryGlobalScheme n a := pushout.inr _ _

instance originalAiryInverseToGlobal_open (n : ℕ) (a : K) :
    IsOpenImmersion (originalAiryInverseToGlobal n a) :=
  (Ladic.binaryGluing_open (originalAiryLaurentToInverse n a) (originalAiryLaurentToAffine n a)).1

instance originalAiryAffineToGlobal_open (n : ℕ) (a : K) :
    IsOpenImmersion (originalAiryAffineToGlobal n a) :=
  (Ladic.binaryGluing_open (originalAiryLaurentToInverse n a) (originalAiryLaurentToAffine n a)).2

private theorem airyGlobal_gluing_condition (n : ℕ) (a : K) :
    originalAiryLaurentToInverse n a ≫
        (originalAiryInverseCoverMap n a ≫ OriginalAiryReciprocalBase.affine) =
      originalAiryLaurentToAffine n a ≫
        (originalAiryAffineCoverMap n a ≫ OriginalAiryReciprocalBase.infinity) := by
  rw [← Category.assoc, (originalAiryInverseCover_cartesian n a).w,
    ← Category.assoc, (airyPositive_cartesian n a).w]
  simp only [Category.assoc]
  exact congrArg (fun f => originalAiryLaurentCoverMap n a ≫ f)
    (pushout.condition (f := OriginalAiryReciprocalBase.negative)
      (g := OriginalAiryReciprocalBase.positive))

def originalAiryGlobalCoverMap (n : ℕ) (a : K) :
    originalAiryGlobalScheme n a ⟶ OriginalAiryReciprocalBase.base (K := K) :=
  pushout.desc (originalAiryInverseCoverMap n a ≫ OriginalAiryReciprocalBase.affine)
    (originalAiryAffineCoverMap n a ≫ OriginalAiryReciprocalBase.infinity)
    (airyGlobal_gluing_condition n a)

private theorem airyInverseToGlobal_cover (n : ℕ) (a : K) :
    originalAiryInverseToGlobal n a ≫ originalAiryGlobalCoverMap n a =
      originalAiryInverseCoverMap n a ≫ OriginalAiryReciprocalBase.affine :=
  pushout.inl_desc _ _ _

private theorem airyAffineToGlobal_cover (n : ℕ) (a : K) :
    originalAiryAffineToGlobal n a ≫ originalAiryGlobalCoverMap n a =
      originalAiryAffineCoverMap n a ≫ OriginalAiryReciprocalBase.infinity :=
  pushout.inr_desc _ _ _

theorem originalAiryGlobalCover_inverse_cartesian (n : ℕ) (a : K) :
    IsPullback (originalAiryInverseToGlobal n a) (originalAiryInverseCoverMap n a)
      (originalAiryGlobalCoverMap n a) (OriginalAiryReciprocalBase.affine (K := K)) :=
  Ladic.binaryGluing_pullback_left
    (originalAiryLaurentToInverse n a) (originalAiryLaurentToAffine n a)
    OriginalAiryReciprocalBase.negative OriginalAiryReciprocalBase.positive
    (originalAiryInverseCoverMap n a) (originalAiryAffineCoverMap n a)
    (originalAiryLaurentCoverMap n a) (originalAiryGlobalCoverMap n a)
    (airyInverseToGlobal_cover n a) (airyAffineToGlobal_cover n a)
    (airyPositive_cartesian n a)

theorem originalAiryGlobalCover_affine_cartesian (n : ℕ) (a : K) :
    IsPullback (originalAiryAffineToGlobal n a) (originalAiryAffineCoverMap n a)
      (originalAiryGlobalCoverMap n a) (OriginalAiryReciprocalBase.infinity (K := K)) :=
  Ladic.binaryGluing_pullback_right
    (originalAiryLaurentToInverse n a) (originalAiryLaurentToAffine n a)
    OriginalAiryReciprocalBase.negative OriginalAiryReciprocalBase.positive
    (originalAiryInverseCoverMap n a) (originalAiryAffineCoverMap n a)
    (originalAiryLaurentCoverMap n a) (originalAiryGlobalCoverMap n a)
    (airyInverseToGlobal_cover n a) (airyAffineToGlobal_cover n a)
    (originalAiryInverseCover_cartesian n a)

instance originalAiryGlobalCoverMap_finite (n : ℕ) (a : K) :
    IsFinite (originalAiryGlobalCoverMap n a) :=
  Ladic.property_of_binary_pullbacks (@IsFinite)
    OriginalAiryReciprocalBase.affine OriginalAiryReciprocalBase.infinity
    OriginalAiryReciprocalBase.covered (originalAiryGlobalCoverMap n a)
    (originalAiryInverseToGlobal n a) (originalAiryAffineToGlobal n a)
    (originalAiryInverseCoverMap n a) (originalAiryAffineCoverMap n a)
    (originalAiryGlobalCover_inverse_cartesian n a) (originalAiryGlobalCover_affine_cartesian n a)
    (originalAiryInverseCoverMap_finite n a) (originalAiryAffineCoverMap_finite n a)

def originalAiryGlobalStructureMap (n : ℕ) (a : K) :
    originalAiryGlobalScheme n a ⟶ Spec (.of K) :=
  originalAiryGlobalCoverMap n a ≫ OriginalAiryReciprocalBase.structureMap

instance originalAiryGlobalStructureMap_proper (n : ℕ) (a : K) :
    IsProper (originalAiryGlobalStructureMap n a) := by
  unfold originalAiryGlobalStructureMap
  infer_instance

end Suzuki
