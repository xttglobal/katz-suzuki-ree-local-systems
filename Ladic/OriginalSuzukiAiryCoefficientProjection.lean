/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.OriginalSuzukiAiryFiniteFlatCoefficientFamily
import Ladic.OriginalSuzukiAiryFiniteFreeCoefficientCharts
import Ladic.NativePolynomialCoefficientPushout

/-! The original rank-four projection over an arbitrary coefficient
algebra, with the polynomial tensor charts mapped into the coefficient
family. All chart comparisons are pullback pasting in Scheme; no module
normalization or section factory is involved. -/
noncomputable section
namespace Ladic
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

section Projection
variable {X Y S T : Scheme} (q : X ⟶ Y) (s : Y ⟶ S) (b : T ⟶ S)

def finiteProjectionCoefficientMap : pullback (q ≫ s) b ⟶ pullback s b :=
  pullback.lift (pullback.fst _ _ ≫ q) (pullback.snd _ _) (by
    simpa only [Category.assoc] using pullback.condition (f := q ≫ s) (g := b))

theorem finiteProjectionCoefficientMap_cartesian :
    IsPullback (pullback.fst (q ≫ s) b) (finiteProjectionCoefficientMap q s b)
      q (pullback.fst s b) := by
  apply IsPullback.of_bot _ (pullback.lift_fst _ _ _).symm
    (IsPullback.of_hasPullback s b)
  simpa only [finiteProjectionCoefficientMap, pullback.lift_snd] using
    IsPullback.of_hasPullback (q ≫ s) b
end Projection

section Chart
variable {X Y S T A U A' U' : Scheme}
  (q : X ⟶ Y) (s : Y ⟶ S) (b : T ⟶ S)
  (j : A ⟶ X) (p : A ⟶ U) (i : U ⟶ Y)
  (r : U' ⟶ U) (d : U' ⟶ T) (a : A' ⟶ A) (p' : A' ⟶ U')
  (H : IsPullback j p q i) (HU : IsPullback r d (i ≫ s) b)
  (HA : IsPullback a p' p r)

include H HU HA in
private theorem chartTotal_cartesian :
    IsPullback a (p' ≫ d) (j ≫ q ≫ s) b := by
  have h := HA.paste_vert HU
  have hw : p ≫ (i ≫ s) = j ≫ q ≫ s := by
    simpa only [Category.assoc] using congrArg (fun f => f ≫ s) H.w.symm
  rw [hw] at h
  exact h

def finiteProjectionCoefficientBaseChart : U' ⟶ pullback s b :=
  pullback.lift (r ≫ i) d (by
    exact (Category.assoc r i s).trans HU.w)

include H in
def finiteProjectionCoefficientSourceChart : A' ⟶ pullback (q ≫ s) b :=
  pullback.lift (a ≫ j) (p' ≫ d) (by
    have hw : j ≫ q ≫ s = p ≫ i ≫ s := by
      simpa only [Category.assoc] using congrArg (fun f => f ≫ s) H.w
    calc
      (a ≫ j) ≫ (q ≫ s) = a ≫ p ≫ i ≫ s := by rw [Category.assoc, hw]
      _ = (p' ≫ r) ≫ i ≫ s := by rw [← Category.assoc a p, HA.w]
      _ = (p' ≫ d) ≫ b := by rw [Category.assoc, Category.assoc, HU.w, ← Category.assoc])

include H HU HA in
theorem finiteProjectionCoefficientSourceChart_cartesian :
    IsPullback a (finiteProjectionCoefficientSourceChart q s b j p i r d a p' H HU HA)
      j (pullback.fst (q ≫ s) b) := by
  apply IsPullback.of_bot _ (pullback.lift_fst _ _ _).symm
    (IsPullback.of_hasPullback (q ≫ s) b)
  simpa only [finiteProjectionCoefficientSourceChart, pullback.lift_snd,
    Category.assoc] using chartTotal_cartesian q s b j p i r d a p' H HU HA

include HU in
theorem finiteProjectionCoefficientBaseChart_cartesian :
    IsPullback r (finiteProjectionCoefficientBaseChart s b i r d HU)
      i (pullback.fst s b) := by
  apply IsPullback.of_bot _ (pullback.lift_fst _ _ _).symm
    (IsPullback.of_hasPullback s b)
  simpa only [finiteProjectionCoefficientBaseChart, pullback.lift_snd] using HU

include H HU HA in
theorem finiteProjectionCoefficientChart_comm :
    finiteProjectionCoefficientSourceChart q s b j p i r d a p' H HU HA ≫
        finiteProjectionCoefficientMap q s b =
      p' ≫ finiteProjectionCoefficientBaseChart s b i r d HU := by
  apply pullback.hom_ext
  · simp only [finiteProjectionCoefficientSourceChart, finiteProjectionCoefficientMap,
      finiteProjectionCoefficientBaseChart, Category.assoc, pullback.lift_fst,
      pullback.lift_fst_assoc]
    calc
      a ≫ j ≫ q = a ≫ p ≫ i := congrArg (fun z => a ≫ z) H.w
      _ = (a ≫ p) ≫ i := (Category.assoc a p i).symm
      _ = (p' ≫ r) ≫ i := congrArg (fun z => z ≫ i) HA.w
      _ = p' ≫ r ≫ i := Category.assoc p' r i
  · simp only [finiteProjectionCoefficientSourceChart, finiteProjectionCoefficientMap,
      finiteProjectionCoefficientBaseChart, Category.assoc, pullback.lift_snd]

include H HU HA in
theorem finiteProjectionCoefficientChart_cartesian :
    IsPullback
      (finiteProjectionCoefficientSourceChart q s b j p i r d a p' H HU HA) p'
      (finiteProjectionCoefficientMap q s b)
      (finiteProjectionCoefficientBaseChart s b i r d HU) := by
  have Hleft := finiteProjectionCoefficientSourceChart_cartesian
    q s b j p i r d a p' H HU HA
  have Hright := finiteProjectionCoefficientBaseChart_cartesian s b i r d HU
  have Htotal := Hleft.paste_horiz H.flip
  have Htotal' : IsPullback (p' ≫ r)
      (finiteProjectionCoefficientSourceChart q s b j p i r d a p' H HU HA)
      i (finiteProjectionCoefficientMap q s b ≫ pullback.fst s b) := by
    rw [finiteProjectionCoefficientMap, pullback.lift_fst, ← HA.w]
    exact Htotal
  exact (Htotal'.of_right
    (finiteProjectionCoefficientChart_comm q s b j p i r d a p' H HU HA).symm
    Hright).flip
end Chart
end Ladic

namespace Suzuki
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Ladic Polynomial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {K B : Type} [Field K] [CharP K 2] [CommRing B] [Algebra K B]
local instance : Algebra K[X] B[X] :=
  (Polynomial.mapRingHom (algebraMap K B)).toAlgebra

abbrev OriginalAiryCoefficientReciprocalBase :=
  pullback (OriginalAiryReciprocalBase.structureMap (K := K))
    (Spec.map (CommRingCat.ofHom (algebraMap K B)))

def originalAiryCoefficientProjection (n : ℕ) (a : K) :
    originalAiryNormalCoefficientFamily n a B ⟶
      OriginalAiryCoefficientReciprocalBase (K := K) (B := B) :=
  finiteProjectionCoefficientMap (originalAiryNormalGlobalCoverMap n a)
    OriginalAiryReciprocalBase.structureMap
    (Spec.map (CommRingCat.ofHom (algebraMap K B)))

theorem originalAiryCoefficientProjection_cartesian (n : ℕ) (a : K) :
    IsPullback
      (pullback.fst (originalAiryNormalGlobalStructureMap n a)
        (Spec.map (CommRingCat.ofHom (algebraMap K B))))
      (originalAiryCoefficientProjection (B := B) n a)
      (originalAiryNormalGlobalCoverMap n a)
      (pullback.fst OriginalAiryReciprocalBase.structureMap
        (Spec.map (CommRingCat.ofHom (algebraMap K B)))) :=
  finiteProjectionCoefficientMap_cartesian _ _ _

instance originalAiryCoefficientProjection_finite (n : ℕ) (a : K) :
    IsFinite (originalAiryCoefficientProjection (B := B) n a) :=
  MorphismProperty.of_isPullback (P := @IsFinite)
    (originalAiryCoefficientProjection_cartesian n a) inferInstance

instance originalAiryCoefficientProjection_flat (n : ℕ) (a : K) :
    Flat (originalAiryCoefficientProjection (B := B) n a) :=
  MorphismProperty.of_isPullback (P := @Flat)
    (originalAiryCoefficientProjection_cartesian n a) inferInstance

private theorem coefficientPolynomialChart_cartesian
    (i : Spec (.of K[X]) ⟶ OriginalAiryReciprocalBase.base (K := K))
    (hi : i ≫ OriginalAiryReciprocalBase.structureMap =
      Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* K[X]))) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap K B))))
      (Spec.map (CommRingCat.ofHom (Polynomial.C : B →+* B[X])))
      (i ≫ OriginalAiryReciprocalBase.structureMap)
      (Spec.map (CommRingCat.ofHom (algebraMap K B))) := by
  rw [hi]
  exact (isPullback_SpecMap_of_isPushout _ _ _ _
    (nativePolynomialCoefficient_isPushout (algebraMap K B))).flip

/-- Both polynomial charts of the coefficient reciprocal base are the
spectra of B[X]. -/
def originalAiryCoefficientInverseBaseChart : Spec (.of B[X]) ⟶
    OriginalAiryCoefficientReciprocalBase (K := K) (B := B) :=
  finiteProjectionCoefficientBaseChart OriginalAiryReciprocalBase.structureMap
    (Spec.map (CommRingCat.ofHom (algebraMap K B))) OriginalAiryReciprocalBase.affine
    (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap K B))))
    (Spec.map (CommRingCat.ofHom (Polynomial.C : B →+* B[X])))
    (coefficientPolynomialChart_cartesian OriginalAiryReciprocalBase.affine
      OriginalAiryReciprocalBase.affine_structure)

def originalAiryCoefficientPositiveBaseChart : Spec (.of B[X]) ⟶
    OriginalAiryCoefficientReciprocalBase (K := K) (B := B) :=
  finiteProjectionCoefficientBaseChart OriginalAiryReciprocalBase.structureMap
    (Spec.map (CommRingCat.ofHom (algebraMap K B))) OriginalAiryReciprocalBase.infinity
    (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap K B))))
    (Spec.map (CommRingCat.ofHom (Polynomial.C : B →+* B[X])))
    (coefficientPolynomialChart_cartesian OriginalAiryReciprocalBase.infinity
      OriginalAiryReciprocalBase.infinity_structure)

/-- The tensor chart maps into the original coefficient family. -/
def originalAiryInverseCoefficientChartInclusion (n : ℕ) (a : K) :
    Spec (.of (OriginalAiryInverseCoefficientChartAlgebra (B := B) n a)) ⟶ originalAiryNormalCoefficientFamily n a B :=
  finiteProjectionCoefficientSourceChart (originalAiryNormalGlobalCoverMap n a) OriginalAiryReciprocalBase.structureMap
    (Spec.map (CommRingCat.ofHom (algebraMap K B)))
    (originalAiryNormalInverseToGlobal n a) (originalAiryNormalInverseCoverMap n a) OriginalAiryReciprocalBase.affine
    (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap K B))))
    (Spec.map (CommRingCat.ofHom (Polynomial.C : B →+* B[X])))
    (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight (R := K[X]) (A := B[X]) (B := OriginalAiryIntrinsicInverseNormalization n a)).toRingHom))
    (Spec.map (CommRingCat.ofHom (algebraMap B[X] (OriginalAiryInverseCoefficientChartAlgebra (B := B) n a))))
    (originalAiryNormalGlobalCover_inverse_cartesian n a)
    (coefficientPolynomialChart_cartesian OriginalAiryReciprocalBase.affine
      OriginalAiryReciprocalBase.affine_structure)
    (originalAiryInverseCoefficientChart_cartesian n a)

theorem originalAiryCoefficientProjection_inverse_cartesian (n : ℕ) (a : K) :
    IsPullback (originalAiryInverseCoefficientChartInclusion (B := B) n a)
      (Spec.map (CommRingCat.ofHom (algebraMap B[X] (OriginalAiryInverseCoefficientChartAlgebra (B := B) n a))))
      (originalAiryCoefficientProjection (B := B) n a)
      (originalAiryCoefficientInverseBaseChart (K := K) (B := B)) :=
  finiteProjectionCoefficientChart_cartesian (originalAiryNormalGlobalCoverMap n a) OriginalAiryReciprocalBase.structureMap
    (Spec.map (CommRingCat.ofHom (algebraMap K B)))
    (originalAiryNormalInverseToGlobal n a) (originalAiryNormalInverseCoverMap n a) OriginalAiryReciprocalBase.affine
    (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap K B))))
    (Spec.map (CommRingCat.ofHom (Polynomial.C : B →+* B[X])))
    (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight (R := K[X]) (A := B[X]) (B := OriginalAiryIntrinsicInverseNormalization n a)).toRingHom))
    (Spec.map (CommRingCat.ofHom (algebraMap B[X] (OriginalAiryInverseCoefficientChartAlgebra (B := B) n a))))
    (originalAiryNormalGlobalCover_inverse_cartesian n a)
    (coefficientPolynomialChart_cartesian OriginalAiryReciprocalBase.affine
      OriginalAiryReciprocalBase.affine_structure)
    (originalAiryInverseCoefficientChart_cartesian n a)

/-- The tensor chart maps into the original coefficient family. -/
def originalAiryPositiveCoefficientChartInclusion (n : ℕ) (a : K) :
    Spec (.of (OriginalAiryPositiveCoefficientChartAlgebra (B := B) n a)) ⟶ originalAiryNormalCoefficientFamily n a B :=
  finiteProjectionCoefficientSourceChart (originalAiryNormalGlobalCoverMap n a) OriginalAiryReciprocalBase.structureMap
    (Spec.map (CommRingCat.ofHom (algebraMap K B)))
    (originalAiryNormalAffineToGlobal n a) (originalAiryAffineCoverMap n a) OriginalAiryReciprocalBase.infinity
    (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap K B))))
    (Spec.map (CommRingCat.ofHom (Polynomial.C : B →+* B[X])))
    (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight (R := K[X]) (A := B[X]) (B := OriginalAiryAffineAlgebra n a)).toRingHom))
    (Spec.map (CommRingCat.ofHom (algebraMap B[X] (OriginalAiryPositiveCoefficientChartAlgebra (B := B) n a))))
    (originalAiryNormalGlobalCover_affine_cartesian n a)
    (coefficientPolynomialChart_cartesian OriginalAiryReciprocalBase.infinity
      OriginalAiryReciprocalBase.infinity_structure)
    (originalAiryPositiveCoefficientChart_cartesian n a)

theorem originalAiryCoefficientProjection_positive_cartesian (n : ℕ) (a : K) :
    IsPullback (originalAiryPositiveCoefficientChartInclusion (B := B) n a)
      (Spec.map (CommRingCat.ofHom (algebraMap B[X] (OriginalAiryPositiveCoefficientChartAlgebra (B := B) n a))))
      (originalAiryCoefficientProjection (B := B) n a)
      (originalAiryCoefficientPositiveBaseChart (K := K) (B := B)) :=
  finiteProjectionCoefficientChart_cartesian (originalAiryNormalGlobalCoverMap n a) OriginalAiryReciprocalBase.structureMap
    (Spec.map (CommRingCat.ofHom (algebraMap K B)))
    (originalAiryNormalAffineToGlobal n a) (originalAiryAffineCoverMap n a) OriginalAiryReciprocalBase.infinity
    (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap K B))))
    (Spec.map (CommRingCat.ofHom (Polynomial.C : B →+* B[X])))
    (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight (R := K[X]) (A := B[X]) (B := OriginalAiryAffineAlgebra n a)).toRingHom))
    (Spec.map (CommRingCat.ofHom (algebraMap B[X] (OriginalAiryPositiveCoefficientChartAlgebra (B := B) n a))))
    (originalAiryNormalGlobalCover_affine_cartesian n a)
    (coefficientPolynomialChart_cartesian OriginalAiryReciprocalBase.infinity
      OriginalAiryReciprocalBase.infinity_structure)
    (originalAiryPositiveCoefficientChart_cartesian n a)

end Suzuki
