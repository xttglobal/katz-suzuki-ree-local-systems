/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.OriginalSuzukiAiryIntrinsicNormalization
import Ladic.IntegralClosureLocalization
import Mathlib.RingTheory.Unramified.Dedekind

/-! The canonical inverse normalization restricts to the same original
Laurent Witt algebra. This supplies the normal chart for the global finite
proper cover; neither a new covering algebra nor a nearby comparison is
substituted. -/
noncomputable section
namespace Suzuki
open Polynomial
set_option autoImplicit false
variable {K : Type} [Field K] [CharP K 2]

local instance airyNormalizedLaurentCharP : CharP (LaurentPolynomial K) 2 :=
  charP_of_injective_ringHom (LaurentPolynomial.C : K →+* LaurentPolynomial K).injective 2

private theorem inverseBase_nonzero (n : ℕ) (a : K) :
    algebraMap K[X] (OriginalAiryInverseMonicAlgebra n a) X ≠ 0 := fun h =>
  Polynomial.X_ne_zero ((originalAiryInverseMonicBasis n a).algebraMap_injective
    (h.trans (map_zero _).symm))

instance originalAiryInverseLaurent_localization (n : ℕ) (a : K) :
    IsLocalization.Away (algebraMap K[X] (OriginalAiryInverseMonicAlgebra n a) X)
      (OriginalAiryLaurentAlgebra n a) := by
  let E := OriginalAiryInverseMonicAlgebra n a
  let L := LaurentPolynomial K
  let B := OriginalAiryLaurentAlgebra n a
  letI := originalAiryInverseLaurentBaseAlgebra (K := K)
  letI : Module K[X] L := Algebra.toModule
  letI : SMul K[X] L := Algebra.toSMul
  letI : Algebra K[X] B :=
    ((algebraMap L B).comp (algebraMap K[X] L)).toAlgebra
  letI : Module K[X] B := Algebra.toModule
  letI : SMul K[X] B := Algebra.toSMul
  letI : SMul L B := Algebra.toSMul
  letI : SMul E B := Algebra.toSMul
  letI : IsScalarTower K[X] L B := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower K[X] E B := IsScalarTower.of_algebraMap_eq fun p => by
    change originalAiryInverseOverlapCoefficient n a p =
      originalAiryInverseChartForward n a
        (AdjoinRoot.of (originalAiryInverseSecondPolynomial n a)
          (AdjoinRoot.of (originalAiryInverseFirstPolynomial n) p))
    simp only [originalAiryInverseChartForward, AdjoinRoot.algebraMap_eq,
      AdjoinRoot.lift_of, originalAiryInverseFirstForward]
  letI : IsLocalization.Away (X : K[X]) L := originalAiryInverseLaurentBase_localization
  letI : Algebra.IsPushout K[X] E L B := (originalAiryInverseOverlap_pushout n a).symm
  letI : IsLocalization (Algebra.algebraMapSubmonoid E
      (Submonoid.powers (X : K[X]))) B :=
    (Algebra.isLocalization_iff_isPushout (Submonoid.powers (X : K[X])) L).mpr
      inferInstance
  unfold IsLocalization.Away
  rw [← Algebra.algebraMapSubmonoid_powers]
  infer_instance

instance originalAiryLaurentAlgebra_domain (n : ℕ) (a : K) :
    IsDomain (OriginalAiryLaurentAlgebra n a) :=
  IsLocalization.Away.isDomain _ (inverseBase_nonzero n a)

instance originalAiryAffineAlgebra_dedekind (n : ℕ) (a : K) :
    IsDedekindDomain (OriginalAiryAffineAlgebra n a) := by
  letI : IsDomain (WittAlgebra
      (W₂.map (algebraMap K[X] (LaurentPolynomial K)) (actualAiryParameterPhase n a))) := by
    have hm : algebraMap K[X] (LaurentPolynomial K) = Polynomial.toLaurent :=
      RingHom.ext (fun p => LaurentPolynomial.algebraMap_eq_toLaurent p)
    rw [hm]
    exact originalAiryLaurentAlgebra_domain n a
  letI : IsDomain (OriginalAiryAffineAlgebra n a) :=
    (wittBaseChangeHom_injective (actualAiryParameterPhase n a)
      Polynomial.toLaurent_injective).isDomain (originalAiryAffineOverlapHom n a).toRingHom
  exact isDedekindDomain.of_formallyUnramified K[X] (OriginalAiryAffineAlgebra n a)

private theorem inverseBase_fractionUnit (n : ℕ) (a : K) :
    IsUnit (algebraMap (OriginalAiryInverseMonicAlgebra n a)
      (FractionRing (OriginalAiryInverseMonicAlgebra n a))
      (algebraMap K[X] (OriginalAiryInverseMonicAlgebra n a) X)) :=
  isUnit_iff_ne_zero.mpr fun h => inverseBase_nonzero n a
    ((IsFractionRing.injective (OriginalAiryInverseMonicAlgebra n a) _)
      (h.trans (map_zero _).symm))

def originalAiryLaurentFractionHom (n : ℕ) (a : K) :
    OriginalAiryLaurentAlgebra n a →+* FractionRing (OriginalAiryInverseMonicAlgebra n a) :=
  IsLocalization.Away.lift (algebraMap K[X] (OriginalAiryInverseMonicAlgebra n a) X)
    (g := algebraMap (OriginalAiryInverseMonicAlgebra n a) _)
    (inverseBase_fractionUnit n a)

instance originalAiryLaurentFractionAlgebra (n : ℕ) (a : K) :
    Algebra (OriginalAiryLaurentAlgebra n a) (FractionRing (OriginalAiryInverseMonicAlgebra n a)) :=
  (originalAiryLaurentFractionHom n a).toAlgebra

instance originalAiryInverseLaurentFractionTower (n : ℕ) (a : K) :
    IsScalarTower (OriginalAiryInverseMonicAlgebra n a) (OriginalAiryLaurentAlgebra n a)
      (FractionRing (OriginalAiryInverseMonicAlgebra n a)) :=
  IsScalarTower.of_algebraMap_eq fun x =>
    (IsLocalization.Away.lift_eq _ (inverseBase_fractionUnit n a) x).symm

instance originalAiryLaurentFractionRing (n : ℕ) (a : K) :
    IsFractionRing (OriginalAiryLaurentAlgebra n a)
      (FractionRing (OriginalAiryInverseMonicAlgebra n a)) :=
  IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
    (Submonoid.powers (algebraMap K[X] (OriginalAiryInverseMonicAlgebra n a) X)) _ _

theorem originalAiryIntrinsicNormalization_overlap (n : ℕ) (a : K) :
    ∃ φ : OriginalAiryIntrinsicInverseNormalization n a →+* OriginalAiryLaurentAlgebra n a,
      φ.comp (algebraMap K[X] (OriginalAiryIntrinsicInverseNormalization n a)) =
        originalAiryInverseOverlapCoefficient n a ∧
      (∀ x, originalAiryLaurentFractionHom n a (φ x) = (x : FractionRing
        (OriginalAiryInverseMonicAlgebra n a))) ∧
      (letI := φ.toAlgebra
       IsLocalization.Away
         (algebraMap K[X] (OriginalAiryIntrinsicInverseNormalization n a) X)
         (OriginalAiryLaurentAlgebra n a)) := by
  let E := OriginalAiryInverseMonicAlgebra n a
  let L := LaurentPolynomial K
  let B := OriginalAiryLaurentAlgebra n a
  let F := FractionRing E
  let N := OriginalAiryIntrinsicInverseNormalization n a
  letI := originalAiryInverseLaurentBaseAlgebra (K := K)
  letI : Module K[X] L := Algebra.toModule
  letI : SMul K[X] L := Algebra.toSMul
  letI : Algebra K[X] B := ((algebraMap L B).comp (algebraMap K[X] L)).toAlgebra
  letI : Module K[X] B := Algebra.toModule
  letI : SMul K[X] B := Algebra.toSMul
  letI : SMul L B := Algebra.toSMul
  letI : SMul E B := Algebra.toSMul
  letI : IsScalarTower K[X] L B := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower K[X] E B := IsScalarTower.of_algebraMap_eq fun p => by
    change originalAiryInverseOverlapCoefficient n a p =
      originalAiryInverseChartForward n a
        (AdjoinRoot.of (originalAiryInverseSecondPolynomial n a)
          (AdjoinRoot.of (originalAiryInverseFirstPolynomial n) p))
    simp only [originalAiryInverseChartForward, AdjoinRoot.algebraMap_eq,
      AdjoinRoot.lift_of, originalAiryInverseFirstForward]
  letI : Algebra L F := ((algebraMap B F).comp (algebraMap L B)).toAlgebra
  letI : IsScalarTower L B F := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower K[X] B F := IsScalarTower.of_algebraMap_eq fun p => by
    rw [IsScalarTower.algebraMap_apply K[X] E F,
      IsScalarTower.algebraMap_apply K[X] E B]
    exact IsScalarTower.algebraMap_apply E B F (algebraMap K[X] E p)
  letI : IsScalarTower K[X] L F := IsScalarTower.of_algebraMap_eq fun p => by
    rw [IsScalarTower.algebraMap_apply K[X] B F,
      IsScalarTower.algebraMap_apply K[X] L B]
    rfl
  letI : IsLocalization.Away (X : K[X]) L := originalAiryInverseLaurentBase_localization
  letI : IsDedekindDomain L := IsLocalization.isDedekindDomain K[X]
    (powers_le_nonZeroDivisors_of_noZeroDivisors Polynomial.X_ne_zero) L
  letI : Algebra.Etale L B := wittAlgebra_etale (OriginalAiryLaurentPhase n a)
  letI : IsDedekindDomain B := isDedekindDomain.of_formallyUnramified L B
  letI : IsIntegralClosure B L F := IsIntegralClosure.of_isIntegrallyClosed B L F
  let φ : N →+* B := {
    toFun := fun x => IsIntegralClosure.mk' (R := L) B (x : F)
      (IsIntegral.tower_top (A := L) x.property)
    map_zero' := IsIntegralClosure.mk'_zero (R := L) B
      (IsIntegral.tower_top (A := L) (0 : N).property)
    map_one' := IsIntegralClosure.mk'_one (R := L) B
      (IsIntegral.tower_top (A := L) (1 : N).property)
    map_add' := fun x y => IsIntegralClosure.mk'_add (R := L) B (x : F) (y : F)
      (IsIntegral.tower_top (A := L) x.property)
      (IsIntegral.tower_top (A := L) y.property)
    map_mul' := fun x y => IsIntegralClosure.mk'_mul (R := L) B (x : F) (y : F)
      (IsIntegral.tower_top (A := L) x.property)
      (IsIntegral.tower_top (A := L) y.property) }
  have hφ (x : N) : algebraMap B F (φ x) = (x : F) :=
    IsIntegralClosure.algebraMap_mk' (R := L) B (x : F)
      (IsIntegral.tower_top (A := L) x.property)
  have hbase : φ.comp (algebraMap K[X] N) = algebraMap K[X] B := by
    apply RingHom.ext
    intro p
    apply IsFractionRing.injective B F
    change algebraMap B F (φ (algebraMap K[X] N p)) =
      algebraMap B F (algebraMap K[X] B p)
    rw [hφ, ← IsScalarTower.algebraMap_apply K[X] B F]
    rfl
  letI : Algebra N B := φ.toAlgebra
  letI : IsScalarTower K[X] N B := IsScalarTower.of_algebraMap_eq' hbase.symm
  letI : IsScalarTower N B F := IsScalarTower.of_algebraMap_eq fun x => (hφ x).symm
  letI : IsLocalization (Algebra.algebraMapSubmonoid N (Submonoid.powers (X : K[X]))) B :=
    Ladic.integralClosure_localization K[X] L N B F (Submonoid.powers (X : K[X]))
  refine ⟨φ, hbase, hφ, ?_⟩
  unfold IsLocalization.Away
  rw [← Algebra.algebraMapSubmonoid_powers]
  infer_instance

end Suzuki
