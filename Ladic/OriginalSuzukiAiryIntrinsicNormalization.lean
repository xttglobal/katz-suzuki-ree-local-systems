/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.OriginalSuzukiAiryInverseOverlapPushout
import Ladic.OriginalSuzukiAiryAffineChartScheme
import Suzuki.ASOddPolynomial
import Suzuki.WittAlgebraDomain
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Unramified.Field

/-! Normalize the inverse monic order in its own canonical fraction field.
Connectedness is proved from the odd original first AS equation and the
Witt trace obstruction. Separability follows from the principal Laurent
localization and the etale Witt algebra there. -/
noncomputable section
namespace Suzuki
open Polynomial
open scoped TensorProduct
set_option autoImplicit false
variable {K : Type} [Field K] [CharP K 2]

local instance airyIntrinsicLaurentCharP : CharP (LaurentPolynomial K) 2 :=
  charP_of_injective_ringHom (LaurentPolynomial.C : K →+* LaurentPolynomial K).injective 2

private theorem originalAiryLaurent_connected (n : ℕ) (a : K) :
    IsDomain (OriginalAiryLaurentAlgebra n a) := by
  let A := OriginalAiryAffineAlgebra n a
  let B := OriginalAiryLaurentAlgebra n a
  let f := actualAiryParameterPhase n a
  have hodd : Odd ((X ^ e n : K[X]).natDegree) := by
    simpa only [natDegree_X_pow] using e_odd n
  have hirr : Irreducible (asPolynomial
      ((W₂.map (algebraMap K[X] (RatFunc K)) f).coeff 0)) := by
    simpa [f, actualAiryParameterPhase, Q, W₂.map, W₂.add_coeff_zero] using
      rational_odd_degree_AS_irreducible (X ^ e n : K[X]) hodd
  letI : IsDomain (WittAlgebra (W₂.map (algebraMap K[X] (RatFunc K)) f)) :=
    wittAlgebra_isDomain _ hirr
  letI : IsDomain A := wittAlgebra_isDomain_of_baseChange (B := RatFunc K) f
    (IsFractionRing.injective K[X] (RatFunc K))
  letI := originalAiryAffineOverlap_pushout n a
  letI : IsLocalization
      (Algebra.algebraMapSubmonoid A (Submonoid.powers (X : K[X]))) B :=
    (Algebra.isLocalization_iff_isPushout (Submonoid.powers (X : K[X]))
      (LaurentPolynomial K)).mpr inferInstance
  letI : IsLocalization.Away (algebraMap K[X] A X) B := by
    unfold IsLocalization.Away
    rw [← Algebra.algebraMapSubmonoid_powers]
    infer_instance
  exact IsLocalization.Away.isDomain B (fun h =>
    Polynomial.X_ne_zero ((wittAlgebra_base_injective f) (h.trans (map_zero _).symm)))

instance originalAiryInverseMonicAlgebra_domain (n : ℕ) (a : K) :
    IsDomain (OriginalAiryInverseMonicAlgebra n a) := by
  letI : IsDomain (OriginalAiryLaurentAlgebra n a) := originalAiryLaurent_connected n a
  letI := originalAiryInverseLaurentBaseAlgebra (K := K)
  letI : Module K[X] (LaurentPolynomial K) := Algebra.toModule
  letI : SMul K[X] (LaurentPolynomial K) := Algebra.toSMul
  letI : Module.Free K[X] (OriginalAiryInverseMonicAlgebra n a) :=
    (originalAiryInverseMonicAlgebra_free_rank n a).1
  let ψ := (originalAiryInverseLaurentEquiv n a).toRingHom.comp
    (Algebra.TensorProduct.includeRight
      (R := K[X]) (A := LaurentPolynomial K)
      (B := OriginalAiryInverseMonicAlgebra n a)).toRingHom
  have hRL : Function.Injective (algebraMap K[X] (LaurentPolynomial K)) :=
    LaurentPolynomial.invert.injective.comp Polynomial.toLaurent_injective
  have hψ : Function.Injective ψ :=
    (originalAiryInverseLaurentEquiv n a).injective.comp
      (Algebra.TensorProduct.includeRight_injective hRL)
  letI := ψ.domain_nontrivial
  exact hψ.isDomain ψ

private theorem finite_normalization_of_unramified_localization
    (R E B : Type) [CommRing R] [IsDedekindDomain R]
    [CommRing E] [IsDomain E] [Algebra R E]
    [Module.Finite R E] [Module.IsTorsionFree R E]
    [CommRing B] [Algebra E B] [Algebra R B] [IsScalarTower R E B]
    (t : E) (ht : t ≠ 0) [IsLocalization.Away t B]
    [Algebra.FormallyUnramified R B] :
    Module.Finite R (integralClosure R (FractionRing E)) ∧
      IsDedekindDomain (integralClosure R (FractionRing E)) := by
  let F := FractionRing E
  letI : Module.IsTorsionFree R F := Module.IsTorsionFree.trans_faithfulSMul R E F
  let k : B →+* F := IsLocalization.Away.lift t
    (g := algebraMap E F) (isUnit_iff_ne_zero.mpr
      (fun h => ht ((IsFractionRing.injective E F) (h.trans (map_zero _).symm))))
  letI : Algebra B F := k.toAlgebra
  letI : IsScalarTower E B F := IsScalarTower.of_algebraMap_eq fun x =>
    (IsLocalization.Away.lift_eq t _ x).symm
  letI : IsScalarTower R B F := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply R E F, IsScalarTower.algebraMap_apply R E B]
    exact (IsLocalization.Away.lift_eq t _ (algebraMap R E x)).symm
  letI : IsFractionRing B F :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
      (Submonoid.powers t) B F
  letI : Algebra.FormallyUnramified B F :=
    Algebra.FormallyUnramified.of_isLocalization (nonZeroDivisors B)
  letI : Algebra.FormallyUnramified R F :=
    Algebra.FormallyUnramified.comp R B F
  letI : Algebra (FractionRing R) F := FractionRing.liftAlgebra R F
  letI : Algebra.FormallyUnramified (FractionRing R) F :=
    Algebra.FormallyUnramified.of_restrictScalars R (FractionRing R) F
  letI : FiniteDimensional (FractionRing R) F := inferInstance
  letI : Algebra.IsSeparable (FractionRing R) F :=
    Algebra.FormallyUnramified.isSeparable (FractionRing R) F
  exact ⟨IsIntegralClosure.finite (A := R) (K := FractionRing R) (L := F)
      (C := integralClosure R F),
    integralClosure.isDedekindDomain R (FractionRing R) F⟩

abbrev OriginalAiryIntrinsicInverseNormalization (n : ℕ) (a : K) :=
  integralClosure K[X] (FractionRing (OriginalAiryInverseMonicAlgebra n a))

theorem originalAiryIntrinsicInverseNormalization_finite_dedekind (n : ℕ) (a : K) :
    Module.Finite K[X] (OriginalAiryIntrinsicInverseNormalization n a) ∧
      IsDedekindDomain (OriginalAiryIntrinsicInverseNormalization n a) := by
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
  letI : Algebra.IsPushout K[X] E L B :=
    (originalAiryInverseOverlap_pushout n a).symm
  letI : IsLocalization (Algebra.algebraMapSubmonoid E
      (Submonoid.powers (X : K[X]))) B :=
    (Algebra.isLocalization_iff_isPushout (Submonoid.powers (X : K[X])) L).mpr
      inferInstance
  letI : IsLocalization.Away (algebraMap K[X] E X) B := by
    unfold IsLocalization.Away
    rw [← Algebra.algebraMapSubmonoid_powers]
    infer_instance
  letI : Algebra.FormallyUnramified K[X] L :=
    Algebra.FormallyUnramified.of_isLocalization (Submonoid.powers (X : K[X]))
  letI : Algebra.Etale L B := wittAlgebra_etale (OriginalAiryLaurentPhase n a)
  letI : Algebra.FormallyUnramified K[X] B :=
    Algebra.FormallyUnramified.comp K[X] L B
  letI : Module.Free K[X] E := (originalAiryInverseMonicAlgebra_free_rank n a).1
  have ht : algebraMap K[X] E X ≠ 0 := fun h => Polynomial.X_ne_zero
    ((originalAiryInverseMonicBasis n a).algebraMap_injective (h.trans (map_zero _).symm))
  exact finite_normalization_of_unramified_localization K[X] E B _ ht

end Suzuki
