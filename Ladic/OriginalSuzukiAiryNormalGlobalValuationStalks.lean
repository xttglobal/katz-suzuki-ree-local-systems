/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.OriginalSuzukiAiryNormalFiniteProperGlobalCover
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Valuation.ValuationRing

/-! Local rings of the same original normalized finite proper Witt cover.
The two Dedekind affine charts give normal regular valuation stalks. No
geometric regularity over an imperfect field or nearby comparison is
inferred from these local properties. -/
noncomputable section
namespace Suzuki
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false

private def affineOpenStalkEquiv (R : CommRingCat) {X : Scheme}
    (f : Spec R ⟶ X) [IsOpenImmersion f] (p : PrimeSpectrum R) :
    X.presheaf.stalk (f p) ≃+* Localization.AtPrime p.asIdeal :=
  ((asIso (f.stalkMap p)) ≪≫ Spec.stalkIso R p).commRingCatIsoToRingEquiv

private theorem affineOpenStalk_domain (R : CommRingCat) [IsDedekindDomain R]
    {X : Scheme} (f : Spec R ⟶ X) [IsOpenImmersion f] (p : PrimeSpectrum R) :
    IsDomain (X.presheaf.stalk (f p)) :=
  (affineOpenStalkEquiv R f p).toMulEquiv.isDomain
    (Localization.AtPrime p.asIdeal)

private theorem affineOpenStalk_normal_regular (R : CommRingCat) [IsDedekindDomain R]
    {X : Scheme} (f : Spec R ⟶ X) [IsOpenImmersion f] (p : PrimeSpectrum R) :
    IsIntegrallyClosed (X.presheaf.stalk (f p)) ∧
      IsRegularLocalRing (X.presheaf.stalk (f p)) :=
  ⟨IsIntegrallyClosed.of_equiv (affineOpenStalkEquiv R f p).symm,
    IsRegularLocalRing.of_ringEquiv (affineOpenStalkEquiv R f p).symm⟩

private theorem affineOpenStalk_valuation (R : CommRingCat) [IsDedekindDomain R]
    {X : Scheme} (f : Spec R ⟶ X) [IsOpenImmersion f] (p : PrimeSpectrum R)
    [IsDomain (X.presheaf.stalk (f p))] :
    ValuationRing (X.presheaf.stalk (f p)) := by
  let e := affineOpenStalkEquiv R f p
  letI : ValuationRing (Localization.AtPrime p.asIdeal) := by
    by_cases hp : p.asIdeal = ⊥
    · letI : Field (Localization.AtPrime p.asIdeal) := IsField.toField <| by
        simp [IsLocalRing.isField_iff_maximalIdeal_eq,
          ← Localization.AtPrime.map_eq_maximalIdeal, hp]
      infer_instance
    · letI := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain
        R hp (Localization.AtPrime p.asIdeal)
      infer_instance
  exact Function.Surjective.valuationRing e.symm.toRingHom e.symm.surjective

variable {K : Type} [Field K] [CharP K 2]

instance originalAiryNormalGlobal_stalk_domain (n : ℕ) (a : K)
    (x : originalAiryNormalGlobalScheme n a) :
    IsDomain ((originalAiryNormalGlobalScheme n a).presheaf.stalk x) := by
  letI : IsOpenImmersion (originalAiryNormalInverseToGlobal n a) :=
    originalAiryNormalInverseToGlobal_open n a
  letI : IsOpenImmersion (originalAiryNormalAffineToGlobal n a) :=
    originalAiryNormalAffineToGlobal_open n a
  obtain (⟨p, hp⟩ | ⟨p, hp⟩) := Ladic.binaryGluing_jointly_surjective
    (originalAiryLaurentToNormalInverse n a) (originalAiryLaurentToAffine n a) x
  · subst x
    exact @affineOpenStalk_domain (.of (OriginalAiryIntrinsicInverseNormalization n a))
      (inferInstance : IsDedekindDomain (OriginalAiryIntrinsicInverseNormalization n a))
      (originalAiryNormalGlobalScheme n a) (originalAiryNormalInverseToGlobal n a)
      (originalAiryNormalInverseToGlobal_open n a) p
  · subst x
    exact @affineOpenStalk_domain (.of (OriginalAiryAffineAlgebra n a))
      (inferInstance : IsDedekindDomain (OriginalAiryAffineAlgebra n a))
      (originalAiryNormalGlobalScheme n a) (originalAiryNormalAffineToGlobal n a)
      (originalAiryNormalAffineToGlobal_open n a) p

theorem originalAiryNormalGlobal_stalk_normal_regular (n : ℕ) (a : K)
    (x : originalAiryNormalGlobalScheme n a) :
    IsIntegrallyClosed ((originalAiryNormalGlobalScheme n a).presheaf.stalk x) ∧
      IsRegularLocalRing ((originalAiryNormalGlobalScheme n a).presheaf.stalk x) := by
  letI : IsOpenImmersion (originalAiryNormalInverseToGlobal n a) :=
    originalAiryNormalInverseToGlobal_open n a
  letI : IsOpenImmersion (originalAiryNormalAffineToGlobal n a) :=
    originalAiryNormalAffineToGlobal_open n a
  obtain (⟨p, hp⟩ | ⟨p, hp⟩) := Ladic.binaryGluing_jointly_surjective
    (originalAiryLaurentToNormalInverse n a) (originalAiryLaurentToAffine n a) x
  · subst x
    exact @affineOpenStalk_normal_regular (.of (OriginalAiryIntrinsicInverseNormalization n a))
      (inferInstance : IsDedekindDomain (OriginalAiryIntrinsicInverseNormalization n a))
      (originalAiryNormalGlobalScheme n a) (originalAiryNormalInverseToGlobal n a)
      (originalAiryNormalInverseToGlobal_open n a) p
  · subst x
    exact @affineOpenStalk_normal_regular (.of (OriginalAiryAffineAlgebra n a))
      (inferInstance : IsDedekindDomain (OriginalAiryAffineAlgebra n a))
      (originalAiryNormalGlobalScheme n a) (originalAiryNormalAffineToGlobal n a)
      (originalAiryNormalAffineToGlobal_open n a) p

theorem originalAiryNormalGlobal_stalk_valuation (n : ℕ) (a : K)
    (x : originalAiryNormalGlobalScheme n a) :
    ValuationRing ((originalAiryNormalGlobalScheme n a).presheaf.stalk x) := by
  letI : IsOpenImmersion (originalAiryNormalInverseToGlobal n a) :=
    originalAiryNormalInverseToGlobal_open n a
  letI : IsOpenImmersion (originalAiryNormalAffineToGlobal n a) :=
    originalAiryNormalAffineToGlobal_open n a
  obtain (⟨p, hp⟩ | ⟨p, hp⟩) := Ladic.binaryGluing_jointly_surjective
    (originalAiryLaurentToNormalInverse n a) (originalAiryLaurentToAffine n a) x
  · subst x
    exact @affineOpenStalk_valuation (.of (OriginalAiryIntrinsicInverseNormalization n a))
      (inferInstance : IsDedekindDomain (OriginalAiryIntrinsicInverseNormalization n a))
      (originalAiryNormalGlobalScheme n a) (originalAiryNormalInverseToGlobal n a)
      (originalAiryNormalInverseToGlobal_open n a) p (originalAiryNormalGlobal_stalk_domain n a
        (originalAiryNormalInverseToGlobal n a p))
  · subst x
    exact @affineOpenStalk_valuation (.of (OriginalAiryAffineAlgebra n a))
      (inferInstance : IsDedekindDomain (OriginalAiryAffineAlgebra n a))
      (originalAiryNormalGlobalScheme n a) (originalAiryNormalAffineToGlobal n a)
      (originalAiryNormalAffineToGlobal_open n a) p (originalAiryNormalGlobal_stalk_domain n a
        (originalAiryNormalAffineToGlobal n a p))

end Suzuki
