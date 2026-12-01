/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.MarkedInverseFullNativeDifferent
public import Ree.NormalizationDifferentLengthScheme
public import Ree.IntermediateNativeDifferentStalkLength

/-! The marked image under the Borel map has zero middle scheme-stalk
differential length, on the inverse normalization chart. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

universe u

private theorem chart_kernelPoint_value {B K : Type u} [CommRing B] [Field K]
    {X : Scheme.{u}} (i : Spec (.of B) ⟶ X) (φ : B →+* K)
    (a : Spec (.of K) ⟶ X) (h : Spec.map (CommRingCat.ofHom φ) ≫ i = a) :
    i (⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩ : PrimeSpectrum B) =
      a (IsLocalRing.closedPoint K) := by
  have he := congrArg (fun f : Spec (.of K) ⟶ X => f (IsLocalRing.closedPoint K)) h
  simpa only [Scheme.Hom.comp_apply, Ladic.spec_fieldPoint_eq_ker] using he

local instance markedInvMiddleScheme_kernelPrime (n : ℕ)
    (φ : reeQuotientInverseNormalization n →+* LaurentTower.Constants n) :
    (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ

theorem reeMarkedInverseMiddle_scheme_differential_length_zero (n : ℕ)
    (φ : reeQuotientInverseNormalization n →+* LaurentTower.Constants n)
    (ha : Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n = markedGeometricPoint n) :
    Ladic.schemeStalkDifferentialLength (reeIntermediateCurve n)
      (gluedCoverMap n (markedPoint n)) = 0 := by
  let P : PrimeSpectrum (reeQuotientInverseNormalization n) := ⟨RingHom.ker φ, inferInstance⟩
  have hx : reeQuotientInverseNormalizationChart n P = markedPoint n :=
    (chart_kernelPoint_value (reeQuotientInverseNormalizationChart n) φ (markedGeometricPoint n) ha).trans
      (markedGeometricPoint_value n _)
  have hi := reeInverseNormalizationTower_prime_image n P
  have hm := reeIntermediateInverseNormalization_stalk_different_length n
    (⟨P.asIdeal.under (reeIntermediateInverseNormalization n), inferInstance⟩ :
      PrimeSpectrum (reeIntermediateInverseNormalization n))
  have he := congrArg (Ladic.schemeStalkDifferentialLength (reeIntermediateCurve n))
    (hi.trans (congrArg (gluedCoverMap n) hx))
  exact he.symm.trans (hm.trans (reeMarkedInverseMiddleDifferent_native_length_zero n φ ha))

end Ree.RationalEquationField
