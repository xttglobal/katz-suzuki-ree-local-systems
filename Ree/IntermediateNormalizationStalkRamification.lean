/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.IntermediateNormalizationChart
public import Ree.IntermediateUniformClosedFiber
public import Ladic.SchemeStalkRamification

/-! The normalization prime index is the intrinsic index of the
constructed intermediate curve at its chart point. -/

@[expose] public noncomputable section
set_option backward.defeqAttrib.useBackward true
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry

theorem reeIntermediateNormalization_stalk_ramification (n : ℕ)
    (Q : PrimeSpectrum (reeIntermediateNormalization n)) :
    Ladic.schemeStalkRamificationIndex (reeIntermediateCurve n)
      (reeIntermediateNormalizationChart n Q) =
        Q.asIdeal.ramificationIdx (reeQuotientPolynomialRing n) := by
  have he := Ladic.schemeStalkRamificationIndex_chart (reeIntermediateCurve n)
    (Spec.map (CommRingCat.ofHom
      (algebraMap (reeQuotientPolynomialRing n) (reeIntermediateNormalization n))))
    (reeIntermediateNormalizationChart n) (reeQuotientAffineBaseChart n)
    (reeIntermediateNormalizationChart_over n) Q
  exact he.trans (Ladic.schemeStalkRamificationIndex_Spec
    (CommRingCat.ofHom
      (algebraMap (reeQuotientPolynomialRing n) (reeIntermediateNormalization n))) Q)

theorem reeIntermediateCurve_closed_fiber_stalk_index (n : ℕ) {K : Type} [Field K]
    (φ : reeQuotientNormalization n →+* K)
    (p : Ideal (reeQuotientPolynomialRing n)) [p.IsMaximal] [(RingHom.ker φ).LiesOver p]
    (hx : reeQuotientCurve n ((Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n)
      (IsLocalRing.closedPoint K)) ≠ reeQuotientCurve n (markedPoint n))
    (Q : p.primesOver (reeIntermediateNormalization n)) :
    Ladic.schemeStalkRamificationIndex (reeIntermediateCurve n)
      (reeIntermediateNormalizationChart n ⟨Q.1, Q.property.1⟩) =
        Nat.card (reeGeometricStabilizer n
          (Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n)) :=
  (reeIntermediateNormalization_stalk_ramification n ⟨Q.1, Q.property.1⟩).trans
    (reeIntermediateNormalization_closed_fiber_uniform_index n φ p hx Q)

end Ree.RationalEquationField
