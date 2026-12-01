/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.MarkedQuotientPointClosed
public import Ree.IntermediateInverseStalkOrbitIndex
public import Ree.GrossMarkedGeometricOrbitLengths
public import Ladic.NormalizationGlobalFiber

/-! If the marked geometric point factors through the inverse
normalization chart, its entire intermediate fiber is the marked inertia
orbit set, with the intrinsic scheme stalk indices preserved. Base-prime
maximality and matching are proved from the factorization. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry

def reeMarkedInverseBasePrime (n : ℕ)
    (φ : reeQuotientInverseNormalization n →+* LaurentTower.Constants n) :
    PrimeSpectrum (reeQuotientInversePolynomialRing n) :=
  PrimeSpectrum.comap (algebraMap (reeQuotientInversePolynomialRing n) (reeQuotientInverseNormalization n))
    ⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩

theorem reeMarkedInverseBasePrime_maximal (n : ℕ)
    (φ : reeQuotientInverseNormalization n →+* LaurentTower.Constants n)
    (ha : Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n = markedGeometricPoint n) :
    (reeMarkedInverseBasePrime n φ).asIdeal.IsMaximal := by
  exact Ladic.chart_fieldPoint_base_maximal (reeQuotientCurve n) (reeQuotientInverseAffineBaseChart n)
    (reeQuotientInverseNormalizationChart n) (reeQuotientInverseNormalizationChart_over n)
    φ (markedGeometricPoint n) ha
    ((congrArg (fun z : gluedScheme n =>
      IsClosed ({reeQuotientCurve n z} : Set (gluedBaseScheme n)))
        (markedGeometricPoint_value n (IsLocalRing.closedPoint (LaurentTower.Constants n)))).mpr
          (reeMarkedQuotientPoint_isClosed n))

theorem reeMarkedInverseBasePrime_image (n : ℕ)
    (φ : reeQuotientInverseNormalization n →+* LaurentTower.Constants n)
    (ha : Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n = markedGeometricPoint n) :
    reeQuotientInverseAffineBaseChart n (reeMarkedInverseBasePrime n φ) =
      reeQuotientCurve n (markedPoint n) :=
  (Ladic.chart_fieldPoint_base_eq (reeQuotientCurve n) (reeQuotientInverseAffineBaseChart n)
    (reeQuotientInverseNormalizationChart n) (reeQuotientInverseNormalizationChart_over n)
    φ (markedGeometricPoint n) ha).trans
      (congrArg (reeQuotientCurve n) (markedGeometricPoint_value n _))

def reeMarkedInverseFiberNativeEquiv (n : ℕ)
    (φ : reeQuotientInverseNormalization n →+* LaurentTower.Constants n)
    (ha : Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n = markedGeometricPoint n) :
    (reeMarkedInverseBasePrime n φ).asIdeal.primesOver (reeIntermediateInverseNormalization n) ≃
      ReeMarkedIntermediateFiber n :=
  (Ladic.normalizationFiberEquiv (reeIntermediateCurve n) (reeQuotientInverseAffineBaseChart n)
    (reeIntermediateInverseNormalizationChart n) (reeIntermediateInverseNormalizationChart_over n)
    (Ladic.normalizationChart_mem_range (reeIntermediateCurve n) (reeQuotientInverseAffineBaseChart n)
      (reeIntermediateInverseNormalizationModelIso n)) (reeMarkedInverseBasePrime n φ)).trans
    (Equiv.subtypeEquivRight (fun z => by rw [reeMarkedInverseBasePrime_image n φ ha]))

theorem reeMarkedInverseFiberNativeEquiv_apply (n : ℕ)
    (φ : reeQuotientInverseNormalization n →+* LaurentTower.Constants n)
    (ha : Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n = markedGeometricPoint n)
    (Q : (reeMarkedInverseBasePrime n φ).asIdeal.primesOver (reeIntermediateInverseNormalization n)) :
    (reeMarkedInverseFiberNativeEquiv n φ ha Q).val =
      reeIntermediateInverseNormalizationChart n ⟨Q.1, Q.property.1⟩ := rfl

private theorem reeMarkedInverseFiberNativeEquiv_index (n : ℕ)
    (φ : reeQuotientInverseNormalization n →+* LaurentTower.Constants n)
    (ha : Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n = markedGeometricPoint n)
    (Q : (reeMarkedInverseBasePrime n φ).asIdeal.primesOver (reeIntermediateInverseNormalization n)) :
    Ladic.schemeStalkRamificationIndex (reeIntermediateCurve n)
      (reeMarkedInverseFiberNativeEquiv n φ ha Q).val =
        Q.1.ramificationIdx (reeQuotientInversePolynomialRing n) :=
  (congrArg (Ladic.schemeStalkRamificationIndex (reeIntermediateCurve n))
    (reeMarkedInverseFiberNativeEquiv_apply n φ ha Q)).trans
      (reeIntermediateInverseNormalization_stalk_ramification n ⟨Q.1, Q.property.1⟩)

private theorem reeMarkedInverseFiber_chart_profile (n : ℕ)
    (φ : reeQuotientInverseNormalization n →+* LaurentTower.Constants n)
    (ha : Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n = markedGeometricPoint n) :
    ∃ E : ReeInertiaCosetOrbits n
        (Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n) ≃ ReeMarkedIntermediateFiber n,
      ∀ x, Ladic.schemeStalkRamificationIndex (reeIntermediateCurve n) (E x).val =
        Nat.card (MulAction.orbitRel.Quotient.orbit x) := by
  let p := reeMarkedInverseBasePrime n φ
  letI : p.asIdeal.IsMaximal := reeMarkedInverseBasePrime_maximal n φ ha
  letI : (RingHom.ker φ).LiesOver p.asIdeal :=
    Ideal.over_under (A := reeQuotientInversePolynomialRing n) (RingHom.ker φ)
  let E1 := reeIntermediateInverseFiberGeometricCosetEquiv n φ p.asIdeal
  let E2 := reeMarkedInverseFiberNativeEquiv n φ ha
  exact ⟨E1.trans E2, fun x =>
    (reeMarkedInverseFiberNativeEquiv_index n φ ha (E1 x)).trans
      (reeIntermediateInverseFiberGeometricCosetEquiv_ramification n φ p.asIdeal x)⟩

theorem reeMarkedInverseFiber_profile (n : ℕ)
    (φ : reeQuotientInverseNormalization n →+* LaurentTower.Constants n)
    (ha : Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n = markedGeometricPoint n) :
    ∃ E : ReeInertiaCosetOrbits n (markedGeometricPoint n) ≃ ReeMarkedIntermediateFiber n,
      ∀ x, Ladic.schemeStalkRamificationIndex (reeIntermediateCurve n) (E x).val =
        Nat.card (MulAction.orbitRel.Quotient.orbit x) :=
  (congrArg (fun a : constantsScheme n ⟶ gluedScheme n =>
    ∃ E : ReeInertiaCosetOrbits n a ≃ ReeMarkedIntermediateFiber n,
      ∀ x, Ladic.schemeStalkRamificationIndex (reeIntermediateCurve n) (E x).val =
        Nat.card (MulAction.orbitRel.Quotient.orbit x)) ha).mp
          (reeMarkedInverseFiber_chart_profile n φ ha)

end Ree.RationalEquationField
