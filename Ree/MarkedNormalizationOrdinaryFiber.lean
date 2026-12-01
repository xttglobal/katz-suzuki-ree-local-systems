/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.MarkedQuotientPointClosed
public import Ree.IntermediateStalkOrbitIndex
public import Ree.GrossMarkedGeometricOrbitLengths
public import Ladic.NormalizationGlobalFiber

/-! If the marked geometric point factors through the ordinary
normalization chart, its entire intermediate fiber is the marked inertia
orbit set, with the intrinsic scheme stalk indices preserved. Base-prime
maximality and matching are proved from the factorization. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry

def reeMarkedOrdinaryBasePrime (n : ℕ)
    (φ : reeQuotientNormalization n →+* LaurentTower.Constants n) :
    PrimeSpectrum (reeQuotientPolynomialRing n) :=
  PrimeSpectrum.comap (algebraMap (reeQuotientPolynomialRing n) (reeQuotientNormalization n))
    ⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩

theorem reeMarkedOrdinaryBasePrime_maximal (n : ℕ)
    (φ : reeQuotientNormalization n →+* LaurentTower.Constants n)
    (ha : Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n = markedGeometricPoint n) :
    (reeMarkedOrdinaryBasePrime n φ).asIdeal.IsMaximal := by
  exact Ladic.chart_fieldPoint_base_maximal (reeQuotientCurve n) (reeQuotientAffineBaseChart n)
    (reeQuotientNormalizationChart n) (reeQuotientNormalizationChart_over n)
    φ (markedGeometricPoint n) ha
    ((congrArg (fun z : gluedScheme n =>
      IsClosed ({reeQuotientCurve n z} : Set (gluedBaseScheme n)))
        (markedGeometricPoint_value n (IsLocalRing.closedPoint (LaurentTower.Constants n)))).mpr
          (reeMarkedQuotientPoint_isClosed n))

theorem reeMarkedOrdinaryBasePrime_image (n : ℕ)
    (φ : reeQuotientNormalization n →+* LaurentTower.Constants n)
    (ha : Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n = markedGeometricPoint n) :
    reeQuotientAffineBaseChart n (reeMarkedOrdinaryBasePrime n φ) =
      reeQuotientCurve n (markedPoint n) :=
  (Ladic.chart_fieldPoint_base_eq (reeQuotientCurve n) (reeQuotientAffineBaseChart n)
    (reeQuotientNormalizationChart n) (reeQuotientNormalizationChart_over n)
    φ (markedGeometricPoint n) ha).trans
      (congrArg (reeQuotientCurve n) (markedGeometricPoint_value n _))

def reeMarkedOrdinaryFiberNativeEquiv (n : ℕ)
    (φ : reeQuotientNormalization n →+* LaurentTower.Constants n)
    (ha : Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n = markedGeometricPoint n) :
    (reeMarkedOrdinaryBasePrime n φ).asIdeal.primesOver (reeIntermediateNormalization n) ≃
      ReeMarkedIntermediateFiber n :=
  (Ladic.normalizationFiberEquiv (reeIntermediateCurve n) (reeQuotientAffineBaseChart n)
    (reeIntermediateNormalizationChart n) (reeIntermediateNormalizationChart_over n)
    (Ladic.normalizationChart_mem_range (reeIntermediateCurve n) (reeQuotientAffineBaseChart n)
      (reeIntermediateNormalizationModelIso n)) (reeMarkedOrdinaryBasePrime n φ)).trans
    (Equiv.subtypeEquivRight (fun z => by rw [reeMarkedOrdinaryBasePrime_image n φ ha]))

theorem reeMarkedOrdinaryFiberNativeEquiv_apply (n : ℕ)
    (φ : reeQuotientNormalization n →+* LaurentTower.Constants n)
    (ha : Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n = markedGeometricPoint n)
    (Q : (reeMarkedOrdinaryBasePrime n φ).asIdeal.primesOver (reeIntermediateNormalization n)) :
    (reeMarkedOrdinaryFiberNativeEquiv n φ ha Q).val =
      reeIntermediateNormalizationChart n ⟨Q.1, Q.property.1⟩ := rfl

private theorem reeMarkedOrdinaryFiberNativeEquiv_index (n : ℕ)
    (φ : reeQuotientNormalization n →+* LaurentTower.Constants n)
    (ha : Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n = markedGeometricPoint n)
    (Q : (reeMarkedOrdinaryBasePrime n φ).asIdeal.primesOver (reeIntermediateNormalization n)) :
    Ladic.schemeStalkRamificationIndex (reeIntermediateCurve n)
      (reeMarkedOrdinaryFiberNativeEquiv n φ ha Q).val =
        Q.1.ramificationIdx (reeQuotientPolynomialRing n) :=
  (congrArg (Ladic.schemeStalkRamificationIndex (reeIntermediateCurve n))
    (reeMarkedOrdinaryFiberNativeEquiv_apply n φ ha Q)).trans
      (reeIntermediateNormalization_stalk_ramification n ⟨Q.1, Q.property.1⟩)

private theorem reeMarkedOrdinaryFiber_chart_profile (n : ℕ)
    (φ : reeQuotientNormalization n →+* LaurentTower.Constants n)
    (ha : Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n = markedGeometricPoint n) :
    ∃ E : ReeInertiaCosetOrbits n
        (Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n) ≃ ReeMarkedIntermediateFiber n,
      ∀ x, Ladic.schemeStalkRamificationIndex (reeIntermediateCurve n) (E x).val =
        Nat.card (MulAction.orbitRel.Quotient.orbit x) := by
  let p := reeMarkedOrdinaryBasePrime n φ
  letI : p.asIdeal.IsMaximal := reeMarkedOrdinaryBasePrime_maximal n φ ha
  letI : (RingHom.ker φ).LiesOver p.asIdeal :=
    Ideal.over_under (A := reeQuotientPolynomialRing n) (RingHom.ker φ)
  let E1 := reeIntermediateFiberGeometricCosetEquiv n φ p.asIdeal
  let E2 := reeMarkedOrdinaryFiberNativeEquiv n φ ha
  exact ⟨E1.trans E2, fun x =>
    (reeMarkedOrdinaryFiberNativeEquiv_index n φ ha (E1 x)).trans
      (reeIntermediateFiberGeometricCosetEquiv_ramification n φ p.asIdeal x)⟩

theorem reeMarkedOrdinaryFiber_profile (n : ℕ)
    (φ : reeQuotientNormalization n →+* LaurentTower.Constants n)
    (ha : Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n = markedGeometricPoint n) :
    ∃ E : ReeInertiaCosetOrbits n (markedGeometricPoint n) ≃ ReeMarkedIntermediateFiber n,
      ∀ x, Ladic.schemeStalkRamificationIndex (reeIntermediateCurve n) (E x).val =
        Nat.card (MulAction.orbitRel.Quotient.orbit x) :=
  (congrArg (fun a : constantsScheme n ⟶ gluedScheme n =>
    ∃ E : ReeInertiaCosetOrbits n a ≃ ReeMarkedIntermediateFiber n,
      ∀ x, Ladic.schemeStalkRamificationIndex (reeIntermediateCurve n) (E x).val =
        Nat.card (MulAction.orbitRel.Quotient.orbit x)) ha).mp
          (reeMarkedOrdinaryFiber_chart_profile n φ ha)

end Ree.RationalEquationField
