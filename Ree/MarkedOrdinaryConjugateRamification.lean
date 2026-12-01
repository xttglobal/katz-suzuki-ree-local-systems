/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.MarkedOrdinaryFullNativeDifferent
public import Ree.IntermediateFiberOrbitRamification

/-! Full, middle and upper indices at every conjugate of the marked
ordinary prime. The nontrivial marked orbit has upper index q-1; this
computes the index, before the tame different exponent. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry
open scoped Pointwise Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

private theorem upperIndex_of_orbit_profile (q m : ℕ) (b : Prop) [Decidable b]
    (hq : 0 < q) (h : (if b then 1 else q^3) * m = q^3 * (q-1)) :
    m = if b then q^3 * (q-1) else q-1 := by
  by_cases hb : b
  · simpa only [if_pos hb, one_mul] using h
  · rw [if_neg hb] at h ⊢
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hq 3) h

theorem reeNormalizationBorel_conjugate_orbit_card_mul_index (n : ℕ)
    (p : Ideal (reeQuotientPolynomialRing n)) [p.IsMaximal]
    (P : Ideal (reeQuotientNormalization n)) [P.IsPrime] [P.LiesOver p]
    (g : ReeMatrixGroup n) :
    Nat.card (MulAction.orbit (P.inertia (ReeMatrixGroup n)) (g : ReeBorelCosets n)) *
      (g⁻¹ • P).ramificationIdx (reeIntermediateNormalization n) =
        Nat.card (P.inertia (ReeMatrixGroup n)) := by
  let R : Ideal (reeQuotientNormalization n) := g⁻¹ • P
  let Q : Ideal (reeIntermediateNormalization n) := R.under (reeIntermediateNormalization n)
  letI : R.IsPrime := Ideal.IsPrime.smul (g⁻¹)
  letI : R.LiesOver p := Ideal.LiesOver.smul (g := g⁻¹)
  letI : R.LiesOver Q := Ideal.over_under (A := reeIntermediateNormalization n) R
  letI : Q.IsPrime := Ideal.IsPrime.under (reeIntermediateNormalization n) R
  letI : Q.LiesOver p := Ideal.LiesOver.tower_bot R Q p
  have hc : Nat.card (Ladic.cosetConjugateComap (matrixGroupBorel n)
      (P.inertia (ReeMatrixGroup n)) g) = R.ramificationIdx (reeIntermediateNormalization n) :=
    (congrArg (fun H : Subgroup (BorelGroup n) => Nat.card H)
      (reeNormalizationBorel_conjugate_inertia n p P g)).symm.trans
        (reeNormalizationBorel_inertia_card n p Q R)
  exact (congrArg (fun m : ℕ => Nat.card (MulAction.orbit
      (P.inertia (ReeMatrixGroup n)) (g : ReeBorelCosets n)) * m) hc).symm.trans
    (Ladic.cosetOrbit_card_mul_comap (matrixGroupBorel n) (matrixGroupBorel_injective n)
      (P.inertia (ReeMatrixGroup n)) g)

local instance markedOrdConj_kernelPrime (n : ℕ)
    (φ : reeQuotientNormalization n →+* LaurentTower.Constants n) :
    (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ

variable (n : ℕ) (φ : reeQuotientNormalization n →+* LaurentTower.Constants n)
  (ha : Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n = markedGeometricPoint n)

include ha

theorem reeMarkedOrdinary_inertia_eq_borelRange :
    (RingHom.ker φ).inertia (ReeMatrixGroup n) = (matrixGroupBorel n).range :=
  (reeQuotientNormalization_geometric_inertia n φ).symm.trans
    ((congrArg (reeGeometricStabilizer n) ha).trans (reeMarkedGeometricStabilizer_eq n))

include ha

theorem reeMarkedOrdinaryConjugate_full_index (g : ReeMatrixGroup n) :
    (g⁻¹ • RingHom.ker φ).ramificationIdx (reeQuotientPolynomialRing n) = borelOrder n := by
  let p := (reeMarkedOrdinaryBasePrime n φ).asIdeal
  letI : p.IsMaximal := reeMarkedOrdinaryBasePrime_maximal n φ ha
  letI : (RingHom.ker φ).LiesOver p :=
    Ideal.over_under (A := reeQuotientPolynomialRing n) (RingHom.ker φ)
  exact (Ideal.ramificationIdx_smul (reeQuotientPolynomialRing n)
    (q := RingHom.ker φ) g⁻¹).trans
      ((reeQuotientNormalization_inertia_card n p (RingHom.ker φ)).symm.trans
        ((congrArg (fun H : Subgroup (ReeMatrixGroup n) => Nat.card H)
          (reeMarkedOrdinary_inertia_eq_borelRange n φ ha)).trans (reeBorel_range_card n)))

theorem reeMarkedOrdinaryConjugate_middle_index (g : ReeMatrixGroup n) :
    ((g⁻¹ • RingHom.ker φ).under (reeIntermediateNormalization n)).ramificationIdx
      (reeQuotientPolynomialRing n) =
        if (g : ReeBorelCosets n) = ((1 : ReeMatrixGroup n) : ReeBorelCosets n)
          then 1 else q n ^ 3 := by
  let p := (reeMarkedOrdinaryBasePrime n φ).asIdeal
  letI : p.IsMaximal := reeMarkedOrdinaryBasePrime_maximal n φ ha
  letI : (RingHom.ker φ).LiesOver p :=
    Ideal.over_under (A := reeQuotientPolynomialRing n) (RingHom.ker φ)
  have h := reeIntermediateFiberRepresentative_ramification n p
    (Ideal.primesOver.mk p (RingHom.ker φ)) g
  exact h.trans ((congrArg (fun H : Subgroup (ReeMatrixGroup n) =>
    Nat.card (MulAction.orbit H (g : ReeBorelCosets n)))
      (reeMarkedOrdinary_inertia_eq_borelRange n φ ha)).trans
        (reeBorelRange_coset_orbit_length n (g : ReeBorelCosets n)))

theorem reeMarkedOrdinaryConjugate_upper_index (g : ReeMatrixGroup n) :
    (g⁻¹ • RingHom.ker φ).ramificationIdx (reeIntermediateNormalization n) =
      if (g : ReeBorelCosets n) = ((1 : ReeMatrixGroup n) : ReeBorelCosets n)
        then borelOrder n else q n - 1 := by
  let p := (reeMarkedOrdinaryBasePrime n φ).asIdeal
  letI : p.IsMaximal := reeMarkedOrdinaryBasePrime_maximal n φ ha
  letI : (RingHom.ker φ).LiesOver p :=
    Ideal.over_under (A := reeQuotientPolynomialRing n) (RingHom.ker φ)
  have h := reeNormalizationBorel_conjugate_orbit_card_mul_index n p (RingHom.ker φ) g
  have hi := reeMarkedOrdinary_inertia_eq_borelRange n φ ha
  have ho : Nat.card (MulAction.orbit ((RingHom.ker φ).inertia (ReeMatrixGroup n))
      (g : ReeBorelCosets n)) =
        if (g : ReeBorelCosets n) = ((1 : ReeMatrixGroup n) : ReeBorelCosets n)
          then 1 else q n ^ 3 :=
    (congrArg (fun H : Subgroup (ReeMatrixGroup n) =>
      Nat.card (MulAction.orbit H (g : ReeBorelCosets n))) hi).trans
        (reeBorelRange_coset_orbit_length n (g : ReeBorelCosets n))
  have hc : Nat.card ((RingHom.ker φ).inertia (ReeMatrixGroup n)) = borelOrder n :=
    (congrArg (fun H : Subgroup (ReeMatrixGroup n) => Nat.card H) hi).trans
      (reeBorel_range_card n)
  have he := (congrArg (fun k : ℕ => k *
    (g⁻¹ • RingHom.ker φ).ramificationIdx (reeIntermediateNormalization n)) ho).symm.trans
      (h.trans hc)
  exact upperIndex_of_orbit_profile (q n) _ _ (q_pos n) he

end Ree.RationalEquationField
