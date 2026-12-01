/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.MarkedInverseFullNativeDifferent
public import Ree.IntermediateInverseFiberOrbitRamification

/-! Full, middle and upper indices at every conjugate of the marked
inverse prime. The nontrivial marked orbit has upper index q-1; this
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

theorem reeInverseNormalizationBorel_conjugate_orbit_card_mul_index (n : ℕ)
    (p : Ideal (reeQuotientInversePolynomialRing n)) [p.IsMaximal]
    (P : Ideal (reeQuotientInverseNormalization n)) [P.IsPrime] [P.LiesOver p]
    (g : ReeMatrixGroup n) :
    Nat.card (MulAction.orbit (P.inertia (ReeMatrixGroup n)) (g : ReeBorelCosets n)) *
      (g⁻¹ • P).ramificationIdx (reeIntermediateInverseNormalization n) =
        Nat.card (P.inertia (ReeMatrixGroup n)) := by
  let R : Ideal (reeQuotientInverseNormalization n) := g⁻¹ • P
  let Q : Ideal (reeIntermediateInverseNormalization n) := R.under (reeIntermediateInverseNormalization n)
  letI : R.IsPrime := Ideal.IsPrime.smul (g⁻¹)
  letI : R.LiesOver p := Ideal.LiesOver.smul (g := g⁻¹)
  letI : R.LiesOver Q := Ideal.over_under (A := reeIntermediateInverseNormalization n) R
  letI : Q.IsPrime := Ideal.IsPrime.under (reeIntermediateInverseNormalization n) R
  letI : Q.LiesOver p := Ideal.LiesOver.tower_bot R Q p
  have hc : Nat.card (Ladic.cosetConjugateComap (matrixGroupBorel n)
      (P.inertia (ReeMatrixGroup n)) g) = R.ramificationIdx (reeIntermediateInverseNormalization n) :=
    (congrArg (fun H : Subgroup (BorelGroup n) => Nat.card H)
      (reeInverseNormalizationBorel_conjugate_inertia n p P g)).symm.trans
        (reeInverseNormalizationBorel_inertia_card n p Q R)
  exact (congrArg (fun m : ℕ => Nat.card (MulAction.orbit
      (P.inertia (ReeMatrixGroup n)) (g : ReeBorelCosets n)) * m) hc).symm.trans
    (Ladic.cosetOrbit_card_mul_comap (matrixGroupBorel n) (matrixGroupBorel_injective n)
      (P.inertia (ReeMatrixGroup n)) g)

local instance markedInvConj_kernelPrime (n : ℕ)
    (φ : reeQuotientInverseNormalization n →+* LaurentTower.Constants n) :
    (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ

variable (n : ℕ) (φ : reeQuotientInverseNormalization n →+* LaurentTower.Constants n)
  (ha : Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n = markedGeometricPoint n)

include ha

theorem reeMarkedInverse_inertia_eq_borelRange :
    (RingHom.ker φ).inertia (ReeMatrixGroup n) = (matrixGroupBorel n).range :=
  (reeQuotientInverseNormalization_geometric_inertia n φ).symm.trans
    ((congrArg (reeGeometricStabilizer n) ha).trans (reeMarkedGeometricStabilizer_eq n))

include ha

theorem reeMarkedInverseConjugate_full_index (g : ReeMatrixGroup n) :
    (g⁻¹ • RingHom.ker φ).ramificationIdx (reeQuotientInversePolynomialRing n) = borelOrder n := by
  let p := (reeMarkedInverseBasePrime n φ).asIdeal
  letI : p.IsMaximal := reeMarkedInverseBasePrime_maximal n φ ha
  letI : (RingHom.ker φ).LiesOver p :=
    Ideal.over_under (A := reeQuotientInversePolynomialRing n) (RingHom.ker φ)
  exact (Ideal.ramificationIdx_smul (reeQuotientInversePolynomialRing n)
    (q := RingHom.ker φ) g⁻¹).trans
      ((reeQuotientInverseNormalization_inertia_card n p (RingHom.ker φ)).symm.trans
        ((congrArg (fun H : Subgroup (ReeMatrixGroup n) => Nat.card H)
          (reeMarkedInverse_inertia_eq_borelRange n φ ha)).trans (reeBorel_range_card n)))

theorem reeMarkedInverseConjugate_middle_index (g : ReeMatrixGroup n) :
    ((g⁻¹ • RingHom.ker φ).under (reeIntermediateInverseNormalization n)).ramificationIdx
      (reeQuotientInversePolynomialRing n) =
        if (g : ReeBorelCosets n) = ((1 : ReeMatrixGroup n) : ReeBorelCosets n)
          then 1 else q n ^ 3 := by
  let p := (reeMarkedInverseBasePrime n φ).asIdeal
  letI : p.IsMaximal := reeMarkedInverseBasePrime_maximal n φ ha
  letI : (RingHom.ker φ).LiesOver p :=
    Ideal.over_under (A := reeQuotientInversePolynomialRing n) (RingHom.ker φ)
  have h := reeIntermediateInverseFiberRepresentative_ramification n p
    (Ideal.primesOver.mk p (RingHom.ker φ)) g
  exact h.trans ((congrArg (fun H : Subgroup (ReeMatrixGroup n) =>
    Nat.card (MulAction.orbit H (g : ReeBorelCosets n)))
      (reeMarkedInverse_inertia_eq_borelRange n φ ha)).trans
        (reeBorelRange_coset_orbit_length n (g : ReeBorelCosets n)))

theorem reeMarkedInverseConjugate_upper_index (g : ReeMatrixGroup n) :
    (g⁻¹ • RingHom.ker φ).ramificationIdx (reeIntermediateInverseNormalization n) =
      if (g : ReeBorelCosets n) = ((1 : ReeMatrixGroup n) : ReeBorelCosets n)
        then borelOrder n else q n - 1 := by
  let p := (reeMarkedInverseBasePrime n φ).asIdeal
  letI : p.IsMaximal := reeMarkedInverseBasePrime_maximal n φ ha
  letI : (RingHom.ker φ).LiesOver p :=
    Ideal.over_under (A := reeQuotientInversePolynomialRing n) (RingHom.ker φ)
  have h := reeInverseNormalizationBorel_conjugate_orbit_card_mul_index n p (RingHom.ker φ) g
  have hi := reeMarkedInverse_inertia_eq_borelRange n φ ha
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
    (g⁻¹ • RingHom.ker φ).ramificationIdx (reeIntermediateInverseNormalization n)) ho).symm.trans
      (h.trans hc)
  exact upperIndex_of_orbit_profile (q n) _ _ (q_pos n) he

end Ree.RationalEquationField
