/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.MarkedNormalizationInverseFiber
public import Ree.QuotientInverseNormalizationDifferent

/-! The contraction of the marked full prime is the identity-coset member
of the intermediate fiber, hence has ramification index one. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry
open scoped Pointwise
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

private theorem subgroupOrbitQuotientCongr_mk {G X : Type*} [Group G] [MulAction G X]
    (H J : Subgroup G) (h : H = J) (x : X) :
    Ladic.subgroupOrbitQuotientCongr H J h (Quotient.mk _ x) = Quotient.mk _ x := by
  cases h
  rfl

private theorem galoisFiberRepresentative_one_under
    (A C B G : Type*) [CommRing A] [CommRing C] [CommRing B]
    [Algebra A C] [Algebra A B] [Algebra C B] [IsScalarTower A C B]
    [Group G] [Finite G] [MulSemiringAction G B] [IsGaloisGroup G A B]
    (p : Ideal A) (P : p.primesOver B) :
    (Ladic.galoisTowerFiberRepresentative A C B G p P (1 : G)).val = P.val.under C := by
  change ((1 : G)⁻¹ • P.val).under C = _
  rw [inv_one, one_smul]

local instance markedInverseMiddlePrime_kernelPrime (n : ℕ) {K : Type} [Field K]
    (φ : reeQuotientInverseNormalization n →+* K) : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ

theorem reeIntermediateInverseFiberGeometricCosetEquiv_one_under (n : ℕ) {K : Type} [Field K]
    (φ : reeQuotientInverseNormalization n →+* K)
    (p : Ideal (reeQuotientInversePolynomialRing n)) [p.IsMaximal] [(RingHom.ker φ).LiesOver p] :
    (reeIntermediateInverseFiberGeometricCosetEquiv n φ p
      (Quotient.mk _ ((1 : ReeMatrixGroup n) : ReeBorelCosets n))).val =
        (RingHom.ker φ).under (reeIntermediateInverseNormalization n) := by
  change (reeIntermediateInverseFiberInertiaCosetEquiv n p
    (Ideal.primesOver.mk p (RingHom.ker φ))
    (Ladic.subgroupOrbitQuotientCongr _ _ _
      (Quotient.mk _ ((1 : ReeMatrixGroup n) : ReeBorelCosets n)))).val = _
  have hc := subgroupOrbitQuotientCongr_mk
    (reeGeometricStabilizer n (Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n))
    ((RingHom.ker φ).inertia (ReeMatrixGroup n))
    (reeQuotientInverseNormalization_geometric_inertia n φ)
    ((1 : ReeMatrixGroup n) : ReeBorelCosets n)
  have h1 := congrArg (fun x : Quotient (MulAction.orbitRel
      ((RingHom.ker φ).inertia (ReeMatrixGroup n)) (ReeBorelCosets n)) =>
    (reeIntermediateInverseFiberInertiaCosetEquiv n p (Ideal.primesOver.mk p (RingHom.ker φ)) x).val) hc
  have h2 := congrArg Subtype.val
    (reeIntermediateInverseFiberInertiaCosetEquiv_mk n p
      (Ideal.primesOver.mk p (RingHom.ker φ)) (1 : ReeMatrixGroup n))
  have h3 : (Ladic.galoisTowerFiberRepresentative (reeQuotientInversePolynomialRing n)
      (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n) (ReeMatrixGroup n)
      p (Ideal.primesOver.mk p (RingHom.ker φ)) (1 : ReeMatrixGroup n)).val =
        (RingHom.ker φ).under (reeIntermediateInverseNormalization n) :=
    galoisFiberRepresentative_one_under (reeQuotientInversePolynomialRing n)
      (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n) (ReeMatrixGroup n)
      p (Ideal.primesOver.mk p (RingHom.ker φ))
  exact h1.trans (h2.trans h3)

theorem reeMarkedInverseMiddlePrime_index_one (n : ℕ)
    (φ : reeQuotientInverseNormalization n →+* LaurentTower.Constants n)
    (ha : Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n = markedGeometricPoint n) :
    ((RingHom.ker φ).under (reeIntermediateInverseNormalization n)).ramificationIdx
      (reeQuotientInversePolynomialRing n) = 1 := by
  let p := (reeMarkedInverseBasePrime n φ).asIdeal
  letI : p.IsMaximal := reeMarkedInverseBasePrime_maximal n φ ha
  letI : (RingHom.ker φ).LiesOver p :=
    Ideal.over_under (A := reeQuotientInversePolynomialRing n) (RingHom.ker φ)
  have h := reeIntermediateInverseFiberGeometricCosetEquiv_ramification n φ p
    (Quotient.mk _ ((1 : ReeMatrixGroup n) : ReeBorelCosets n))
  have hu := reeIntermediateInverseFiberGeometricCosetEquiv_one_under n φ p
  have hi : ((RingHom.ker φ).under (reeIntermediateInverseNormalization n)).ramificationIdx
      (reeQuotientInversePolynomialRing n) = Nat.card (MulAction.orbit
        (reeGeometricStabilizer n (Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n))
        ((1 : ReeMatrixGroup n) : ReeBorelCosets n)) :=
    (congrArg (fun Q : Ideal (reeIntermediateInverseNormalization n) =>
      Q.ramificationIdx (reeQuotientInversePolynomialRing n)) hu).symm.trans h
  have hs := congrArg (reeGeometricStabilizer n) ha
  have hc : Nat.card (MulAction.orbit (reeGeometricStabilizer n (markedGeometricPoint n))
      ((1 : ReeMatrixGroup n) : ReeBorelCosets n)) = 1 := by
    exact (reeMarkedGeometric_coset_orbit_length n
      ((1 : ReeMatrixGroup n) : ReeBorelCosets n)).trans (if_pos rfl)
  exact hi.trans ((congrArg (fun H : Subgroup (ReeMatrixGroup n) =>
    Nat.card (MulAction.orbit H ((1 : ReeMatrixGroup n) : ReeBorelCosets n))) hs).trans hc)

end Ree.RationalEquationField
