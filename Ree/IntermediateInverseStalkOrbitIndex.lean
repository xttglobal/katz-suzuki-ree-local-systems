/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.IntermediateInverseGeometricFiberOrbitIndex
public import Ree.IntermediateInverseNormalizationStalkRamification

/-! Inverse-target normalization specialization.
 Intrinsic scheme stalk indices preserve the proved native and geometric
inertia orbit lengths on the displayed affine normalization chart. -/

@[expose] public noncomputable section
set_option backward.defeqAttrib.useBackward true
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry

theorem reeIntermediateInverseFiber_stalk_index_eq_orbit (n : ℕ)
    (p : Ideal (reeQuotientInversePolynomialRing n)) [p.IsMaximal]
    (P : p.primesOver (reeQuotientInverseNormalization n))
    (Q : p.primesOver (reeIntermediateInverseNormalization n)) :
    Ladic.schemeStalkRamificationIndex (reeIntermediateCurve n)
      (reeIntermediateInverseNormalizationChart n ⟨Q.1, Q.property.1⟩) =
        Nat.card (MulAction.orbitRel.Quotient.orbit
          ((reeIntermediateInverseFiberInertiaCosetEquiv n p P).symm Q)) :=
  (reeIntermediateInverseNormalization_stalk_ramification n ⟨Q.1, Q.property.1⟩).trans
    (reeIntermediateInverseFiber_prime_index_eq_orbit n p P Q)


theorem reeIntermediateInverseFiber_geometric_stalk_index (n : ℕ) {K : Type} [Field K]
    (φ : reeQuotientInverseNormalization n →+* K)
    (p : Ideal (reeQuotientInversePolynomialRing n)) [p.IsMaximal] [(RingHom.ker φ).LiesOver p]
    (Q : p.primesOver (reeIntermediateInverseNormalization n)) :
    Ladic.schemeStalkRamificationIndex (reeIntermediateCurve n)
      (reeIntermediateInverseNormalizationChart n ⟨Q.1, Q.property.1⟩) =
        Nat.card (MulAction.orbitRel.Quotient.orbit
          ((reeIntermediateInverseFiberGeometricCosetEquiv n φ p).symm Q)) :=
  (reeIntermediateInverseNormalization_stalk_ramification n ⟨Q.1, Q.property.1⟩).trans
    (reeIntermediateInverseFiber_geometric_prime_index n φ p Q)


end Ree.RationalEquationField
