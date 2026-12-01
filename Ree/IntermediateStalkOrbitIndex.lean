/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.IntermediateGeometricFiberOrbitIndex
public import Ree.IntermediateNormalizationStalkRamification

/-! Intrinsic scheme stalk indices preserve the proved native and geometric
inertia orbit lengths on the displayed affine normalization chart. -/

@[expose] public noncomputable section
set_option backward.defeqAttrib.useBackward true
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry

theorem reeIntermediateFiber_stalk_index_eq_orbit (n : ℕ)
    (p : Ideal (reeQuotientPolynomialRing n)) [p.IsMaximal]
    (P : p.primesOver (reeQuotientNormalization n))
    (Q : p.primesOver (reeIntermediateNormalization n)) :
    Ladic.schemeStalkRamificationIndex (reeIntermediateCurve n)
      (reeIntermediateNormalizationChart n ⟨Q.1, Q.property.1⟩) =
        Nat.card (MulAction.orbitRel.Quotient.orbit
          ((reeIntermediateFiberInertiaCosetEquiv n p P).symm Q)) :=
  (reeIntermediateNormalization_stalk_ramification n ⟨Q.1, Q.property.1⟩).trans
    (reeIntermediateFiber_prime_index_eq_orbit n p P Q)


theorem reeIntermediateFiber_geometric_stalk_index (n : ℕ) {K : Type} [Field K]
    (φ : reeQuotientNormalization n →+* K)
    (p : Ideal (reeQuotientPolynomialRing n)) [p.IsMaximal] [(RingHom.ker φ).LiesOver p]
    (Q : p.primesOver (reeIntermediateNormalization n)) :
    Ladic.schemeStalkRamificationIndex (reeIntermediateCurve n)
      (reeIntermediateNormalizationChart n ⟨Q.1, Q.property.1⟩) =
        Nat.card (MulAction.orbitRel.Quotient.orbit
          ((reeIntermediateFiberGeometricCosetEquiv n φ p).symm Q)) :=
  (reeIntermediateNormalization_stalk_ramification n ⟨Q.1, Q.property.1⟩).trans
    (reeIntermediateFiber_geometric_prime_index n φ p Q)


end Ree.RationalEquationField
