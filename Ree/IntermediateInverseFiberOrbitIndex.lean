/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.IntermediateInverseFiberOrbitRamification
public import Ladic.OrbitLengthTransport

/-! Inverse-target normalization specialization.
 The already proved inertia-orbit bijection preserves every native
index, which is the cardinality of the corresponding orbit. -/

@[expose] public noncomputable section
set_option backward.defeqAttrib.useBackward true
namespace Ree.RationalEquationField
open AlgebraicGeometry

theorem reeIntermediateInverseFiberInertiaCosetEquiv_ramification (n : ℕ)
    (p : Ideal (reeQuotientInversePolynomialRing n)) [p.IsMaximal]
    (P : p.primesOver (reeQuotientInverseNormalization n))
    (x : Quotient (MulAction.orbitRel (P.1.inertia (ReeMatrixGroup n)) (ReeBorelCosets n))) :
    (reeIntermediateInverseFiberInertiaCosetEquiv n p P x).1.ramificationIdx
        (reeQuotientInversePolynomialRing n) =
      Nat.card (MulAction.orbitRel.Quotient.orbit x) := by
  exact (Function.Surjective.forall
    (Ladic.cosetOrbitRepresentative_surjective (P.1.inertia (ReeMatrixGroup n))
      (matrixGroupBorel n).range)
    (p := fun x : Quotient (MulAction.orbitRel (P.1.inertia (ReeMatrixGroup n))
      (ReeBorelCosets n)) =>
        (reeIntermediateInverseFiberInertiaCosetEquiv n p P x).1.ramificationIdx
          (reeQuotientInversePolynomialRing n) =
            Nat.card (MulAction.orbitRel.Quotient.orbit x))).mpr
      (fun g => reeIntermediateInverseFiberInertiaCosetEquiv_mk_ramification n p P g) x

theorem reeIntermediateInverseFiber_prime_index_eq_orbit (n : ℕ)
    (p : Ideal (reeQuotientInversePolynomialRing n)) [p.IsMaximal]
    (P : p.primesOver (reeQuotientInverseNormalization n))
    (Q : p.primesOver (reeIntermediateInverseNormalization n)) :
    Q.1.ramificationIdx (reeQuotientInversePolynomialRing n) =
      Nat.card (MulAction.orbitRel.Quotient.orbit
        ((reeIntermediateInverseFiberInertiaCosetEquiv n p P).symm Q)) := by
  exact Ladic.equiv_index_symm (reeIntermediateInverseFiberInertiaCosetEquiv n p P)
    (fun J : p.primesOver (reeIntermediateInverseNormalization n) =>
      J.1.ramificationIdx (reeQuotientInversePolynomialRing n))
    (fun x => Nat.card (MulAction.orbitRel.Quotient.orbit x))
    (reeIntermediateInverseFiberInertiaCosetEquiv_ramification n p P) Q

end Ree.RationalEquationField
