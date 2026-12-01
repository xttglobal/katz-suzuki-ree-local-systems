/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.IntermediateFiberOrbitRamification
public import Ree.IntermediateNormalizationStalkRamification
public import Ladic.OrbitLengthTransport

/-! The already proved inertia-orbit bijection preserves every index,
which is the cardinality of the corresponding orbit. -/

@[expose] public noncomputable section
set_option backward.defeqAttrib.useBackward true
namespace Ree.RationalEquationField
open AlgebraicGeometry

theorem reeIntermediateFiberInertiaCosetEquiv_ramification (n : ℕ)
    (p : Ideal (reeQuotientPolynomialRing n)) [p.IsMaximal]
    (P : p.primesOver (reeQuotientNormalization n))
    (x : Quotient (MulAction.orbitRel (P.1.inertia (ReeMatrixGroup n)) (ReeBorelCosets n))) :
    (reeIntermediateFiberInertiaCosetEquiv n p P x).1.ramificationIdx
        (reeQuotientPolynomialRing n) =
      Nat.card (MulAction.orbitRel.Quotient.orbit x) := by
  exact (Function.Surjective.forall
    (Ladic.cosetOrbitRepresentative_surjective (P.1.inertia (ReeMatrixGroup n))
      (matrixGroupBorel n).range)
    (p := fun x : Quotient (MulAction.orbitRel (P.1.inertia (ReeMatrixGroup n))
      (ReeBorelCosets n)) =>
        (reeIntermediateFiberInertiaCosetEquiv n p P x).1.ramificationIdx
          (reeQuotientPolynomialRing n) =
            Nat.card (MulAction.orbitRel.Quotient.orbit x))).mpr
      (fun g => reeIntermediateFiberInertiaCosetEquiv_mk_ramification n p P g) x

theorem reeIntermediateFiber_prime_index_eq_orbit (n : ℕ)
    (p : Ideal (reeQuotientPolynomialRing n)) [p.IsMaximal]
    (P : p.primesOver (reeQuotientNormalization n))
    (Q : p.primesOver (reeIntermediateNormalization n)) :
    Q.1.ramificationIdx (reeQuotientPolynomialRing n) =
      Nat.card (MulAction.orbitRel.Quotient.orbit
        ((reeIntermediateFiberInertiaCosetEquiv n p P).symm Q)) := by
  exact Ladic.equiv_index_symm (reeIntermediateFiberInertiaCosetEquiv n p P)
    (fun J : p.primesOver (reeIntermediateNormalization n) =>
      J.1.ramificationIdx (reeQuotientPolynomialRing n))
    (fun x => Nat.card (MulAction.orbitRel.Quotient.orbit x))
    (reeIntermediateFiberInertiaCosetEquiv_ramification n p P) Q

end Ree.RationalEquationField
