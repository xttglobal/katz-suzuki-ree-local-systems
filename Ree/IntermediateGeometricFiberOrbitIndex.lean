/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.IntermediateFiberOrbitIndex
public import Ree.IntermediateGeometricFiber
public import Ladic.OrbitLengthTransport

/-! Every intermediate closed-fiber index is the length of its full
geometric inertia orbit. The assertion has no off-marked restriction; it
concerns the displayed affine normalization chart. -/

@[expose] public noncomputable section
set_option backward.defeqAttrib.useBackward true
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry

theorem reeIntermediateFiberGeometricCosetEquiv_ramification (n : ℕ) {K : Type} [Field K]
    (φ : reeQuotientNormalization n →+* K)
    (p : Ideal (reeQuotientPolynomialRing n)) [p.IsMaximal] [(RingHom.ker φ).LiesOver p]
    (x : ReeInertiaCosetOrbits n
      (Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n)) :
    (reeIntermediateFiberGeometricCosetEquiv n φ p x).1.ramificationIdx
        (reeQuotientPolynomialRing n) =
      Nat.card (MulAction.orbitRel.Quotient.orbit x) := by
  letI := RingHom.ker_isPrime φ
  let I := reeGeometricStabilizer n
    (Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n)
  let J := (RingHom.ker φ).inertia (ReeMatrixGroup n)
  let P := Ideal.primesOver.mk p (RingHom.ker φ)
  have hIJ : I = J := reeQuotientNormalization_geometric_inertia n φ
  exact (reeIntermediateFiberInertiaCosetEquiv_ramification n p P
    (Ladic.subgroupOrbitQuotientCongr I J hIJ x)).trans
      (Ladic.subgroupOrbitQuotientCongr_length I J hIJ x)

theorem reeIntermediateFiber_geometric_prime_index (n : ℕ) {K : Type} [Field K]
    (φ : reeQuotientNormalization n →+* K)
    (p : Ideal (reeQuotientPolynomialRing n)) [p.IsMaximal] [(RingHom.ker φ).LiesOver p]
    (Q : p.primesOver (reeIntermediateNormalization n)) :
    Q.1.ramificationIdx (reeQuotientPolynomialRing n) =
      Nat.card (MulAction.orbitRel.Quotient.orbit
        ((reeIntermediateFiberGeometricCosetEquiv n φ p).symm Q)) := by
  exact Ladic.equiv_index_symm (reeIntermediateFiberGeometricCosetEquiv n φ p)
    (fun J : p.primesOver (reeIntermediateNormalization n) =>
      J.1.ramificationIdx (reeQuotientPolynomialRing n))
    (fun x => Nat.card (MulAction.orbitRel.Quotient.orbit x))
    (reeIntermediateFiberGeometricCosetEquiv_ramification n φ p) Q

end Ree.RationalEquationField
