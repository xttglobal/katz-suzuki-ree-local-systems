/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.IntermediateInverseFiberOrbitIndex
public import Ree.IntermediateInverseGeometricFiber
public import Ladic.OrbitLengthTransport

/-! Inverse-target normalization specialization.
 Every intermediate closed-fiber index is the length of
its full geometric inertia orbit. The assertion has no off-marked
restriction; it concerns the displayed affine normalization chart. -/

@[expose] public noncomputable section
set_option backward.defeqAttrib.useBackward true
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry

theorem reeIntermediateInverseFiberGeometricCosetEquiv_ramification (n : ℕ) {K : Type} [Field K]
    (φ : reeQuotientInverseNormalization n →+* K)
    (p : Ideal (reeQuotientInversePolynomialRing n)) [p.IsMaximal] [(RingHom.ker φ).LiesOver p]
    (x : ReeInertiaCosetOrbits n
      (Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n)) :
    (reeIntermediateInverseFiberGeometricCosetEquiv n φ p x).1.ramificationIdx
        (reeQuotientInversePolynomialRing n) =
      Nat.card (MulAction.orbitRel.Quotient.orbit x) := by
  letI := RingHom.ker_isPrime φ
  let I := reeGeometricStabilizer n
    (Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n)
  let J := (RingHom.ker φ).inertia (ReeMatrixGroup n)
  let P := Ideal.primesOver.mk p (RingHom.ker φ)
  have hIJ : I = J := reeQuotientInverseNormalization_geometric_inertia n φ
  exact (reeIntermediateInverseFiberInertiaCosetEquiv_ramification n p P
    (Ladic.subgroupOrbitQuotientCongr I J hIJ x)).trans
      (Ladic.subgroupOrbitQuotientCongr_length I J hIJ x)

theorem reeIntermediateInverseFiber_geometric_prime_index (n : ℕ) {K : Type} [Field K]
    (φ : reeQuotientInverseNormalization n →+* K)
    (p : Ideal (reeQuotientInversePolynomialRing n)) [p.IsMaximal] [(RingHom.ker φ).LiesOver p]
    (Q : p.primesOver (reeIntermediateInverseNormalization n)) :
    Q.1.ramificationIdx (reeQuotientInversePolynomialRing n) =
      Nat.card (MulAction.orbitRel.Quotient.orbit
        ((reeIntermediateInverseFiberGeometricCosetEquiv n φ p).symm Q)) := by
  exact Ladic.equiv_index_symm (reeIntermediateInverseFiberGeometricCosetEquiv n φ p)
    (fun J : p.primesOver (reeIntermediateInverseNormalization n) =>
      J.1.ramificationIdx (reeQuotientInversePolynomialRing n))
    (fun x => Nat.card (MulAction.orbitRel.Quotient.orbit x))
    (reeIntermediateInverseFiberGeometricCosetEquiv_ramification n φ p) Q

end Ree.RationalEquationField
