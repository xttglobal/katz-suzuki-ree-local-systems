/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.IntermediateInverseFiberInertiaCosets
public import Ree.QuotientInverseGeometricInertia

/-! Inverse-target normalization specialization.
 Geometric inertia orbits classify every prime of a closed
intermediate normalization fiber. -/

@[expose] public noncomputable section
set_option backward.defeqAttrib.useBackward true
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry
open scoped Pointwise

def reeIntermediateInverseFiberGeometricCosetEquiv (n : ℕ) {K : Type} [Field K]
    (φ : reeQuotientInverseNormalization n →+* K)
    (p : Ideal (reeQuotientInversePolynomialRing n)) [p.IsMaximal] [(RingHom.ker φ).LiesOver p] :
    ReeInertiaCosetOrbits n
      (Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n) ≃
        p.primesOver (reeIntermediateInverseNormalization n) := by
  letI := RingHom.ker_isPrime φ
  exact (Ladic.subgroupOrbitQuotientCongr
    (X := ReeBorelCosets n)
    (reeGeometricStabilizer n (Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n))
    ((RingHom.ker φ).inertia (ReeMatrixGroup n))
    (reeQuotientInverseNormalization_geometric_inertia n φ)).trans
      (reeIntermediateInverseFiberInertiaCosetEquiv n p (Ideal.primesOver.mk p (RingHom.ker φ)))

theorem reeIntermediateInverseFiberGeometric_card (n : ℕ) {K : Type} [Field K]
    (φ : reeQuotientInverseNormalization n →+* K)
    (p : Ideal (reeQuotientInversePolynomialRing n)) [p.IsMaximal] [(RingHom.ker φ).LiesOver p] :
    Nat.card (p.primesOver (reeIntermediateInverseNormalization n)) =
      Nat.card (ReeInertiaCosetOrbits n
        (Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n)) :=
  (Nat.card_congr (reeIntermediateInverseFiberGeometricCosetEquiv n φ p)).symm

end Ree.RationalEquationField
