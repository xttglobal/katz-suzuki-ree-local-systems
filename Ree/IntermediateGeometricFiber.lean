/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.IntermediateFiberInertiaCosets

/-! Geometric inertia orbits classify every prime of a closed
intermediate normalization fiber. Off the marked image all indices in
that fiber equal the geometric inertia order. -/

@[expose] public noncomputable section
set_option backward.defeqAttrib.useBackward true
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry
open scoped Pointwise

def reeIntermediateFiberGeometricCosetEquiv (n : ℕ) {K : Type} [Field K]
    (φ : reeQuotientNormalization n →+* K)
    (p : Ideal (reeQuotientPolynomialRing n)) [p.IsMaximal] [(RingHom.ker φ).LiesOver p] :
    ReeInertiaCosetOrbits n
      (Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n) ≃
        p.primesOver (reeIntermediateNormalization n) := by
  letI := RingHom.ker_isPrime φ
  exact (Ladic.subgroupOrbitQuotientCongr
    (X := ReeBorelCosets n)
    (reeGeometricStabilizer n (Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n))
    ((RingHom.ker φ).inertia (ReeMatrixGroup n))
    (reeQuotientNormalization_geometric_inertia n φ)).trans
      (reeIntermediateFiberInertiaCosetEquiv n p (Ideal.primesOver.mk p (RingHom.ker φ)))

theorem reeIntermediateFiberGeometric_card (n : ℕ) {K : Type} [Field K]
    (φ : reeQuotientNormalization n →+* K)
    (p : Ideal (reeQuotientPolynomialRing n)) [p.IsMaximal] [(RingHom.ker φ).LiesOver p] :
    Nat.card (p.primesOver (reeIntermediateNormalization n)) =
      Nat.card (ReeInertiaCosetOrbits n
        (Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n)) :=
  (Nat.card_congr (reeIntermediateFiberGeometricCosetEquiv n φ p)).symm

theorem reeNormalizationBorel_conjugate_inertia_bot (n : ℕ) {K : Type} [Field K]
    (φ : reeQuotientNormalization n →+* K)
    (p : Ideal (reeQuotientPolynomialRing n)) [p.IsMaximal] [(RingHom.ker φ).LiesOver p]
    (hx : reeQuotientCurve n ((Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n)
      (IsLocalRing.closedPoint K)) ≠ reeQuotientCurve n (markedPoint n))
    (g : ReeMatrixGroup n) :
    (g⁻¹ • RingHom.ker φ).inertia (BorelGroup n) = ⊥ := by
  letI := RingHom.ker_isPrime φ
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro b hb
  have hbG : matrixGroupBorel n b ∈
      (g⁻¹ • RingHom.ker φ).inertia (ReeMatrixGroup n) := hb
  have hs : matrixGroupBorel n b • (g⁻¹ • RingHom.ker φ) = g⁻¹ • RingHom.ker φ :=
    Ideal.inertia_le_stabilizer _ hbG
  have ht := Ladic.conjugate_stabilizes_of_inverse g
    (matrixGroupBorel n b : ReeMatrixGroup n) (RingHom.ker φ) hs
  have hi : g * matrixGroupBorel n b * g⁻¹ ∈
      (RingHom.ker φ).inertia (ReeMatrixGroup n) :=
    (Iff.of_eq (congrArg (fun J : Subgroup (ReeMatrixGroup n) =>
      g * matrixGroupBorel n b * g⁻¹ ∈ J)
        (reeQuotientNormalization_inertia_eq_stabilizer n p (RingHom.ker φ)))).mpr ht
  have hgeo : g * matrixGroupBorel n b * g⁻¹ ∈ reeGeometricStabilizer n
      (Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n) :=
    (Iff.of_eq (congrArg (fun J : Subgroup (ReeMatrixGroup n) =>
      g * matrixGroupBorel n b * g⁻¹ ∈ J)
        (reeQuotientNormalization_geometric_inertia n φ))).mpr hi
  exact reeGeometricStabilizer_borel_conjugate_trivial n
    (Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n) hx g b hgeo

end Ree.RationalEquationField
