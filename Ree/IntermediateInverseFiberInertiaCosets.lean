/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.IntermediateInverseNormalizationFiberOrbits
public import Ree.QuotientInverseNormalizationClosedFiber
public import Ree.GrossGeometricInertia
public import Ladic.DoubleCosetOrbitEquivalence

/-! Inverse-target normalization specialization.
 The intermediate closed fiber is the inertia-orbit set on
the Borel cosets. The representative g is sent to the contraction of
g⁻¹P; inversion fixes the left/right double-coset convention. -/

@[expose] public noncomputable section
set_option backward.defeqAttrib.useBackward true
namespace Ree.RationalEquationField
open scoped Pointwise

instance reeInverseNormalization_matrixIdealSMul (n : ℕ) :
    SMul (ReeMatrixGroup n) (Ideal (reeQuotientInverseNormalization n)) :=
  (Ideal.pointwiseDistribMulAction (M := ReeMatrixGroup n)
    (R := reeQuotientInverseNormalization n)).toSMul

instance reeInverseNormalization_borelIdealAction (n : ℕ) :
    MulAction (BorelGroup n) (Ideal (reeQuotientInverseNormalization n)) :=
  (Ideal.pointwiseDistribMulAction (M := BorelGroup n)
    (R := reeQuotientInverseNormalization n)).toMulAction

instance reeInverseNormalization_borelIdealSMul (n : ℕ) :
    SMul (BorelGroup n) (Ideal (reeQuotientInverseNormalization n)) :=
  (reeInverseNormalization_borelIdealAction n).toSMul

theorem reeInverseNormalizationBorel_ringAction_eq (n : ℕ) (b : BorelGroup n) :
    MulSemiringAction.toRingHom (BorelGroup n) (reeQuotientInverseNormalization n) b =
      MulSemiringAction.toRingHom (ReeMatrixGroup n) (reeQuotientInverseNormalization n)
        (matrixGroupBorel n b) := by
  apply RingHom.ext
  intro x
  apply Subtype.ext
  change matrixFieldAction n (matrixGroupBorel n b) (x : embeddedField n) =
    matrixFieldAction n (matrixGroupBorel n b) (x : embeddedField n)
  rfl

theorem reeInverseNormalizationBorel_idealAction_eq (n : ℕ) (b : BorelGroup n)
    (J : Ideal (reeQuotientInverseNormalization n)) :
    b • J = (matrixGroupBorel n b : ReeMatrixGroup n) • J := by
  change J.map (MulSemiringAction.toRingHom (BorelGroup n) (reeQuotientInverseNormalization n) b) =
    J.map (MulSemiringAction.toRingHom (ReeMatrixGroup n) (reeQuotientInverseNormalization n)
      (matrixGroupBorel n b))
  exact congrArg (fun f : reeQuotientInverseNormalization n →+* reeQuotientInverseNormalization n => J.map f)
    (reeInverseNormalizationBorel_ringAction_eq n b)

def reeIntermediateInverseFiberRepresentative (n : ℕ)
    (p : Ideal (reeQuotientInversePolynomialRing n))
    (P : p.primesOver (reeQuotientInverseNormalization n)) (g : ReeMatrixGroup n) :
    p.primesOver (reeIntermediateInverseNormalization n) :=
  Ladic.galoisTowerFiberRepresentative (reeQuotientInversePolynomialRing n)
    (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n) (ReeMatrixGroup n) p P g

theorem reeIntermediateInverseFiberRepresentative_surjective (n : ℕ)
    (p : Ideal (reeQuotientInversePolynomialRing n))
    (P : p.primesOver (reeQuotientInverseNormalization n)) :
    Function.Surjective (reeIntermediateInverseFiberRepresentative n p P) :=
  Ladic.galoisTowerFiberRepresentative_surjective (reeQuotientInversePolynomialRing n)
    (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n) (ReeMatrixGroup n) p P

theorem reeIntermediateInverseFiberRepresentative_eq_iff (n : ℕ)
    (p : Ideal (reeQuotientInversePolynomialRing n)) [p.IsMaximal]
    (P : p.primesOver (reeQuotientInverseNormalization n)) (a b : ReeMatrixGroup n) :
    reeIntermediateInverseFiberRepresentative n p P a = reeIntermediateInverseFiberRepresentative n p P b ↔
      DoubleCoset.setoid (P.1.inertia (ReeMatrixGroup n) : Set (ReeMatrixGroup n))
        (matrixGroupBorel n).range a b := by
  letI : P.1.IsPrime := P.property.1
  letI : P.1.LiesOver p := P.property.2
  have hI := reeQuotientInverseNormalization_inertia_eq_stabilizer n p P.1
  have he := congrArg (fun J : Subgroup (ReeMatrixGroup n) =>
    DoubleCoset.setoid (J : Set (ReeMatrixGroup n)) (matrixGroupBorel n).range a b) hI
  exact (Ladic.galoisTowerFiberRepresentative_eq_iff (reeQuotientInversePolynomialRing n)
    (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n)
    (H := BorelGroup n) (G := ReeMatrixGroup n)
    (matrixGroupBorel n) (reeInverseNormalizationBorel_idealAction_eq n) p P a b).trans (Iff.of_eq he).symm

def reeIntermediateInverseFiberDoubleCosetEquiv (n : ℕ)
    (p : Ideal (reeQuotientInversePolynomialRing n)) [p.IsMaximal]
    (P : p.primesOver (reeQuotientInverseNormalization n)) :
    DoubleCoset.Quotient (P.1.inertia (ReeMatrixGroup n) : Set (ReeMatrixGroup n))
      (matrixGroupBorel n).range ≃ p.primesOver (reeIntermediateInverseNormalization n) :=
  Ladic.quotientFiberEquiv
    (DoubleCoset.setoid (P.1.inertia (ReeMatrixGroup n) : Set (ReeMatrixGroup n))
      (matrixGroupBorel n).range) (reeIntermediateInverseFiberRepresentative n p P)
    (fun a b => (reeIntermediateInverseFiberRepresentative_eq_iff n p P a b).symm)
    (reeIntermediateInverseFiberRepresentative_surjective n p P)

def reeIntermediateInverseFiberInertiaCosetEquiv (n : ℕ)
    (p : Ideal (reeQuotientInversePolynomialRing n)) [p.IsMaximal]
    (P : p.primesOver (reeQuotientInverseNormalization n)) :
    Quotient (MulAction.orbitRel (P.1.inertia (ReeMatrixGroup n)) (ReeBorelCosets n)) ≃
      p.primesOver (reeIntermediateInverseNormalization n) :=
  (Ladic.doubleCosetOrbitEquiv (P.1.inertia (ReeMatrixGroup n))
    (matrixGroupBorel n).range).symm.trans (reeIntermediateInverseFiberDoubleCosetEquiv n p P)

theorem reeIntermediateInverseFiberInertiaCosetEquiv_mk (n : ℕ)
    (p : Ideal (reeQuotientInversePolynomialRing n)) [p.IsMaximal]
    (P : p.primesOver (reeQuotientInverseNormalization n)) (g : ReeMatrixGroup n) :
    reeIntermediateInverseFiberInertiaCosetEquiv n p P
      (Quotient.mk _ (g : ReeBorelCosets n)) =
        Ladic.galoisTowerFiberRepresentative (reeQuotientInversePolynomialRing n)
    (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n) (ReeMatrixGroup n) p P g := by
  have he := Ladic.doubleCosetOrbitEquiv_symm_mk
    (P.1.inertia (ReeMatrixGroup n)) (matrixGroupBorel n).range g
  exact (congrArg (reeIntermediateInverseFiberDoubleCosetEquiv n p P) he).trans
    (Ladic.quotientFiberEquiv_mk
      (DoubleCoset.setoid (P.1.inertia (ReeMatrixGroup n) : Set (ReeMatrixGroup n))
        (matrixGroupBorel n).range) (reeIntermediateInverseFiberRepresentative n p P)
      (fun a b => (reeIntermediateInverseFiberRepresentative_eq_iff n p P a b).symm)
      (reeIntermediateInverseFiberRepresentative_surjective n p P) g)

end Ree.RationalEquationField
