/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.IntermediateNormalizationFiberOrbits
public import Ree.IntermediateGeometricRamification
public import Ladic.DoubleCosetOrbitEquivalence

/-! The intermediate closed fiber is the inertia-orbit set on the Borel
cosets. The representative g is sent to the contraction of g⁻¹P;
inversion fixes the left/right double-coset convention. -/

@[expose] public noncomputable section
set_option backward.defeqAttrib.useBackward true
namespace Ree.RationalEquationField
open scoped Pointwise

instance reeNormalization_matrixIdealSMul (n : ℕ) :
    SMul (ReeMatrixGroup n) (Ideal (reeQuotientNormalization n)) :=
  (Ideal.pointwiseDistribMulAction (M := ReeMatrixGroup n)
    (R := reeQuotientNormalization n)).toSMul

instance reeNormalization_borelIdealAction (n : ℕ) :
    MulAction (BorelGroup n) (Ideal (reeQuotientNormalization n)) :=
  (Ideal.pointwiseDistribMulAction (M := BorelGroup n)
    (R := reeQuotientNormalization n)).toMulAction

instance reeNormalization_borelIdealSMul (n : ℕ) :
    SMul (BorelGroup n) (Ideal (reeQuotientNormalization n)) :=
  (reeNormalization_borelIdealAction n).toSMul

theorem reeNormalizationBorel_ringAction_eq (n : ℕ) (b : BorelGroup n) :
    MulSemiringAction.toRingHom (BorelGroup n) (reeQuotientNormalization n) b =
      MulSemiringAction.toRingHom (ReeMatrixGroup n) (reeQuotientNormalization n)
        (matrixGroupBorel n b) := by
  apply RingHom.ext
  intro x
  apply Subtype.ext
  change matrixFieldAction n (matrixGroupBorel n b) (x : embeddedField n) =
    matrixFieldAction n (matrixGroupBorel n b) (x : embeddedField n)
  rfl

theorem reeNormalizationBorel_idealAction_eq (n : ℕ) (b : BorelGroup n)
    (J : Ideal (reeQuotientNormalization n)) :
    b • J = (matrixGroupBorel n b : ReeMatrixGroup n) • J := by
  change J.map (MulSemiringAction.toRingHom (BorelGroup n) (reeQuotientNormalization n) b) =
    J.map (MulSemiringAction.toRingHom (ReeMatrixGroup n) (reeQuotientNormalization n)
      (matrixGroupBorel n b))
  exact congrArg (fun f : reeQuotientNormalization n →+* reeQuotientNormalization n => J.map f)
    (reeNormalizationBorel_ringAction_eq n b)

def reeIntermediateFiberRepresentative (n : ℕ)
    (p : Ideal (reeQuotientPolynomialRing n))
    (P : p.primesOver (reeQuotientNormalization n)) (g : ReeMatrixGroup n) :
    p.primesOver (reeIntermediateNormalization n) :=
  Ladic.galoisTowerFiberRepresentative (reeQuotientPolynomialRing n)
    (reeIntermediateNormalization n) (reeQuotientNormalization n) (ReeMatrixGroup n) p P g

theorem reeIntermediateFiberRepresentative_surjective (n : ℕ)
    (p : Ideal (reeQuotientPolynomialRing n))
    (P : p.primesOver (reeQuotientNormalization n)) :
    Function.Surjective (reeIntermediateFiberRepresentative n p P) :=
  Ladic.galoisTowerFiberRepresentative_surjective (reeQuotientPolynomialRing n)
    (reeIntermediateNormalization n) (reeQuotientNormalization n) (ReeMatrixGroup n) p P

theorem reeIntermediateFiberRepresentative_eq_iff (n : ℕ)
    (p : Ideal (reeQuotientPolynomialRing n)) [p.IsMaximal]
    (P : p.primesOver (reeQuotientNormalization n)) (a b : ReeMatrixGroup n) :
    reeIntermediateFiberRepresentative n p P a = reeIntermediateFiberRepresentative n p P b ↔
      DoubleCoset.setoid (P.1.inertia (ReeMatrixGroup n) : Set (ReeMatrixGroup n))
        (matrixGroupBorel n).range a b := by
  letI : P.1.IsPrime := P.property.1
  letI : P.1.LiesOver p := P.property.2
  have hI := reeQuotientNormalization_inertia_eq_stabilizer n p P.1
  have he := congrArg (fun J : Subgroup (ReeMatrixGroup n) =>
    DoubleCoset.setoid (J : Set (ReeMatrixGroup n)) (matrixGroupBorel n).range a b) hI
  exact (Ladic.galoisTowerFiberRepresentative_eq_iff (reeQuotientPolynomialRing n)
    (reeIntermediateNormalization n) (reeQuotientNormalization n)
    (H := BorelGroup n) (G := ReeMatrixGroup n)
    (matrixGroupBorel n) (reeNormalizationBorel_idealAction_eq n) p P a b).trans (Iff.of_eq he).symm

def reeIntermediateFiberDoubleCosetEquiv (n : ℕ)
    (p : Ideal (reeQuotientPolynomialRing n)) [p.IsMaximal]
    (P : p.primesOver (reeQuotientNormalization n)) :
    DoubleCoset.Quotient (P.1.inertia (ReeMatrixGroup n) : Set (ReeMatrixGroup n))
      (matrixGroupBorel n).range ≃ p.primesOver (reeIntermediateNormalization n) :=
  Ladic.quotientFiberEquiv
    (DoubleCoset.setoid (P.1.inertia (ReeMatrixGroup n) : Set (ReeMatrixGroup n))
      (matrixGroupBorel n).range) (reeIntermediateFiberRepresentative n p P)
    (fun a b => (reeIntermediateFiberRepresentative_eq_iff n p P a b).symm)
    (reeIntermediateFiberRepresentative_surjective n p P)

def reeIntermediateFiberInertiaCosetEquiv (n : ℕ)
    (p : Ideal (reeQuotientPolynomialRing n)) [p.IsMaximal]
    (P : p.primesOver (reeQuotientNormalization n)) :
    Quotient (MulAction.orbitRel (P.1.inertia (ReeMatrixGroup n)) (ReeBorelCosets n)) ≃
      p.primesOver (reeIntermediateNormalization n) :=
  (Ladic.doubleCosetOrbitEquiv (P.1.inertia (ReeMatrixGroup n))
    (matrixGroupBorel n).range).symm.trans (reeIntermediateFiberDoubleCosetEquiv n p P)

theorem reeIntermediateFiberInertiaCosetEquiv_mk (n : ℕ)
    (p : Ideal (reeQuotientPolynomialRing n)) [p.IsMaximal]
    (P : p.primesOver (reeQuotientNormalization n)) (g : ReeMatrixGroup n) :
    reeIntermediateFiberInertiaCosetEquiv n p P
      (Quotient.mk _ (g : ReeBorelCosets n)) =
        Ladic.galoisTowerFiberRepresentative (reeQuotientPolynomialRing n)
    (reeIntermediateNormalization n) (reeQuotientNormalization n) (ReeMatrixGroup n) p P g := by
  have he := Ladic.doubleCosetOrbitEquiv_symm_mk
    (P.1.inertia (ReeMatrixGroup n)) (matrixGroupBorel n).range g
  exact (congrArg (reeIntermediateFiberDoubleCosetEquiv n p P) he).trans
    (Ladic.quotientFiberEquiv_mk
      (DoubleCoset.setoid (P.1.inertia (ReeMatrixGroup n) : Set (ReeMatrixGroup n))
        (matrixGroupBorel n).range) (reeIntermediateFiberRepresentative n p P)
      (fun a b => (reeIntermediateFiberRepresentative_eq_iff n p P a b).symm)
      (reeIntermediateFiberRepresentative_surjective n p P) g)

end Ree.RationalEquationField
