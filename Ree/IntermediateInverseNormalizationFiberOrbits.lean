/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.InverseNormalizationBorelInertia
public import Ree.IntermediateInverseNormalizationClosedFiber
public import Mathlib.Data.Setoid.Basic
public import Ladic.InvariantTowerFiber

/-! Inverse-target normalization specialization.
 Primes in the intermediate normalization are precisely Borel orbits
of primes in the full normalization. The restriction map is the
contraction of ideals along the normalization inclusion. -/

@[expose] public noncomputable section
set_option backward.defeqAttrib.useBackward true
namespace Ree.RationalEquationField
open scoped Pointwise

instance reeInverseNormalizationTower_faithful (n : ℕ) :
    FaithfulSMul (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n) :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (reeIntermediateInverseNormalizationToFull_injective n)

instance reeInverseNormalizationBorel_middleComm (n : ℕ) :
    SMulCommClass (BorelGroup n) (reeIntermediateInverseNormalization n)
      (reeQuotientInverseNormalization n) := (reeInverseNormalizationBorel_galois n).commutes

instance reeInverseNormalizationBorel_middleInvariant (n : ℕ) :
    Algebra.IsInvariant (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n)
      (BorelGroup n) := (reeInverseNormalizationBorel_galois n).isInvariant

instance reeInverseNormalizationTower_integral (n : ℕ) :
    Algebra.IsIntegral (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n) :=
  Algebra.IsIntegral.of_finite (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n)

instance reeInverseNormalization_matrixQuotientComm (n : ℕ) :
    SMulCommClass (ReeMatrixGroup n) (reeQuotientInversePolynomialRing n)
      (reeQuotientInverseNormalization n) := (reeQuotientInverseNormalization_galoisGroup n).commutes

instance reeInverseNormalizationBorel_quotientComm (n : ℕ) :
    SMulCommClass (BorelGroup n) (reeQuotientInversePolynomialRing n)
      (reeQuotientInverseNormalization n) where
  smul_comm b a x := by
    change (matrixGroupBorel n b : ReeMatrixGroup n) • (a • x) =
      a • ((matrixGroupBorel n b : ReeMatrixGroup n) • x)
    exact smul_comm (matrixGroupBorel n b : ReeMatrixGroup n) a x

def reeInverseNormalizationFiberRestriction (n : ℕ)
    (p : Ideal (reeQuotientInversePolynomialRing n)) :
    p.primesOver (reeQuotientInverseNormalization n) →
      p.primesOver (reeIntermediateInverseNormalization n) :=
  Ladic.invariantTowerFiberRestriction (reeQuotientInversePolynomialRing n)
    (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n) p

theorem reeInverseNormalizationFiberRestriction_surjective (n : ℕ)
    (p : Ideal (reeQuotientInversePolynomialRing n)) :
    Function.Surjective (reeInverseNormalizationFiberRestriction n p) :=
  Ladic.invariantTowerFiberRestriction_surjective (reeQuotientInversePolynomialRing n)
    (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n) p

theorem reeInverseNormalizationFiberRestriction_eq_iff (n : ℕ)
    (p : Ideal (reeQuotientInversePolynomialRing n))
    (P Q : p.primesOver (reeQuotientInverseNormalization n)) :
    reeInverseNormalizationFiberRestriction n p P = reeInverseNormalizationFiberRestriction n p Q ↔
      ∃ b : BorelGroup n, b • P = Q :=
  Ladic.invariantTowerFiberRestriction_eq_iff (reeQuotientInversePolynomialRing n)
    (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n) (BorelGroup n) p P Q

theorem reeInverseNormalizationFiberRestriction_orbitRel (n : ℕ)
    (p : Ideal (reeQuotientInversePolynomialRing n)) :
    MulAction.orbitRel (BorelGroup n) (p.primesOver (reeQuotientInverseNormalization n)) =
      Setoid.ker (reeInverseNormalizationFiberRestriction n p) := by
  apply Setoid.ext
  intro P Q
  change (∃ b : BorelGroup n, b • Q = P) ↔
    reeInverseNormalizationFiberRestriction n p P = reeInverseNormalizationFiberRestriction n p Q
  exact (reeInverseNormalizationFiberRestriction_eq_iff n p Q P).symm.trans eq_comm

def reeIntermediateInverseFiberBorelOrbitEquiv (n : ℕ)
    (p : Ideal (reeQuotientInversePolynomialRing n)) :
    Quotient (MulAction.orbitRel (BorelGroup n)
      (p.primesOver (reeQuotientInverseNormalization n))) ≃
      p.primesOver (reeIntermediateInverseNormalization n) :=
  (Quotient.congrRight (fun P Q =>
    Setoid.ext_iff.mp (reeInverseNormalizationFiberRestriction_orbitRel n p) P Q)).trans
    (Setoid.quotientKerEquivOfSurjective (reeInverseNormalizationFiberRestriction n p)
      (reeInverseNormalizationFiberRestriction_surjective n p))

theorem reeIntermediateInverseFiberBorelOrbitEquiv_mk (n : ℕ)
    (p : Ideal (reeQuotientInversePolynomialRing n))
    (P : p.primesOver (reeQuotientInverseNormalization n)) :
    reeIntermediateInverseFiberBorelOrbitEquiv n p (Quotient.mk _ P) =
      reeInverseNormalizationFiberRestriction n p P := rfl

end Ree.RationalEquationField
