/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.NormalizationBorelInertia
public import Ree.IntermediateNormalizationClosedFiber
public import Mathlib.Data.Setoid.Basic
public import Ladic.InvariantTowerFiber

/-! Primes in the intermediate normalization are precisely Borel orbits
of primes in the full normalization. The restriction map is the
contraction of ideals along the normalization inclusion. -/

@[expose] public noncomputable section
set_option backward.defeqAttrib.useBackward true
namespace Ree.RationalEquationField
open scoped Pointwise

instance reeNormalizationTower_faithful (n : ℕ) :
    FaithfulSMul (reeIntermediateNormalization n) (reeQuotientNormalization n) :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (reeIntermediateNormalizationToFull_injective n)

instance reeNormalizationBorel_middleComm (n : ℕ) :
    SMulCommClass (BorelGroup n) (reeIntermediateNormalization n)
      (reeQuotientNormalization n) := (reeNormalizationBorel_galois n).commutes

instance reeNormalizationBorel_middleInvariant (n : ℕ) :
    Algebra.IsInvariant (reeIntermediateNormalization n) (reeQuotientNormalization n)
      (BorelGroup n) := (reeNormalizationBorel_galois n).isInvariant

instance reeNormalizationTower_integral (n : ℕ) :
    Algebra.IsIntegral (reeIntermediateNormalization n) (reeQuotientNormalization n) :=
  Algebra.IsIntegral.of_finite (reeIntermediateNormalization n) (reeQuotientNormalization n)

instance reeNormalization_matrixQuotientComm (n : ℕ) :
    SMulCommClass (ReeMatrixGroup n) (reeQuotientPolynomialRing n)
      (reeQuotientNormalization n) := (reeQuotientNormalization_galoisGroup n).commutes

instance reeNormalizationBorel_quotientComm (n : ℕ) :
    SMulCommClass (BorelGroup n) (reeQuotientPolynomialRing n)
      (reeQuotientNormalization n) where
  smul_comm b a x := by
    change (matrixGroupBorel n b : ReeMatrixGroup n) • (a • x) =
      a • ((matrixGroupBorel n b : ReeMatrixGroup n) • x)
    exact smul_comm (matrixGroupBorel n b : ReeMatrixGroup n) a x

def reeNormalizationFiberRestriction (n : ℕ)
    (p : Ideal (reeQuotientPolynomialRing n)) :
    p.primesOver (reeQuotientNormalization n) →
      p.primesOver (reeIntermediateNormalization n) :=
  Ladic.invariantTowerFiberRestriction (reeQuotientPolynomialRing n)
    (reeIntermediateNormalization n) (reeQuotientNormalization n) p

theorem reeNormalizationFiberRestriction_surjective (n : ℕ)
    (p : Ideal (reeQuotientPolynomialRing n)) :
    Function.Surjective (reeNormalizationFiberRestriction n p) :=
  Ladic.invariantTowerFiberRestriction_surjective (reeQuotientPolynomialRing n)
    (reeIntermediateNormalization n) (reeQuotientNormalization n) p

theorem reeNormalizationFiberRestriction_eq_iff (n : ℕ)
    (p : Ideal (reeQuotientPolynomialRing n))
    (P Q : p.primesOver (reeQuotientNormalization n)) :
    reeNormalizationFiberRestriction n p P = reeNormalizationFiberRestriction n p Q ↔
      ∃ b : BorelGroup n, b • P = Q :=
  Ladic.invariantTowerFiberRestriction_eq_iff (reeQuotientPolynomialRing n)
    (reeIntermediateNormalization n) (reeQuotientNormalization n) (BorelGroup n) p P Q

theorem reeNormalizationFiberRestriction_orbitRel (n : ℕ)
    (p : Ideal (reeQuotientPolynomialRing n)) :
    MulAction.orbitRel (BorelGroup n) (p.primesOver (reeQuotientNormalization n)) =
      Setoid.ker (reeNormalizationFiberRestriction n p) := by
  apply Setoid.ext
  intro P Q
  change (∃ b : BorelGroup n, b • Q = P) ↔
    reeNormalizationFiberRestriction n p P = reeNormalizationFiberRestriction n p Q
  exact (reeNormalizationFiberRestriction_eq_iff n p Q P).symm.trans eq_comm

def reeIntermediateFiberBorelOrbitEquiv (n : ℕ)
    (p : Ideal (reeQuotientPolynomialRing n)) :
    Quotient (MulAction.orbitRel (BorelGroup n)
      (p.primesOver (reeQuotientNormalization n))) ≃
      p.primesOver (reeIntermediateNormalization n) :=
  (Quotient.congrRight (fun P Q =>
    Setoid.ext_iff.mp (reeNormalizationFiberRestriction_orbitRel n p) P Q)).trans
    (Setoid.quotientKerEquivOfSurjective (reeNormalizationFiberRestriction n p)
      (reeNormalizationFiberRestriction_surjective n p))

theorem reeIntermediateFiberBorelOrbitEquiv_mk (n : ℕ)
    (p : Ideal (reeQuotientPolynomialRing n))
    (P : p.primesOver (reeQuotientNormalization n)) :
    reeIntermediateFiberBorelOrbitEquiv n p (Quotient.mk _ P) =
      reeNormalizationFiberRestriction n p P := rfl

end Ree.RationalEquationField
