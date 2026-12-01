/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.QuadraticKummerCharacter
public import Ladic.PrimeASCharacterSheaf
public import Ree.PhaseDerivative
public import Mathlib.Algebra.Polynomial.Laurent

@[expose] public section

/-! # The two character lines of the Ree input on the multiplicative line
The coordinate of the Laurent polynomial ring is a unit. Its quadratic
Kummer line and the cubic line of the Ree polynomial have the same finite
l-adic coefficient field. Their tensor product and its extension by zero are
separate constructions.
-/
namespace Ree
open CategoryTheory AlgebraicGeometry Ladic
variable (K : Type) [CommRing K] [Nontrivial K] [CharP K 3]

instance multiplicativeLine_charP : CharP (LaurentPolynomial K) 3 :=
  charP_of_injective_algebraMap (FaithfulSMul.algebraMap_injective K (LaurentPolynomial K)) 3

noncomputable def multiplicativeCoordinate : (LaurentPolynomial K)ˣ where
  val := LaurentPolynomial.T 1
  inv := LaurentPolynomial.T (-1)
  val_inv := by rw [← LaurentPolynomial.T_add]; simp
  inv_val := by rw [← LaurentPolynomial.T_add]; simp

noncomputable def quadraticInputCover : Scheme := quadraticKummerCover (multiplicativeCoordinate K)
noncomputable def quadraticInputCoverMap : quadraticInputCover K ⟶ Spec (.of (LaurentPolynomial K)) :=
  quadraticKummerCoverMap (multiplicativeCoordinate K)

theorem quadraticInputCover_torsor :
    Surjective (quadraticInputCoverMap K) ∧ Etale (quadraticInputCoverMap K) ∧
      IsIso (quadraticKummerCoverTorsorMap (multiplicativeCoordinate K)) :=
  quadraticKummerCover_torsor (multiplicativeCoordinate K)

variable (ℓ : ℕ) [Fact ℓ.Prime]
noncomputable def quadraticInputSheaf :
    SheafOfModules (coefficientRing (Spec (.of (LaurentPolynomial K))) (primeCoefficientField 3 ℓ)) :=
  quadraticKummerLadicSheaf ℓ (multiplicativeCoordinate K)

theorem quadraticInputSheaf_isLisse : IsLisseOfRank (quadraticInputSheaf K ℓ) 1 :=
  quadraticKummerLadicSheaf_isLisse ℓ (multiplicativeCoordinate K)

noncomputable def cubicInputSheaf (n : ℕ) :
    SheafOfModules (coefficientRing (Spec (.of (LaurentPolynomial K))) (primeCoefficientField 3 ℓ)) :=
  primeASLadicSheaf 3 ℓ (Polynomial.toLaurent (katzPoly (k := K) n))

theorem cubicInputSheaf_isLisse (n : ℕ) : IsLisseOfRank (cubicInputSheaf K ℓ n) 1 :=
  primeASLadicSheaf_isLisse 3 ℓ _
end Ree
