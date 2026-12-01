/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.FourierPhasePolynomial
public import Ladic.PrimeASCharacterPullback

@[expose] public section

/-! # The cubic Artin–Schreier character line of the Ree phase
This constructs a cubic-character factor and its inverse image under
specialization of the Fourier parameter. Frobenius trace and sign normalization
against a fixed published character are not asserted. The quadratic Kummer
factor and Fourier transform are separate constructions.
-/
namespace Ree
open Polynomial CategoryTheory AlgebraicGeometry Ladic
variable {K : Type} [CommRing K] [Nontrivial K] [CharP K 3]
  (ℓ : ℕ) [Fact ℓ.Prime]

noncomputable def fourierPhaseSheaf (n : ℕ) :
    SheafOfModules (coefficientRing (Spec (.of K[X][X])) (primeCoefficientField 3 ℓ)) :=
  primeASLadicSheaf 3 ℓ (fourierPhase n)

theorem fourierPhaseSheaf_isLisse (n : ℕ) :
    IsLisseOfRank (fourierPhaseSheaf (K := K) ℓ n) 1 := primeASLadicSheaf_isLisse 3 ℓ _

noncomputable def fourierFiberSheaf (n : ℕ) (t : K) :
    SheafOfModules (coefficientRing (Spec (.of K[X])) (primeCoefficientField 3 ℓ)) :=
  primeASLadicSheaf 3 ℓ (katzPoly n + C t * X)

theorem fourierFiberSheaf_isLisse (n : ℕ) (t : K) :
    IsLisseOfRank (fourierFiberSheaf ℓ n t) 1 := primeASLadicSheaf_isLisse 3 ℓ _

noncomputable def fourierParameterMap (t : K) : K[X][X] →+* K[X] :=
  Polynomial.mapRingHom (Polynomial.evalRingHom t)

noncomputable def fourierParameterMorphism (t : K) : Spec (.of K[X]) ⟶ Spec (.of K[X][X]) :=
  Spec.map (CommRingCat.ofHom (fourierParameterMap t))

noncomputable def fourierPhaseSheaf_parameterIso (n : ℕ) (t : K) :
    pullbackLiftedCoefficientModule (primeCoefficientField 3 ℓ)
      (fourierParameterMorphism t) (fourierPhaseSheaf ℓ n) ≅
    liftCoefficientModule (fourierFiberSheaf ℓ n t) := by
  letI : Algebra K[X][X] K[X] := (fourierParameterMap t).toAlgebra
  have e := primeASLadicSheaf_pullbackIso 3 (A := K[X][X]) (B := K[X]) ℓ
    (fourierPhase (K := K) n)
  change pullbackLiftedCoefficientModule (primeCoefficientField 3 ℓ)
      (fourierParameterMorphism t) (fourierPhaseSheaf ℓ n) ≅
    liftCoefficientModule (primeASLadicSheaf 3 ℓ
      ((fourierPhase (K := K) n).map (Polynomial.evalRingHom t))) at e
  rw [fourierPhase_specialize] at e
  exact e

end Ree
