/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.QuadraticCharacterKernel
public import Ladic.CoefficientTensorFunctor
public import Ladic.AffineLineCompactification
public import Ree.ReeFullTensorDescent

@[expose] public noncomputable section

/-! The full local tensor input has its quadratic sign and cubic
character descriptions under the specified compactification functor. Both
factors are retained. The ambient objects are cohomology of covering
modules tensored with the other character line. Identification with the
proper auxiliary curve, and classical ℓ-adic comparison, remain separate. -/

open CategoryTheory Limits AlgebraicGeometry Ladic
namespace Ree
variable {K : Type} [Field K] [CharP K 3] (ℓ : ℕ) [Fact ℓ.Prime]

def reeLocalCoefficientCohomologyFunctor (i : ℕ) :
    SheafOfModules.{1}
        (largeCoefficientRing (Spec (.of (LaurentPolynomial K))) (primeCoefficientField 3 ℓ)) ⥤
      SheafOfModules.{1} (largeCoefficientRing (Spec (.of K)) (primeCoefficientField 3 ℓ)) :=
  largeCoefficientOpenExtension (primeCoefficientField 3 ℓ) (multiplicativeLineInclusion K) ⋙
    relativeCompactificationCohomologyFunctor (primeCoefficientField 3 ℓ) _
      (affineLineCompactification K) i

instance reeLocalCoefficientCohomologyFunctor_additive (i : ℕ) :
    (reeLocalCoefficientCohomologyFunctor (K := K) ℓ i).Additive := by
  unfold reeLocalCoefficientCohomologyFunctor
  infer_instance

/-- Keep the cubic line and vary the first factor before applying open
extension and higher direct image. -/
def reeQuadraticFactorCohomologyFunctor (n : ℕ) (s : Kˣ) (i : ℕ) :
    SheafOfModules
        (coefficientRing (Spec (.of (LaurentPolynomial K))) (primeCoefficientField 3 ℓ)) ⥤
      SheafOfModules.{1} (largeCoefficientRing (Spec (.of K)) (primeCoefficientField 3 ℓ)) :=
  coefficientTensorRightFunctor (localLaurentCubicSheaf ℓ n s) ⋙
    reeLocalCoefficientCohomologyFunctor ℓ i

instance reeQuadraticFactorCohomologyFunctor_additive (n : ℕ) (s : Kˣ) (i : ℕ) :
    (reeQuadraticFactorCohomologyFunctor ℓ n s i).Additive := by
  unfold reeQuadraticFactorCohomologyFunctor
  infer_instance

/-- Keep the quadratic line and vary the cubic factor. -/
def reeCubicFactorCohomologyFunctor (s : Kˣ) (i : ℕ) :
    SheafOfModules
        (coefficientRing (Spec (.of (LaurentPolynomial K))) (primeCoefficientField 3 ℓ)) ⥤
      SheafOfModules.{1} (largeCoefficientRing (Spec (.of K)) (primeCoefficientField 3 ℓ)) :=
  coefficientTensorLeftFunctor (localLaurentQuadraticSheaf ℓ s) ⋙
    reeLocalCoefficientCohomologyFunctor ℓ i

instance reeCubicFactorCohomologyFunctor_additive (s : Kˣ) (i : ℕ) :
    (reeCubicFactorCohomologyFunctor ℓ s i).Additive := by
  unfold reeCubicFactorCohomologyFunctor
  infer_instance

/-- The sign summand of the full local input, at every cohomological degree,
is the kernel of reflection plus identity on the covering-module
construction with the cubic coefficient line retained. -/
def localTensorCohomologySignIso (n : ℕ) (s : Kˣ) (i : ℕ) :
    (reeLocalCoefficientCohomologyFunctor (K := K) ℓ i).obj (localTensorSheaf ℓ n s) ≅
      kernel (additiveQuadraticReflection
        (quadraticKummerProetaleAction (laurentConstantUnit s * multiplicativeCoordinate K))
        (reeQuadraticFactorCohomologyFunctor ℓ n s i) + 𝟙 _) :=
  quadraticCharacterAdditiveKernelIso
    (quadraticKummerProetaleAction (laurentConstantUnit s * multiplicativeCoordinate K))
    (reeQuadraticFactorCohomologyFunctor ℓ n s i)

/-- The same full local input is the cubic character summand with the
quadratic coefficient line retained. -/
def localTensorCohomologyCubicIso (n : ℕ) (s : Kˣ) (i : ℕ) :
    (reeLocalCoefficientCohomologyFunctor (K := K) ℓ i).obj (localTensorSheaf ℓ n s) ≅
      additiveCharacterSummand
        (primeASProetaleAction 3 (Polynomial.toLaurent (descentPhase n (s : K))))
        (primeCoefficientCharacter 3 ℓ) (reeCubicFactorCohomologyFunctor ℓ s i) :=
  characterSheafAdditiveIso
    (primeASProetaleAction 3 (Polynomial.toLaurent (descentPhase n (s : K))))
    (primeCoefficientCharacter 3 ℓ) (reeCubicFactorCohomologyFunctor ℓ s i)

/-- The explicit inverse-character convention on the cubic summand. -/
theorem localTensorCubicSummand_character (n : ℕ) (s : Kˣ) (i : ℕ)
    (g : Multiplicative (ZMod 3)) :
    additiveCharacterSummandι
        (primeASProetaleAction 3 (Polynomial.toLaurent (descentPhase n (s : K))))
        (primeCoefficientCharacter 3 ℓ) (reeCubicFactorCohomologyFunctor ℓ s i) ≫
      (reeCubicFactorCohomologyFunctor ℓ s i).map
        (coveringGroupAction _ _
          (primeASProetaleAction 3 (Polynomial.toLaurent (descentPhase n (s : K)))) g).hom =
    additiveCharacterSummandι
        (primeASProetaleAction 3 (Polynomial.toLaurent (descentPhase n (s : K))))
        (primeCoefficientCharacter 3 ℓ) (reeCubicFactorCohomologyFunctor ℓ s i) ≫
      (reeCubicFactorCohomologyFunctor ℓ s i).map
        (coefficientScalar _ (↑(primeCoefficientCharacter 3 ℓ g)⁻¹ : primeCoefficientField 3 ℓ)) :=
  additiveCharacterSummand_character _ _ _ g

end Ree
