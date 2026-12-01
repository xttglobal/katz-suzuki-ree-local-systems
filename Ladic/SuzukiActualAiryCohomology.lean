/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.SuzukiActualAiryFamily
import Ladic.AffineLineCompactification
import Ladic.CompactifiedCharacterSummand

/-! A specified-compactification cohomology object for the Suzuki Airy
phase. The proper ambient is the projective line over the parameter ring.
This defines j! followed by R¹p* with continuous coefficient modules. -/
noncomputable section
namespace Suzuki
open Polynomial CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme Ladic
variable {K : Type} [Field K] [CharP K 2]

def actualAiryProjection : Spec (.of (K[X][X])) ⟶ Spec (.of (K[X])) :=
  Spec.map (CommRingCat.ofHom (Polynomial.C : K[X] →+* K[X][X]))

def actualAiryCompactification : ProetaleCompactification (actualAiryProjection (K := K)) :=
  affineLineCompactification K[X]

def actualAirySpecifiedCohomology (n ℓ : ℕ) [Fact ℓ.Prime] :=
  (smallRelativeCompactificationCohomologyFunctor (K := fourthCoefficientField ℓ)
    (actualAiryProjection (K := K)) (actualAiryCompactification (K := K)) 1).obj
      (actualAiryCharacterSheaf (K := K) n ℓ)

/-- The cohomology object is the inverse-character summand of cohomology of
its Witt covering module, via split averaging. -/
def actualAirySpecifiedCohomology_characterIso (n ℓ : ℕ) [Fact ℓ.Prime] :
    actualAirySpecifiedCohomology (K := K) n ℓ ≅
      additiveCharacterSummand
        (wittProetaleAction (actualAiryFamilyPhase (K := K) n))
        (fourthCoefficientCharacter ℓ)
        (smallRelativeCompactificationCohomologyFunctor (K := fourthCoefficientField ℓ)
          (actualAiryProjection (K := K)) (actualAiryCompactification (K := K)) 1) :=
  relativeCompactificationCharacterIso
    (wittProetaleAction (actualAiryFamilyPhase (K := K) n))
    (fourthCoefficientCharacter ℓ) (actualAiryProjection (K := K))
    (actualAiryCompactification (K := K)) 1

end Suzuki
