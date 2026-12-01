/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.QuadraticKummerDescent
public import Ladic.CharacterLocal
public import Ladic.PrimeCharacterField

@[expose] public section

/-! # The quadratic Kummer line over the cubic coefficient field
The sign character has values in every characteristic-zero coefficient ring.
For Ree inputs it therefore uses the same finite field as the cubic line.
-/
namespace Ladic
open CategoryTheory AlgebraicGeometry

noncomputable def quadraticSignCharacter (K : Type*) [CommRing K] : ℤˣ →* Kˣ :=
  Units.map (Int.castRingHom K)

theorem quadraticSignCharacter_injective (K : Type*) [CommRing K] [CharZero K] :
    Function.Injective (quadraticSignCharacter K) := by
  intro u v h
  apply Units.ext
  apply Int.cast_injective (α := K)
  exact congrArg (fun w : Kˣ => (w : K)) h

theorem quadraticSignCharacter_neg_one (K : Type*) [CommRing K] :
    (quadraticSignCharacter K (-1) : K) = -1 := by
  change ((-1 : ℤ) : K) = -1
  simp

variable {A : Type} [CommRing A] [Nontrivial A] [CharP A 3] (ℓ : ℕ) [Fact ℓ.Prime]

noncomputable def quadraticKummerLadicSheaf (a : Aˣ) :
    SheafOfModules (coefficientRing (Spec (.of A)) (primeCoefficientField 3 ℓ)) :=
  characterSheaf (quadraticKummerProetaleAction a) (quadraticSignCharacter (primeCoefficientField 3 ℓ))

noncomputable def quadraticKummerLadicSheaf_trivialization (a : Aˣ) :
    (quadraticKummerLadicSheaf ℓ a).over (quadraticKummerProetaleObject a) ≅
      SheafOfModules.unit
        ((coefficientRing (Spec (.of A)) (primeCoefficientField 3 ℓ)).over (quadraticKummerProetaleObject a)) :=
  characterTrivialization (quadraticKummerProetaleAction a) (quadraticSignCharacter (primeCoefficientField 3 ℓ))

theorem quadraticKummerLadicSheaf_isLisse (a : Aˣ) : IsLisseOfRank (quadraticKummerLadicSheaf ℓ a) 1 :=
  characterSheaf_isLisse (quadraticKummerProetaleAction a) (quadraticSignCharacter (primeCoefficientField 3 ℓ))
    (quadraticKummerProetaleObject_coversTop a)
end Ladic
