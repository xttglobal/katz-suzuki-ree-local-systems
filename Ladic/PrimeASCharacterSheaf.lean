/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CharacterLocal
public import Ladic.PrimeCharacterField
public import Ladic.PrimeASCoefficientDescent

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
namespace Ladic

variable (p : ℕ) [Fact p.Prime] {A : Type} [CommRing A] [Nontrivial A] [CharP A p]
  (ℓ : ℕ) [Fact ℓ.Prime]

/-- The rank-one Artin–Schreier character sheaf with a chosen faithful prime-order
character over a concrete finite extension of Q_l. -/
noncomputable def primeASLadicSheaf (f : A) :
    SheafOfModules (coefficientRing (Spec (.of A)) (primeCoefficientField p ℓ)) :=
  characterSheaf (primeASProetaleAction p f) (primeCoefficientCharacter p ℓ)

noncomputable def primeASLadicSheaf_trivialization (f : A) :
    (primeASLadicSheaf p ℓ f).over (primeASProetaleObject p f) ≅
      SheafOfModules.unit
        ((coefficientRing (Spec (.of A)) (primeCoefficientField p ℓ)).over (primeASProetaleObject p f)) :=
  characterTrivialization (primeASProetaleAction p f) (primeCoefficientCharacter p ℓ)

theorem primeASLadicSheaf_isLisse (f : A) : IsLisseOfRank (primeASLadicSheaf p ℓ f) 1 :=
  characterSheaf_isLisse (primeASProetaleAction p f) (primeCoefficientCharacter p ℓ)
    (primeASProetaleObject_coversTop p f)

end Ladic
