/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.CharacterLocal
import Ladic.CharacterField
import Ladic.WittCoefficientDescent

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
namespace Ladic
open Suzuki

variable {A : Type} [CommRing A] [Nontrivial A] [CharP A 2]
  (ℓ : ℕ) [Fact ℓ.Prime]

/-- The rank-one AS-Witt character sheaf with a chosen faithful fourth-order
character over a concrete finite extension of Q_l. -/
noncomputable def wittLadicSheaf (f : W₂ A) :
    SheafOfModules (coefficientRing (Spec (.of A)) (fourthCoefficientField ℓ)) :=
  characterSheaf (wittProetaleAction f) (fourthCoefficientCharacter ℓ)

noncomputable def wittLadicSheaf_trivialization (f : W₂ A) :
    (wittLadicSheaf ℓ f).over (wittProetaleObject f) ≅
      SheafOfModules.unit
        ((coefficientRing (Spec (.of A)) (fourthCoefficientField ℓ)).over (wittProetaleObject f)) :=
  characterTrivialization (wittProetaleAction f) (fourthCoefficientCharacter ℓ)

theorem wittLadicSheaf_isLisse (f : W₂ A) : IsLisseOfRank (wittLadicSheaf ℓ f) 1 :=
  characterSheaf_isLisse (wittProetaleAction f) (fourthCoefficientCharacter ℓ)
    (wittProetaleObject_coversTop f)

end Ladic
