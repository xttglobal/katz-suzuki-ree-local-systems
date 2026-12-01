/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleBaseChange
public import Ladic.CoefficientCharacter

@[expose] public section

/-! Base change of a deck action and its associated character sheaf.
These constructions are independent of any particular torsor or characteristic. -/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u v
namespace Ladic
variable {X Y : Scheme.{u}} (f : X ⟶ Y)
  {G : Type*} [Group G] {U : Y.ProEt}

noncomputable def torsorBaseChangedDeckAction (a : G →* Aut U) :
    G →* Aut ((proetaleBaseChange f).obj U) :=
  (Functor.mapAut U (proetaleBaseChange f)).comp a

noncomputable def torsorBaseChangedCharacterSheaf
    {K : Type v} [CommRing K] [TopologicalSpace K] [IsTopologicalRing K]
    [Finite G] (a : G →* Aut U) (χ : G →* Kˣ) :
    SheafOfModules.{max u v} (coefficientRing X K) :=
  characterSheaf (torsorBaseChangedDeckAction f a) χ

end Ladic
