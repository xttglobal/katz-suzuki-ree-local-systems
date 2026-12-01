/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.RootPowerSectionsMap
public import Ladic.KummerRootsSectionsNaturality

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
universe u v w
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{w})
attribute [local irreducible] ringRootsOfUnitySheaf ringRootsOfUnitySectionsIso

/-- The power transition on the categorical root sheaves. -/
def ringRootsOfUnityTransition (ℓ r : ℕ) :
    ringRootsOfUnitySheaf R (ℓ ^ (r + 1)) ⟶ ringRootsOfUnitySheaf R (ℓ ^ r) :=
  ObjectProperty.homMk (rootPowerSectionsMap R.obj
    (ringRootsOfUnitySheaf R (ℓ ^ (r + 1))).obj (ringRootsOfUnitySheaf R (ℓ ^ r)).obj ℓ r
    (ringRootsOfUnitySectionsIso R (ℓ ^ (r + 1))) (ringRootsOfUnitySectionsIso R (ℓ ^ r))
    (fun f z => ringRootsOfUnitySectionsIso_naturality_val R (ℓ ^ (r + 1)) f z)
    (fun f z => ringRootsOfUnitySectionsIso_naturality_val R (ℓ ^ r) f z))

end Ladic
