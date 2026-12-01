/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.KummerRootTransitionMap

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
universe u v w
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{w})
attribute [local irreducible] ringRootsOfUnitySheaf ringRootsOfUnitySectionsIso

theorem ringRootsOfUnityTransition_inclusion (ℓ r : ℕ) :
    ringRootsOfUnityTransition R ℓ r ≫ ringRootsOfUnityInclusion R (ℓ ^ r) =
      ringRootsOfUnityInclusion R (ℓ ^ (r + 1)) ≫ ringUnitsPower R ℓ := by
  apply ObjectProperty.hom_ext
  exact rootPowerSectionsMap_inclusion R.obj
    (ringRootsOfUnitySheaf R (ℓ ^ (r + 1))).obj (ringRootsOfUnitySheaf R (ℓ ^ r)).obj
    (ringUnitsSheaf R).obj ℓ r
    (ringRootsOfUnitySectionsIso R (ℓ ^ (r + 1))) (ringRootsOfUnitySectionsIso R (ℓ ^ r))
    (fun f z => ringRootsOfUnitySectionsIso_naturality_val R (ℓ ^ (r + 1)) f z)
    (fun f z => ringRootsOfUnitySectionsIso_naturality_val R (ℓ ^ r) f z)
    (fun U => Iso.refl (AddCommGrpCat.of (Additive (R.obj.obj U)ˣ)))
    (ringRootsOfUnityInclusion R (ℓ ^ (r + 1))).hom (ringRootsOfUnityInclusion R (ℓ ^ r)).hom
    (ringUnitsPower R ℓ).hom
    (ringRootsOfUnitySectionsIso_hom_val R (ℓ ^ (r + 1)))
    (ringRootsOfUnitySectionsIso_hom_val R (ℓ ^ r)) (fun _ _ => rfl)



end Ladic
