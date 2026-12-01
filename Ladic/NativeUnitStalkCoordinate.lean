/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.CategoryTheory.Limits.Preserves.Limits

/-! The additive stalk of the structure module is the additive group of
the scheme's local ring, compatibly with germs. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopCat Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def nativeCommRingToAb : CommRingCat.{u} ⥤ AddCommGrpCat.{u} :=
  forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat

instance nativeCommRingToAbPreservesFilteredColimits :
    PreservesFilteredColimits nativeCommRingToAb.{u} :=
  comp_preservesFilteredColimits (forget₂ CommRingCat RingCat) (forget₂ RingCat AddCommGrpCat)

def nativeUnitStalkCoordinate (X : Scheme.{u}) (x : X) :
    (Scheme.Modules.presheaf (X := X) (SheafOfModules.unit X.ringCatSheaf)).stalk x ≅
      AddCommGrpCat.of (X.presheaf.stalk x) :=
  (preservesColimitIso nativeCommRingToAb
    ((TopologicalSpace.OpenNhds.inclusion x).op ⋙ X.presheaf)).symm

theorem nativeUnitStalkCoordinate_germ (X : Scheme.{u}) (x : X)
    (U : X.Opens) (hx : x ∈ U) (r : Γ(X, U)) :
    (nativeUnitStalkCoordinate X x).hom
      ((Scheme.Modules.presheaf (X := X) (SheafOfModules.unit X.ringCatSheaf)).germ U x hx r) =
        X.presheaf.germ U x hx r := by
  exact congrArg (fun f : AddCommGrpCat.of Γ(X, U) ⟶ AddCommGrpCat.of (X.presheaf.stalk x) => f r)
    (ι_preservesColimitIso_inv nativeCommRingToAb
      ((TopologicalSpace.OpenNhds.inclusion x).op ⋙ X.presheaf) (.op ⟨U, hx⟩))

end Ladic
