/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CoefficientCartesianOpenBaseChange
public import Mathlib.CategoryTheory.Adjunction.Mates

@[expose] public section
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X Y V W : Scheme.{u}}
  (K : Type u) [CommRing K] [TopologicalSpace K] [IsTopologicalRing K]
  (g : W ⟶ V) (j' : W ⟶ X) (j : V ⟶ Y) (f : X ⟶ Y)
  [IsOpenImmersion j] [IsOpenImmersion j'] (h : IsPullback g j' j f)

/-- Canonical comparison from extension by zero of direct image to direct
image of extension by zero, obtained from the open base-change
isomorphism. Global invertibility needs a support argument. -/
noncomputable def largeCoefficientOpenExtensionPushforwardComparison :
    largeCoefficientPushforward K g ⋙ largeCoefficientOpenExtension K j ⟶
      largeCoefficientOpenExtension K j' ⋙ largeCoefficientPushforward K f :=
  ((mateEquiv (largeCoefficientOpenExtensionAdjunction K j')
    (largeCoefficientOpenExtensionAdjunction K j)).symm
      (TwoSquare.mk _ _ _ _
        (largeCoefficientOpenRestrictionPushforwardIso K g j' j f h).inv)).natTrans

/-- The canonical support comparison is already invertible on the open
part, by the two fully faithful extension-by-zero adjunctions. -/
theorem largeCoefficientOpenExtensionPushforwardComparison_open_isIso
    (M : SheafOfModules.{u + 1} (largeCoefficientRing W K)) :
    IsIso ((largeCoefficientOpenRestriction K j).map
      ((largeCoefficientOpenExtensionPushforwardComparison K g j' j f h).app M)) := by
  let e := largeCoefficientOpenRestrictionPushforwardIso K g j' j f h
  let α := TwoSquare.mk _ _ _ _ e.inv
  have hu := unit_mateEquiv_symm (largeCoefficientOpenExtensionAdjunction K j')
    (largeCoefficientOpenExtensionAdjunction K j) α M
  change (largeCoefficientPushforward K g).map
      ((largeCoefficientOpenExtensionAdjunction K j').unit.app M) ≫
        e.inv.app ((largeCoefficientOpenExtension K j').obj M) =
    (largeCoefficientOpenExtensionAdjunction K j).unit.app
      ((largeCoefficientPushforward K g).obj M) ≫
        (largeCoefficientOpenRestriction K j).map
          ((largeCoefficientOpenExtensionPushforwardComparison K g j' j f h).app M) at hu
  haveI : IsIso ((largeCoefficientOpenExtensionAdjunction K j).unit.app
      ((largeCoefficientPushforward K g).obj M) ≫
        (largeCoefficientOpenRestriction K j).map
          ((largeCoefficientOpenExtensionPushforwardComparison K g j' j f h).app M)) := by
    rw [← hu]
    infer_instance
  exact (isIso_comp_left_iff
    ((largeCoefficientOpenExtensionAdjunction K j).unit.app
      ((largeCoefficientPushforward K g).obj M))
    ((largeCoefficientOpenRestriction K j).map
      ((largeCoefficientOpenExtensionPushforwardComparison K g j' j f h).app M))).mp inferInstance

end Ladic
