/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.OpenExtension
public import Ladic.ProetaleSliceEquivalence
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

@[expose] public section

/-! # Exact extension by zero on the small pro-étale sites

An open immersion defines a subterminal object of the base site. The proved
slice-site equivalence transports extension by zero to the open subscheme. No
exactness or adjunction is assumed in this specialization. The derived functor
uses chosen derived-category localizations, as in Mathlib.
-/

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u w
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Ladic
variable {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]

theorem proetaleOpen_isSubterminal : IsSubterminal (ProEt.mk j) := by
  intro V f g
  apply MorphismProperty.Over.Hom.ext
  apply (cancel_mono j).mp
  exact (MorphismProperty.Over.w f).trans (MorphismProperty.Over.w g).symm

noncomputable def proetaleOpenExtension :
    Sheaf (ProEt.topology Y) Ab.{u + 1} ⥤ Sheaf (ProEt.topology X) Ab.{u + 1} :=
  (proetaleSliceSheafEquivalence (ProEt.mk j) Ab.{u + 1}).inverse ⋙
    openExtensionSheafFunctor.{u + 1,u,u + 1} (ProEt.mk j) (proetaleOpen_isSubterminal j) (ProEt.topology X)

noncomputable def proetaleOpenRestriction :
    Sheaf (ProEt.topology X) Ab.{u + 1} ⥤ Sheaf (ProEt.topology Y) Ab.{u + 1} :=
  (ProEt.topology X).overPullback Ab.{u + 1} (ProEt.mk j) ⋙
    (proetaleSliceSheafEquivalence (ProEt.mk j) Ab.{u + 1}).functor

noncomputable def proetaleOpenExtensionAdjunction :
    proetaleOpenExtension j ⊣ proetaleOpenRestriction j :=
  (proetaleSliceSheafEquivalence (ProEt.mk j) Ab.{u + 1}).symm.toAdjunction.comp
    (openExtensionSheafAdjunction.{u + 1,u,u + 1} (ProEt.mk j) (proetaleOpen_isSubterminal j) (ProEt.topology X))

instance proetaleOpenExtension_isLeftAdjoint : (proetaleOpenExtension j).IsLeftAdjoint :=
  (proetaleOpenExtensionAdjunction j).isLeftAdjoint

instance proetaleOpenExtension_additive : (proetaleOpenExtension j).Additive := by
  haveI : (proetaleSliceSheafEquivalence (ProEt.mk j) Ab.{u + 1}).inverse.Additive :=
    { map_add := by intros; rfl }
  unfold proetaleOpenExtension
  infer_instance

instance proetaleOpenExtension_preservesFiniteLimits :
    PreservesFiniteLimits (proetaleOpenExtension j) :=
  comp_preservesFiniteLimits _ _

instance proetaleOpenExtension_preservesHomology :
    (proetaleOpenExtension j).PreservesHomology := by infer_instance

/-- The proved exact open extension induces the corresponding functor on
derived categories. -/
noncomputable def proetaleOpenExtensionDerived
    [HasDerivedCategory.{w} (Sheaf (ProEt.topology Y) Ab.{u + 1})]
    [HasDerivedCategory.{w} (Sheaf (ProEt.topology X) Ab.{u + 1})] :
    DerivedCategory (Sheaf (ProEt.topology Y) Ab.{u + 1}) ⥤
      DerivedCategory (Sheaf (ProEt.topology X) Ab.{u + 1}) :=
  (proetaleOpenExtension j).mapDerivedCategory

noncomputable def proetaleOpenExtensionRestrictionIso (F : Sheaf (ProEt.topology Y) Ab.{u + 1}) :
    (proetaleOpenRestriction j).obj ((proetaleOpenExtension j).obj F) ≅ F :=
  (proetaleSliceSheafEquivalence (ProEt.mk j) Ab.{u + 1}).functor.mapIso
    (openExtensionSheafRestrictionIso.{u + 1,u,u + 1} (ProEt.mk j) (proetaleOpen_isSubterminal j)
      (ProEt.topology X)
      ((proetaleSliceSheafEquivalence (ProEt.mk j) Ab.{u + 1}).inverse.obj F)) ≪≫
    (proetaleSliceSheafEquivalence (ProEt.mk j) Ab.{u + 1}).counitIso.app F

end Ladic
