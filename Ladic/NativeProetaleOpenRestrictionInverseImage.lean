/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeProetaleWeaklyEtaleAbelianRestrictionExact
import Ladic.ProetaleAbInverseImage
import Ladic.ProetaleOpenExtension
import Mathlib.CategoryTheory.Adjunction.Opposites
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Adjunction.Restrict

/-! Open restriction equals the inverse image, by adjunctions on the
sites and sheaf categories. This is the input for comparing Ext scheme
pullback with the Mayer-Vietoris restriction. -/
noncomputable section
namespace Ladic
open CategoryTheory CategoryTheory.Limits Opposite
  AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]

def nativeProetaleComposeBaseChangeAdjunction :
    proetaleCompose j ⊣ proetaleBaseChange j := by
  change MorphismProperty.Over.map ⊤ (inferInstance : WeaklyEtale j) ⊣
    MorphismProperty.Over.pullback (@WeaklyEtale) ⊤ j
  exact MorphismProperty.Over.mapPullbackAdj (@WeaklyEtale) ⊤ j inferInstance trivial

def nativeProetaleRestrictionDirectImageAdjunction :
    nativeProetaleAbelianRestrictionFunctor (ProEt.mk j) ⊣
      (proetaleBaseChange j).sheafPushforwardContinuous Ab.{u+1}
        (ProEt.topology X) (ProEt.topology Y) :=
  ((nativeProetaleComposeBaseChangeAdjunction j).op.whiskerLeft Ab.{u+1}).restrictFullyFaithful
      (fullyFaithfulSheafToPresheaf (ProEt.topology X) Ab.{u+1})
      (fullyFaithfulSheafToPresheaf (ProEt.topology Y) Ab.{u+1})
      (Iso.refl _) (Iso.refl _)

def nativeProetaleRestrictionInverseImageIso :
    proetaleAbInverseImage j ≅ nativeProetaleAbelianRestrictionFunctor (ProEt.mk j) :=
  Adjunction.leftAdjointUniq (proetaleAbInverseImageAdjunction j)
    (nativeProetaleRestrictionDirectImageAdjunction j)

def nativeProetaleOpenRestrictionInverseImageIso :
    proetaleAbInverseImage j ≅ proetaleOpenRestriction j :=
  nativeProetaleRestrictionInverseImageIso j ≪≫
    (nativeProetaleAbelianRestrictionSliceIso (ProEt.mk j)).symm

end Ladic
