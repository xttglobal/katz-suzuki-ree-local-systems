/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleBaseChange
public import Ladic.LargeAbSheafPullback
public import Mathlib.AlgebraicGeometry.Sites.ElladicCohomology
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-! Exact abelian inverse image for every morphism of schemes, on the
small pro-etale sites. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

def proetaleAbInverseImage :
    Sheaf (ProEt.topology Y) Ab.{u+1} ⥤ Sheaf (ProEt.topology X) Ab.{u+1} :=
  (proetaleBaseChange f).sheafPullback Ab.{u+1} (ProEt.topology Y) (ProEt.topology X)

def proetaleAbInverseImageAdjunction :
    proetaleAbInverseImage f ⊣
      (proetaleBaseChange f).sheafPushforwardContinuous Ab.{u+1}
        (ProEt.topology Y) (ProEt.topology X) :=
  (proetaleBaseChange f).sheafAdjunctionContinuous Ab.{u+1}
    (ProEt.topology Y) (ProEt.topology X)

instance proetaleAbInverseImage_isLeftAdjoint : (proetaleAbInverseImage f).IsLeftAdjoint :=
  (proetaleAbInverseImageAdjunction f).isLeftAdjoint

instance proetaleAbInverseImage_preservesFiniteLimits :
    PreservesFiniteLimits (proetaleAbInverseImage f) := by
  haveI := largeAbLan_preservesFiniteLimits.{u+1,u} (proetaleBaseChange f)
  exact Functor.sheafPullbackConstruction.preservesFiniteLimits
    (proetaleBaseChange f) Ab.{u+1} (ProEt.topology Y) (ProEt.topology X)

instance proetaleAbInverseImage_preservesFiniteColimits :
    PreservesFiniteColimits (proetaleAbInverseImage f) := inferInstance

instance proetaleAbInverseImage_additive : (proetaleAbInverseImage f).Additive :=
  Functor.additive_of_preserves_binary_products _

end Ladic
