/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleAbelianKanFiniteLimits
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.CategoryTheory.Functor.EpiMono
public import Mathlib.CategoryTheory.Limits.Constructions.EpiMono

/-! Additive-sheaf inverse image is exact on pro-etale sites for any
scheme morphism; its direct image therefore preserves injectives. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
variable {X Y : Scheme.{u}} (f : X ⟶ Y)
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

instance proetaleAbelianPullback_preservesFiniteLimits :
    PreservesFiniteLimits ((proetaleBaseChange f).sheafPullback Ab.{u+1}
      (ProEt.topology Y) (ProEt.topology X)) :=
  Functor.sheafPullbackConstruction.preservesFiniteLimits
    (proetaleBaseChange f) Ab.{u+1} (ProEt.topology Y) (ProEt.topology X)

instance proetaleAbelianPushforward_preservesInjectiveObjects :
    ((proetaleBaseChange f).sheafPushforwardContinuous Ab.{u+1}
      (ProEt.topology Y) (ProEt.topology X)).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    ((proetaleBaseChange f).sheafAdjunctionContinuous Ab.{u+1}
      (ProEt.topology Y) (ProEt.topology X))

end Ladic
