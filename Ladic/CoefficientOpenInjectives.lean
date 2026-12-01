/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CoefficientOpenPullback
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

@[expose] public section

/-! Open inverse image preserves injectives because its left adjoint, extension
by zero, is exact. Kept separate from the higher-direct-image core. -/
open CategoryTheory AlgebraicGeometry
universe u
namespace Ladic
variable {X Y : Scheme.{u}} (K : Type u) [CommRing K]
  [TopologicalSpace K] [IsTopologicalRing K] (j : X ⟶ Y) [IsOpenImmersion j]

instance largeCoefficientOpenPullback_preservesInjectives :
    (largeCoefficientPullback K j).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (largeCoefficientOpenExtensionPullbackAdjunction K j)

instance largeCoefficientOpenPushforward_preservesInjectives :
    (largeCoefficientPushforward K j).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (largeCoefficientPullbackAdjunction K j)
end Ladic
