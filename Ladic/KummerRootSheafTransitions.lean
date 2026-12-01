/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.KummerRootPresheafTransitions

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
universe u v w
namespace Ladic
/-- The canonical constant-sheaf comparison is compatible with the Kummer
transitions, not merely an independent isomorphism at each level. -/
theorem largeProetaleConstantRootSheafMap_transition
    {K : Type u} [Field K] {X : Scheme.{u}} (f : X ⟶ Spec (.of K)) (ℓ r : ℕ) :
    (constantSheaf (ProEt.topology X) Ab.{u + 1}).map
        (liftedRootPowerTransition K ℓ r) ≫ largeProetaleConstantRootSheafMap f (ℓ ^ r) =
      largeProetaleConstantRootSheafMap f (ℓ ^ (r + 1)) ≫
        largeProetaleRootsOfUnityTransition X ℓ r :=
  transitionSquare_sheafify (ProEt.topology X)
    (largeProetaleConstantRootPresheafMap f (ℓ ^ (r + 1)))
    (largeProetaleConstantRootPresheafMap f (ℓ ^ r))
    ((Functor.const X.ProEtᵒᵖ).map (liftedRootPowerTransition K ℓ r))
    (largeProetaleRootsOfUnityTransition X ℓ r)
    (largeProetaleConstantRootPresheafMap_transition f ℓ r)

end Ladic
