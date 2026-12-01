/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.KummerConstantRootTransitions
public import Ladic.ProetaleRootTransitionMaps
public import Ladic.SheafTransitionSquares

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
universe u v w
namespace Ladic
/-- The large constant-root presheaf maps form a commuting square. -/
theorem largeProetaleConstantRootPresheafMap_transition
    {K : Type u} [Field K] {X : Scheme.{u}} (f : X ⟶ Spec (.of K)) (ℓ r : ℕ) :
    (Functor.const X.ProEtᵒᵖ).map (liftedRootPowerTransition K ℓ r) ≫
        largeProetaleConstantRootPresheafMap f (ℓ ^ r) =
      largeProetaleConstantRootPresheafMap f (ℓ ^ (r + 1)) ≫
        (largeProetaleRootsOfUnityTransition X ℓ r).hom := by
  let W := (Functor.whiskeringRight X.ProEtᵒᵖ Ab.{u} Ab.{u + 1}).obj
    AddCommGrpCat.uliftFunctor.{u + 1, u}
  have h := congrArg W.map (constantRootPresheafMap_transition (proetaleStructureRing X) K (proetaleStructureConstantMap f) ℓ r)
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at h
  exact transitionSquare_transport
    (W.map (proetaleConstantRootPresheafMap f (ℓ ^ (r + 1))))
    (W.map (proetaleConstantRootPresheafMap f (ℓ ^ r)))
    (W.map ((Functor.const X.ProEtᵒᵖ).map
      (AddCommGrpCat.ofHom (rootPowerTransition K ℓ r).toAdditive)))
    (W.map (proetaleRootsOfUnityTransition X ℓ r).hom) h
    ((sheafToPresheaf (ProEt.topology X) Ab.{u + 1}).mapIso
      (largeProetaleRootsOfUnityLiftIso X (ℓ ^ (r + 1))))
    ((sheafToPresheaf (ProEt.topology X) Ab.{u + 1}).mapIso
      (largeProetaleRootsOfUnityLiftIso X (ℓ ^ r)))


end Ladic
