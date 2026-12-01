/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CompatibleCyclicRootSheafHom
public import Ladic.MappedTransitionSquare
public import Ladic.KummerRootSheafTransitions

/-! The constant cyclic coefficient tower identifies with the Kummer
kernel-sheaf tower, including their transition maps. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic

attribute [local irreducible] compatibleCyclicRootSheafIso
  liftedCompatibleRootCoordinate largeProetaleConstantRootSheafMap
  largeProetaleRootsOfUnityTransition

/-- Compatibility at every adjacent level: cyclic reduction corresponds
to the ℓ-th power map on the root sheaves. -/
theorem compatibleCyclicRootSheafIso_transition
    {K : Type u} [Field K] [IsSepClosed K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) (ℓ : ℕ) (hℓ : 0 < ℓ) (hunit : IsUnit (ℓ : K)) (r : ℕ) :
    (constantSheaf (ProEt.topology X) Ab.{u + 1}).map (liftedZmodPowerReduction.{u} ℓ r) ≫
        (compatibleCyclicRootSheafIso f ℓ hℓ hunit r).hom =
      (compatibleCyclicRootSheafIso f ℓ hℓ hunit (r + 1)).hom ≫
        largeProetaleRootsOfUnityTransition X ℓ r :=
  mappedTransitionSquare_of_comparison_formulas
    (constantSheaf (ProEt.topology X) Ab.{u + 1})
    (liftedZmodPowerReduction.{u} ℓ r) (liftedRootPowerTransition K ℓ r)
    (liftedCompatibleRootCoordinate K ℓ hℓ hunit (r + 1)).toAddCommGrpIso.hom
    (liftedCompatibleRootCoordinate K ℓ hℓ hunit r).toAddCommGrpIso.hom
    (largeProetaleConstantRootSheafMap f (ℓ ^ (r + 1)))
    (largeProetaleConstantRootSheafMap f (ℓ ^ r))
    (largeProetaleRootsOfUnityTransition X ℓ r)
    (compatibleCyclicRootSheafIso f ℓ hℓ hunit (r + 1)).hom
    (compatibleCyclicRootSheafIso f ℓ hℓ hunit r).hom
    (compatibleCyclicRootSheafIso_hom f ℓ hℓ hunit (r + 1))
    (compatibleCyclicRootSheafIso_hom f ℓ hℓ hunit r)
    (liftedCompatibleRootCoordinate_transition K ℓ hℓ hunit r)
    (largeProetaleConstantRootSheafMap_transition f ℓ r)

end Ladic
