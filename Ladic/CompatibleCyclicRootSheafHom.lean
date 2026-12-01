/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CompatibleCyclicRootSheafIso

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic

attribute [local irreducible] largeProetaleConstantRootSheafIso
  liftedCompatibleRootCoordinate largeProetaleConstantRootSheafMap

/-- The finite-level isomorphism uses the canonical constant-root map,
after the specified compatible primitive-root coordinate. -/
theorem compatibleCyclicRootSheafIso_hom
    {K : Type u} [Field K] [IsSepClosed K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) (ℓ : ℕ) (hℓ : 0 < ℓ) (hunit : IsUnit (ℓ : K)) (r : ℕ) :
    (compatibleCyclicRootSheafIso f ℓ hℓ hunit r).hom =
      (constantSheaf (ProEt.topology X) Ab.{u + 1}).map
          (liftedCompatibleRootCoordinate K ℓ hℓ hunit r).toAddCommGrpIso.hom ≫
        largeProetaleConstantRootSheafMap f (ℓ ^ r) := by
  let e : AddCommGrpCat.of (ULift.{u + 1} (ZMod (ℓ ^ r))) ≅
      AddCommGrpCat.of (ULift.{u + 1} (Additive (rootsOfUnity (ℓ ^ r) K))) :=
    (liftedCompatibleRootCoordinate K ℓ hℓ hunit r).toAddCommGrpIso
  exact congrArg
    (fun g : (constantSheaf (ProEt.topology X) Ab.{u + 1}).obj
        (AddCommGrpCat.of (ULift.{u + 1} (Additive (rootsOfUnity (ℓ ^ r) K)))) ⟶
          largeProetaleRootsOfUnity X (ℓ ^ r) =>
      (constantSheaf (ProEt.topology X) Ab.{u + 1}).map e.hom ≫ g)
    (largeProetaleConstantRootSheafIso_hom f (ℓ ^ r) (pow_pos hℓ r)
      (by simpa only [Nat.cast_pow] using hunit.pow r))

end Ladic
