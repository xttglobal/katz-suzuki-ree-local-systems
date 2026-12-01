/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CompatibleRootCoordinatesLift
public import Ladic.ProetaleConstantRootSheaf

/-! Finite cyclic coefficient isomorphisms chosen from one compatible
primitive-root tower, rather than independent choices at each level. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic

/-- The finite-level cyclic/Kummer coefficient isomorphism using the
compatible primitive root at level r. -/
def compatibleCyclicRootSheafIso
    {K : Type u} [Field K] [IsSepClosed K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) (ℓ : ℕ) (hℓ : 0 < ℓ) (hunit : IsUnit (ℓ : K)) (r : ℕ) :
    (constantSheaf (ProEt.topology X) Ab.{u + 1}).obj
      (AddCommGrpCat.of (ULift.{u + 1} (ZMod (ℓ ^ r)))) ≅
        largeProetaleRootsOfUnity X (ℓ ^ r) :=
  (constantSheaf (ProEt.topology X) Ab.{u + 1}).mapIso
    (liftedCompatibleRootCoordinate K ℓ hℓ hunit r).toAddCommGrpIso ≪≫
      largeProetaleConstantRootSheafIso f (ℓ ^ r) (pow_pos hℓ r)
        (by simpa only [Nat.cast_pow] using hunit.pow r)

end Ladic
