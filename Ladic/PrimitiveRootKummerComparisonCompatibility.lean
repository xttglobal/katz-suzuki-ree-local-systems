/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.PrimitiveRootKummerComparisonData
public import Ladic.CompatibleCyclicRootSheafIso
import all Ladic.PrimitiveRootKummerComparisonData

public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme

private theorem primitiveRootKummerIso_eq_proof
    {K : Type u} [Field K] [IsSepClosed K] {X : Scheme.{u}}
    (b : X ⟶ Spec (.of K)) (ℓ : ℕ) (hℓ : 0 < ℓ)
    (hunit : IsUnit (ℓ : K)) (r : ℕ) :
    primitiveRootKummerIso K ℓ hℓ hunit r b =
      compatibleCyclicRootSheafIso b ℓ hℓ hunit r := by rfl

theorem primitiveRootKummerIso_eq
    {K : Type u} [Field K] [IsSepClosed K] {X : Scheme.{u}}
    (b : X ⟶ Spec (.of K)) (ℓ : ℕ) (hℓ : 0 < ℓ)
    (hunit : IsUnit (ℓ : K)) (r : ℕ) :
    primitiveRootKummerIso K ℓ hℓ hunit r b =
      compatibleCyclicRootSheafIso b ℓ hℓ hunit r :=
  primitiveRootKummerIso_eq_proof b ℓ hℓ hunit r

end Ladic
