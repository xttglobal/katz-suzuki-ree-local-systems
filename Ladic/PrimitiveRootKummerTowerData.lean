/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.PrimitiveRootKummerComparisonData
public import Ladic.EllAdicFiniteConstantSystem
public import Ladic.ProetaleKummerTransitionData
import Ladic.PrimitiveRootKummerComparisonCompatibility
import Ladic.CompatibleCyclicRootSheafTower
import Ladic.EllAdicFiniteConstantSystemStep
import all Ladic.ProetaleKummerObjects
import all Ladic.ProetaleKummerTransitionData

/-! The primitive-root isomorphisms identify the finite constant reductions
with the roots transitions. The construction of the transition comparison is
private. -/

public noncomputable section
universe u
namespace Ladic
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme

variable {K : Type u} [Field K] [IsSepClosed K] {X : Scheme.{u}}
  (b : X ⟶ Spec (.of K)) (p : ℕ) [Fact p.Prime] (hunit : IsUnit (p : K))

def primitiveRootKummerTowerIso (r : ℕ) :
    (ellAdicFiniteConstantSystem X p).obj (op r) ≅ kummerRoots X (p ^ r) :=
  primitiveRootKummerIso K p (Fact.out : p.Prime).pos hunit r b

private theorem primitiveRootKummerTowerIso_hom_heq_proof (r : ℕ) :
    HEq (primitiveRootKummerTowerIso b p hunit r).hom
      (primitiveRootKummerIso K p (Fact.out : p.Prime).pos hunit r b).hom := by rfl

theorem primitiveRootKummerTowerIso_hom_heq (r : ℕ) :
    HEq (primitiveRootKummerTowerIso b p hunit r).hom
      (primitiveRootKummerIso K p (Fact.out : p.Prime).pos hunit r b).hom :=
  primitiveRootKummerTowerIso_hom_heq_proof b p hunit r

private theorem primitiveRootKummerTowerIso_transition_proof (r : ℕ) :
    (ellAdicFiniteConstantSystem X p).map (homOfLE (Nat.le_succ r)).op ≫
        (primitiveRootKummerTowerIso b p hunit r).hom =
      (primitiveRootKummerTowerIso b p hunit (r + 1)).hom ≫ kummerTransition X p r := by
  change (ellAdicFiniteConstantSystem X p).map (homOfLE (Nat.le_succ r)).op ≫
        (primitiveRootKummerIso K p (Fact.out : p.Prime).pos hunit r b).hom =
      (primitiveRootKummerIso K p (Fact.out : p.Prime).pos hunit (r + 1) b).hom ≫
        largeProetaleRootsOfUnityTransition X p r
  rw [ellAdicFiniteConstantSystem_step, primitiveRootKummerIso_eq,
    primitiveRootKummerIso_eq]
  exact compatibleCyclicRootSheafIso_transition b p (Fact.out : p.Prime).pos hunit r

theorem primitiveRootKummerTowerIso_transition (r : ℕ) :
    (ellAdicFiniteConstantSystem X p).map (homOfLE (Nat.le_succ r)).op ≫
        (primitiveRootKummerTowerIso b p hunit r).hom =
      (primitiveRootKummerTowerIso b p hunit (r + 1)).hom ≫ kummerTransition X p r :=
  primitiveRootKummerTowerIso_transition_proof b p hunit r

end Ladic
