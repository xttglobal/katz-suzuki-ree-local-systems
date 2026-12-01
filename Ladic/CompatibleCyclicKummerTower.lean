/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CompatibleCyclicKummerCohomology
public import Ladic.ProetaleRootTransitionInclusion
public import Ladic.SheafCohomologyTransitionSquare

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
attribute [local irreducible] largeProetaleMultiplicativeGroup
  largeProetaleMultiplicativePower compatibleCyclicRootSheafIso
  largeProetaleRootsOfUnityTransition

variable {K : Type u} [Field K] [IsSepClosed K] {X : Scheme.{u}}
  (f : X ⟶ Spec (.of K)) (ℓ : ℕ) (hℓ : 0 < ℓ) (hunit : IsUnit (ℓ : K))

theorem compatibleCyclicKummerSheafMap_transition (r : ℕ) :
    (constantSheaf (ProEt.topology X) Ab.{u + 1}).map
        (liftedZmodPowerReduction.{u} ℓ r) ≫
      compatibleCyclicKummerSheafMap (X := X) f ℓ hℓ hunit r =
    compatibleCyclicKummerSheafMap (X := X) f ℓ hℓ hunit (r + 1) ≫
      largeProetaleMultiplicativePower X ℓ :=
  transitionSquare_comp_right
    ((constantSheaf (ProEt.topology X) Ab.{u + 1}).map
      (liftedZmodPowerReduction.{u} ℓ r))
    (compatibleCyclicRootSheafIso (X := X) f ℓ hℓ hunit (r + 1)).hom
    (compatibleCyclicRootSheafIso (X := X) f ℓ hℓ hunit r).hom
    (largeProetaleRootsOfUnityTransition X ℓ r)
    (kernel.ι (largeProetaleMultiplicativePower X (ℓ ^ (r + 1))))
    (kernel.ι (largeProetaleMultiplicativePower X (ℓ ^ r)))
    (largeProetaleMultiplicativePower X ℓ)
    (compatibleCyclicRootSheafIso_transition (X := X) f ℓ hℓ hunit r)
    (largeProetaleRootsOfUnityTransition_inclusion X ℓ r)

/-- The transition on ordinary H¹ is induced by coefficient reduction. -/
def constantCyclicHOneReduction (X : Scheme.{u}) (ℓ r : ℕ) :=
  Sheaf.H.map.{u + 1, u + 1} (J := ProEt.topology X)
    ((constantSheaf (ProEt.topology X) Ab.{u + 1}).map
      (liftedZmodPowerReduction.{u} ℓ r)) 1

/-- Reduction of constant coefficients corresponds to multiplication by ℓ
in structural-multiplicative H¹. -/
theorem compatibleCyclicKummerHOneMap_transition (r : ℕ)
    (x : Sheaf.H.{u + 1, u + 1}
      ((constantSheaf (ProEt.topology X) Ab.{u + 1}).obj
        (AddCommGrpCat.of (ULift.{u + 1} (ZMod (ℓ ^ (r + 1)))))) 1) :
    compatibleCyclicKummerHOneMap (X := X) f ℓ hℓ hunit r
        (constantCyclicHOneReduction X ℓ r x) =
      ℓ • compatibleCyclicKummerHOneMap (X := X) f ℓ hℓ hunit (r + 1) x :=
  (sheafCohomology_transitionSquare_apply (J := ProEt.topology X)
    ((constantSheaf (ProEt.topology X) Ab.{u + 1}).map
      (liftedZmodPowerReduction.{u} ℓ r))
    (compatibleCyclicKummerSheafMap (X := X) f ℓ hℓ hunit (r + 1))
    (compatibleCyclicKummerSheafMap (X := X) f ℓ hℓ hunit r)
    (largeProetaleMultiplicativePower X ℓ)
    (compatibleCyclicKummerSheafMap_transition (X := X) f ℓ hℓ hunit r) 1 x).trans
      (proetaleMultiplicativePower_cohomology X ℓ 1
        (compatibleCyclicKummerHOneMap (X := X) f ℓ hℓ hunit (r + 1) x))

end Ladic
