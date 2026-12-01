/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.CurveConstantKummerTransitionMap
public import Ladic.AdditiveTorsionTowerCoordinates

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
namespace Ree.InfinityChart
open Ladic
variable {K : Type} [Field K] [CharP K 3] [IsAlgClosed K]
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
attribute [local irreducible] largeProetaleMultiplicativeGroup gluedCurve gluedStructure

theorem properCubicConstantKummerHOneTorsionEquiv_transition
    (n : ℕ) (s : K) (hs : s ≠ 0)
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ3 : ℓ ≠ 3) (r : ℕ)
    (x : properCubicConstantHOne n s hs ℓ (r + 1)) :
    properCubicConstantKummerHOneTorsionEquiv n s hs ℓ hℓ hℓ3 r
        (constantCyclicHOneReduction (gluedCurve n s hs) ℓ r x) =
      additiveTorsionTransition
        (Sheaf.H.{1, 1} (largeProetaleMultiplicativeGroup (gluedCurve n s hs)) 1) ℓ r
        (properCubicConstantKummerHOneTorsionEquiv n s hs ℓ hℓ hℓ3 (r + 1) x) :=
  torsionCoordinate_transition
    (A := properCubicConstantHOne n s hs ℓ r)
    (A' := properCubicConstantHOne n s hs ℓ (r + 1))
    (B := Sheaf.H.{1, 1} (largeProetaleMultiplicativeGroup (gluedCurve n s hs)) 1)
    ℓ r (constantCyclicHOneReduction (gluedCurve n s hs) ℓ r)
    (properCubicConstantKummerHOneMap n s hs ℓ hℓ hℓ3 r)
    (properCubicConstantKummerHOneMap n s hs ℓ hℓ hℓ3 (r + 1))
    (properCubicConstantKummerHOneTorsionEquiv n s hs ℓ hℓ hℓ3 r)
    (properCubicConstantKummerHOneTorsionEquiv n s hs ℓ hℓ hℓ3 (r + 1))
    (properCubicConstantKummerHOneTorsionEquiv_val n s hs ℓ hℓ hℓ3 r)
    (properCubicConstantKummerHOneTorsionEquiv_val n s hs ℓ hℓ hℓ3 (r + 1))
    (properCubicConstantKummerHOneMap_transition n s hs ℓ hℓ hℓ3 r) x

end Ree.InfinityChart
