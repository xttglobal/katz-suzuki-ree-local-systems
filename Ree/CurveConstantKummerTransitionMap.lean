/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.CurveConstantKummerHOne
public import Ladic.CompatibleCyclicKummerTower

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
namespace Ree.InfinityChart
open Ladic
variable {K : Type} [Field K] [CharP K 3] [IsAlgClosed K]
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
attribute [local irreducible] largeProetaleMultiplicativeGroup gluedCurve gluedStructure

/-- Cyclic-coefficient reduction becomes multiplication by ℓ on the
structural H¹ group of the constructed proper curve. -/
theorem properCubicConstantKummerHOneMap_transition
    (n : ℕ) (s : K) (hs : s ≠ 0)
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ3 : ℓ ≠ 3) (r : ℕ)
    (x : properCubicConstantHOne n s hs ℓ (r + 1)) :
    properCubicConstantKummerHOneMap n s hs ℓ hℓ hℓ3 r
        (constantCyclicHOneReduction (gluedCurve n s hs) ℓ r x) =
      ℓ • properCubicConstantKummerHOneMap n s hs ℓ hℓ hℓ3 (r + 1) x :=
  compatibleCyclicKummerHOneMap_transition (K := K) (X := gluedCurve n s hs)
    (gluedStructure n s hs) ℓ hℓ.pos
    (properCubicCoefficientPrimeUnit (K := K) ℓ hℓ hℓ3) r x

end Ree.InfinityChart
