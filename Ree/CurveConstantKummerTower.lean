/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.CurveConstantKummerTransitions

/-! The proper auxiliary curve's ordinary constant-coefficient H¹ tower is
isomorphic to its structural H¹(Gm) torsion tower. The induced
inverse-limit equivalence concerns these ordinary cohomology groups; it
does not commute cohomology with the inverse limit of coefficient sheaves. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
namespace Ree.InfinityChart
open Ladic
variable {K : Type} [Field K] [CharP K 3] [IsAlgClosed K]
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
attribute [local irreducible] largeProetaleMultiplicativeGroup gluedCurve gluedStructure

/-- The inverse limit of H¹(Z/ℓ^r), with reduction maps. -/
def properCubicConstantHOneLimit
    (n : ℕ) (s : K) (hs : s ≠ 0) (ℓ : ℕ) :=
  compatibleSequenceSubgroup (fun r => properCubicConstantHOne n s hs ℓ r)
    (constantCyclicHOneReduction (gluedCurve n s hs) ℓ)

/-- The compatible-sequence inverse-limit equivalence to the torsion
Tate system of structural multiplicative H¹. -/
def properCubicConstantHOneLimitTorsionEquiv
    (n : ℕ) (s : K) (hs : s ≠ 0)
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ3 : ℓ ≠ 3) :
    properCubicConstantHOneLimit n s hs ℓ ≃+
      additiveTorsionTate
        (Sheaf.H.{1, 1} (largeProetaleMultiplicativeGroup (gluedCurve n s hs)) 1) ℓ :=
  torsionCoordinateLimitEquiv
    (A := fun r => properCubicConstantHOne n s hs ℓ r)
    (B := Sheaf.H.{1, 1} (largeProetaleMultiplicativeGroup (gluedCurve n s hs)) 1)
    ℓ (constantCyclicHOneReduction (gluedCurve n s hs) ℓ)
    (properCubicConstantKummerHOneMap n s hs ℓ hℓ hℓ3)
    (properCubicConstantKummerHOneTorsionEquiv n s hs ℓ hℓ hℓ3)
    (properCubicConstantKummerHOneTorsionEquiv_val n s hs ℓ hℓ hℓ3)
    (properCubicConstantKummerHOneMap_transition n s hs ℓ hℓ hℓ3)

/-- The inverse-limit map is exactly the Kummer map in every coordinate. -/
theorem properCubicConstantHOneLimitTorsionEquiv_coordinate
    (n : ℕ) (s : K) (hs : s ≠ 0)
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ3 : ℓ ≠ 3)
    (x : properCubicConstantHOneLimit n s hs ℓ) (r : ℕ) :
    ((properCubicConstantHOneLimitTorsionEquiv n s hs ℓ hℓ hℓ3 x).val r).val =
      properCubicConstantKummerHOneMap n s hs ℓ hℓ hℓ3 r (x.val r) :=
  torsionCoordinateLimitEquiv_coordinate
    (A := fun r => properCubicConstantHOne n s hs ℓ r)
    (B := Sheaf.H.{1, 1} (largeProetaleMultiplicativeGroup (gluedCurve n s hs)) 1)
    ℓ (constantCyclicHOneReduction (gluedCurve n s hs) ℓ)
    (properCubicConstantKummerHOneMap n s hs ℓ hℓ hℓ3)
    (properCubicConstantKummerHOneTorsionEquiv n s hs ℓ hℓ hℓ3)
    (properCubicConstantKummerHOneTorsionEquiv_val n s hs ℓ hℓ hℓ3)
    (properCubicConstantKummerHOneMap_transition n s hs ℓ hℓ hℓ3) x r

end Ree.InfinityChart
