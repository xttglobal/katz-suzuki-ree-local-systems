/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.CurveCohomologySchemeInterface
public import Ladic.FiniteKummerTowerData
import Ree.CurveConstantKummerTower
import Ree.CurveCohomologySchemeCompatibility
import all Ladic.EllAdicFiniteTowerInterface

/-! The exact finite Kummer tower, sealed before the Ext inverse-limit proof is imported. -/

public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
namespace Ree.InfinityChart
open Ladic
variable {K : Type} [Field K] [CharP K 3] [IsAlgClosed K]
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
attribute [local irreducible] largeProetaleMultiplicativeGroup gluedCurve gluedStructure

private def originalProperCubicFiniteKummerTower
    (n : ℕ) (s : K) (hs : s ≠ 0) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ3 : ℓ ≠ 3) :
    FiniteKummerTowerData (gluedCurve n s hs) ℓ where
  tateEquiv := properCubicConstantHOneLimitTorsionEquiv n s hs ℓ Fact.out hℓ3
  finiteEquiv r := properCubicConstantKummerHOneTorsionEquiv n s hs ℓ Fact.out hℓ3 r
  coordinate x r :=
    Subtype.ext ((properCubicConstantHOneLimitTorsionEquiv_coordinate
      n s hs ℓ Fact.out hℓ3 x r).trans
        (properCubicConstantKummerHOneTorsionEquiv_val n s hs ℓ Fact.out hℓ3 r _).symm)

def properCubicFiniteKummerTower
    (n : ℕ) (s : K) (hs : s ≠ 0) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ3 : ℓ ≠ 3) :
    FiniteKummerTowerData (properCubicScheme n s hs) ℓ :=
  FiniteKummerTowerData.transport (X := gluedCurve n s hs) (Y := properCubicScheme n s hs)
    (properCubicScheme_eq n s hs).symm ℓ (originalProperCubicFiniteKummerTower n s hs ℓ hℓ3)

end Ree.InfinityChart
