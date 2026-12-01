/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.CurveCohomologyStructure
public import Ree.CurveFiniteKummerTowerInterface
public import Ladic.PrimitiveRootKummerComparisonData
import Ree.CurveCohomologyStructureCompatibility
import Ree.CurveCohomologySchemeCompatibility
import Ree.CurveFiniteKummerTowerCompatibility
import Ladic.CompatibleCyclicKummerPrimitiveValue
import Ladic.PrimitiveKummerValueTransport

/-! Exact identification of the curve's proved finite Kummer equivalence
with the primitive-root coefficient map followed by kernel inclusion. -/

public noncomputable section
namespace Ree.InfinityChart
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Ladic
variable {K : Type} [Field K] [CharP K 3] [IsAlgClosed K]
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
attribute [local irreducible] largeProetaleMultiplicativeGroup
  largeProetaleMultiplicativePower gluedCurve gluedStructure

private theorem originalProperCubicFiniteKummer_primitive_value
    (n : ℕ) (s : K) (hs : s ≠ 0) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ3 : ℓ ≠ 3) (r : ℕ)
    (x : properCubicConstantHOne n s hs ℓ r) :
    (properCubicConstantKummerHOneTorsionEquiv n s hs ℓ Fact.out hℓ3 r x).val =
      Sheaf.H.map (kernel.ι (largeProetaleMultiplicativePower (gluedCurve n s hs) (ℓ ^ r))) 1
        (Sheaf.H.map (primitiveRootKummerIso K ℓ (Fact.out : ℓ.Prime).pos
          (properCubicPrimeUnit (K := K) ℓ Fact.out hℓ3) r (gluedStructure n s hs)).hom 1 x) :=
  (properCubicConstantKummerHOneTorsionEquiv_val n s hs ℓ Fact.out hℓ3 r x).trans
    (compatibleCyclicKummerHOneMap_primitive_value
      (K := K) (X := gluedCurve n s hs) (gluedStructure n s hs) ℓ
      (Fact.out : ℓ.Prime).pos (properCubicPrimeUnit (K := K) ℓ Fact.out hℓ3) r x)

theorem properCubicFiniteKummerTower_primitive_value
    (n : ℕ) (s : K) (hs : s ≠ 0) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ3 : ℓ ≠ 3) (r : ℕ)
    (x : ellAdicFiniteHOne (properCubicScheme n s hs) ℓ r) :
    ((properCubicFiniteKummerTower n s hs ℓ hℓ3).finiteEquiv r x).val =
      Sheaf.H.map (kernel.ι (largeProetaleMultiplicativePower (properCubicScheme n s hs) (ℓ ^ r))) 1
        (Sheaf.H.map (primitiveRootKummerIso K ℓ (Fact.out : ℓ.Prime).pos
          (properCubicPrimeUnit (K := K) ℓ Fact.out hℓ3) r (properCubicStructure n s hs)).hom 1 x) :=
  primitiveKummerValue_of_heq (K := K)
    (X := properCubicScheme n s hs) (Y := gluedCurve n s hs) (properCubicScheme_eq n s hs)
    (properCubicStructure n s hs) (gluedStructure n s hs) (properCubicStructure_heq n s hs)
    ℓ (Fact.out : ℓ.Prime).pos (properCubicPrimeUnit (K := K) ℓ Fact.out hℓ3) r
    ((properCubicFiniteKummerTower n s hs ℓ hℓ3).finiteEquiv r)
    (properCubicConstantKummerHOneTorsionEquiv n s hs ℓ Fact.out hℓ3 r)
    (properCubicFiniteKummerTower_finiteEquiv_heq n s hs ℓ hℓ3 r)
    (originalProperCubicFiniteKummer_primitive_value n s hs ℓ hℓ3 r) x

end Ree.InfinityChart
