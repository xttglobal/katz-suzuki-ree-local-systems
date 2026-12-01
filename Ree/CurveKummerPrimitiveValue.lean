/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.CurveEllAdicKummerInterface
public import Ree.CurveFiniteKummerPrimitiveValue
import all Ree.CurveEllAdicKummerInterface

public noncomputable section
namespace Ree.InfinityChart
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Ladic
variable {K : Type} [Field K] [CharP K 3] [IsAlgClosed K]

private theorem properCubicFiniteKummerTorsionEquiv_primitive_value_proof
    (n : ℕ) (s : K) (hs : s ≠ 0) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ3 : ℓ ≠ 3) (r : ℕ)
    (x : ellAdicFiniteHOne (properCubicScheme n s hs) ℓ r) :
    (properCubicFiniteKummerTorsionEquiv n s hs ℓ hℓ3 r x).val =
      Sheaf.H.map (kernel.ι (largeProetaleMultiplicativePower (properCubicScheme n s hs) (ℓ ^ r))) 1
        (Sheaf.H.map (primitiveRootKummerIso K ℓ (Fact.out : ℓ.Prime).pos
          (properCubicPrimeUnit (K := K) ℓ Fact.out hℓ3) r (properCubicStructure n s hs)).hom 1 x) :=
  properCubicFiniteKummerTower_primitive_value n s hs ℓ hℓ3 r x

theorem properCubicFiniteKummerTorsionEquiv_primitive_value
    (n : ℕ) (s : K) (hs : s ≠ 0) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ3 : ℓ ≠ 3) (r : ℕ)
    (x : ellAdicFiniteHOne (properCubicScheme n s hs) ℓ r) :
    (properCubicFiniteKummerTorsionEquiv n s hs ℓ hℓ3 r x).val =
      Sheaf.H.map (kernel.ι (largeProetaleMultiplicativePower (properCubicScheme n s hs) (ℓ ^ r))) 1
        (Sheaf.H.map (primitiveRootKummerIso K ℓ (Fact.out : ℓ.Prime).pos
          (properCubicPrimeUnit (K := K) ℓ Fact.out hℓ3) r (properCubicStructure n s hs)).hom 1 x) :=
  properCubicFiniteKummerTorsionEquiv_primitive_value_proof n s hs ℓ hℓ3 r x

end Ree.InfinityChart
