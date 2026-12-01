/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.CurveKummerPrimitiveValue
public import Ladic.PrimitiveRootKummerCohomology

/-! Finite Kummer naturality for maps of the proper auxiliary curves over K. -/

public noncomputable section
namespace Ree.InfinityChart
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme Ladic
variable {K : Type} [Field K] [CharP K 3] [IsAlgClosed K]
  {nX nY : ℕ} {sX sY : K} {hsX : sX ≠ 0} {hsY : sY ≠ 0}

theorem properCubicFiniteKummerTorsionEquiv_pullback
    (f : properCubicScheme nX sX hsX ⟶ properCubicScheme nY sY hsY)
    (hf : f ≫ properCubicStructure nY sY hsY = properCubicStructure nX sX hsX)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ3 : ℓ ≠ 3) (r : ℕ)
    (x : ellAdicFiniteHOne (properCubicScheme nY sY hsY) ℓ r) :
    (properCubicFiniteKummerTorsionEquiv nX sX hsX ℓ hℓ3 r
      (ellAdicFiniteCohomologyPullback f ℓ r 1 x)).val =
      proetaleGmCohomologyPullback f 1
        (properCubicFiniteKummerTorsionEquiv nY sY hsY ℓ hℓ3 r x).val :=
  (properCubicFiniteKummerTorsionEquiv_primitive_value nX sX hsX ℓ hℓ3 r _).trans
    ((primitiveRootKummerInclusionCohomology_naturality f
      (properCubicStructure nX sX hsX) (properCubicStructure nY sY hsY) hf
      ℓ (properCubicPrimeUnit (K := K) ℓ Fact.out hℓ3) r 1 x).trans
      (congrArg (proetaleGmCohomologyPullback f 1)
        (properCubicFiniteKummerTorsionEquiv_primitive_value nY sY hsY ℓ hℓ3 r x).symm))

end Ree.InfinityChart
