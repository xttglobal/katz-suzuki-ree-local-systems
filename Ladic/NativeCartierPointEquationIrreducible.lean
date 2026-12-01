/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.IdealSheafStalk
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-! A local Cartier equation for a point ideal is an irreducible element
of its DVR stalk. The equation is retained; there is no supplied
comparison to an independently chosen uniformizer. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry

theorem nativeCartierPointEquation_irreducible {X : Scheme} [IsIntegral X]
    (I : X.IdealSheafData) (x : X)
    [IsDiscreteValuationRing (X.presheaf.stalk x)]
    (hm : idealSheafStalk I x = IsLocalRing.maximalIdeal (X.presheaf.stalk x))
    (U : X.affineOpens) (hx : x ∈ U.1) (g : Γ(X, U.1))
    (hg : I.ideal U = Ideal.span {g}) :
    Irreducible (X.presheaf.germ U.1 x hx g) := by
  apply (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr
  rw [← hm, idealSheafStalk_eq_map_germ I U x hx, hg,
    Ideal.map_span, Set.image_singleton]

end Ladic
