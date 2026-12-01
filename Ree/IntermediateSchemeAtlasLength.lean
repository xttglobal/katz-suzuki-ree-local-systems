/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.IntermediateCoordinateAtlas
public import Ladic.PolynomialLocalLength
public import Ladic.SchemeStalkDifferentialLength
import Ladic.RationalSchemeStalkLength
import Ree.IntermediateAtlasSeparability

/-! Transport the rational-chart differential length to the intermediate
curve stalk map, keeping degree-count proofs separate. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false in
theorem reeIntermediateCurve_stalk_length_atlas (n : ℕ) (s t : Bool)
    (p : PrimeSpectrum (reeIntermediateAtlasRing n s t)) (c : LaurentTower.Constants n)
    (hp : p.asIdeal.comap (Ladic.rationalChartPolynomialMap
      (reeIntermediateAtlasCoordinate n s t).denom).toRingHom = Ladic.polynomialPointIdeal c) :
    Ladic.schemeStalkDifferentialLength (reeIntermediateCurve n)
      (reeIntermediateAtlasSource n s t p) =
        ((Ladic.rationalWronskian (reeIntermediateAtlasCoordinate n s t)).rootMultiplicity c : ℕ∞) := by
  have he := Ladic.schemeStalkDifferentialLength_chart (reeIntermediateCurve n)
    (reeIntermediateAtlasMap n s t) (reeIntermediateAtlasSource n s t)
    (baseCoordinateChart n t) (reeIntermediateAtlas_factor n s t) p
  exact he.trans (Ladic.rationalSchemeStalkDifferentialLength
    (reeIntermediateAtlasCoordinate n s t).num (reeIntermediateAtlasCoordinate n s t).denom
    (reeIntermediateAtlasCoordinate n s t).denom_ne_zero p c hp
    (reeIntermediateAtlasWronskian_ne_zero n s t))

end Ree.RationalEquationField
