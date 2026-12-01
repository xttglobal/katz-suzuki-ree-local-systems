/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SchemeStalkRamification
public import Ladic.RationalChartRamification

/-! The rational chart's prime index is its scheme stalk index for the
map with target coordinate P/Q. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry Polynomial
variable {K : Type} [Field K]

theorem rationalSchemeStalkRamificationIndex (P Q : K[X])
    (p : PrimeSpectrum (rationalChartRing Q)) :
    schemeStalkRamificationIndex
      (Spec.map (CommRingCat.ofHom (aeval (R := K) (rationalChartCoordinate P Q)).toRingHom)) p =
        rationalChartRamificationIndex P Q p :=
  schemeStalkRamificationIndex_Spec
    (CommRingCat.ofHom (aeval (R := K) (rationalChartCoordinate P Q)).toRingHom) p

end Ladic
