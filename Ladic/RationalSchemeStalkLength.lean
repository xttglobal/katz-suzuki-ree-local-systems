/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SchemeStalkDifferentialLength
public import Ladic.RationalChartFunctionField
public import Ladic.PolynomialLocalLength
import Ladic.RationalChartLocalTarget

/-! The scheme-stalk length formula for any rational chart, with local
cotangent and target-localization proofs kept private. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry Polynomial
variable {K : Type*} [Field K]

theorem rationalSchemeStalkDifferentialLength (P Q : K[X]) (hQ : Q ≠ 0)
    (p : PrimeSpectrum (rationalChartRing Q)) (c : K)
    (hp : p.asIdeal.comap (rationalChartPolynomialMap Q).toRingHom = polynomialPointIdeal c)
    (hw : wronskian Q P ≠ 0) :
    schemeStalkDifferentialLength
      (Spec.map (CommRingCat.ofHom (aeval (R := K) (rationalChartCoordinate P Q)).toRingHom)) p =
      ((wronskian Q P).rootMultiplicity c : ℕ∞) := by
  rw [schemeStalkDifferentialLength_Spec]
  exact rationalChartStalkKaehler_length P Q hQ p c hp hw

end Ladic
