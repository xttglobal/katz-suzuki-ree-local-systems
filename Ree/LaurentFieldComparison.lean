/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.TowerFieldComparison
public import Ree.LaurentFiniteConstants

@[expose] public section

namespace Ree.LaurentTower

open CoordinateChange

/-- The equation field at T+E is isomorphic over the original Laurent base
to the field at T, for every bounded error E. This is a field isomorphism,
not an identification with the Gross cover or a specified matching of the
arbitrarily chosen equation-field roots. -/
theorem bounded_quotient_isomorphic {n : ℕ} (hn : 1 ≤ n)
    (E : Base n) (hE : baseValuation n E ≤ 1) :
    Nonempty (EquationTower.coordinateField (Base n) n (quotient n + E) ≃ₐ[Base n]
      Extension n) := by
  obtain ⟨u, y, _, _, hquot, _, hy, _, hgen⟩ := bounded_quotient_generators hn E hE
  exact generating_towers_isomorphic (Base n) n (quotient n + E)
    (EquationTower.pole (Base n) n (quotient n + E)) (pole n * u)
    (EquationTower.coordinates (Base n) n (quotient n + E)) y
    (EquationTower.solution (Base n) n (quotient n + E)) hy
    (EquationTower.pole_pow (Base n) n (quotient n + E)) hquot
    (EquationTower.coordinates_generate (Base n) n (quotient n + E)) hgen
    (FiniteConstants n) (finiteConstants n) (finiteConstants_card n)

/-- A choice of the proved base-field isomorphism. -/
noncomputable def boundedQuotientEquiv {n : ℕ} (hn : 1 ≤ n)
    (E : Base n) (hE : baseValuation n E ≤ 1) :
    EquationTower.coordinateField (Base n) n (quotient n + E) ≃ₐ[Base n] Extension n :=
  Classical.choice (bounded_quotient_isomorphic hn E hE)

end Ree.LaurentTower
