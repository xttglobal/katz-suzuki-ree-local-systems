/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.TowerCoordinateTransport
public import Ree.LaurentFieldComparison
public import Ree.LaurentWildTameAutomorphisms

@[expose] public section

namespace Ree.LaurentTower

open CoordinateChange

theorem automorphism_constantEmbedding (n : ℕ) (σ : Extension n ≃ₐ[Base n] Extension n)
    (a : FiniteConstants n) : σ (constantEmbedding n a) = constantEmbedding n a :=
  σ.commutes (finiteConstants n a)

/-- All wild/tame formulas on the corrected coordinates are automorphisms. The
order of trans is dictated by substitution on coordinate functions. -/
theorem corrected_wild_tame_exists (n : ℕ) (E : Base n) (hE : baseValuation n E ≤ 1)
    (u : Extension n)
    (hu : u ^ (q n - 1) = 1 + algebraMap (Base n) (Extension n) E / pole n ^ (q n - 1))
    (hnear : valuation n (u - 1) < 1)
    (y : Coordinates (Extension n)) (hy : IsSolution n (pole n * u) y)
    (hc : Close (valuation n) y (coordinates n))
    (η : (FiniteConstants n)ˣ) (a b c : FiniteConstants n) :
    ∃ σ : Extension n ≃ₐ[Base n] Extension n,
      mapCoordinates σ.toRingEquiv.toRingHom y =
        wild n (constantEmbedding n a) (constantEmbedding n b) (constantEmbedding n c)
          (tame n (constantEmbedding n η.val) y) := by
  let w := wildAutomorphism n a b c
  let t := tameAutomorphism n η
  have hw : mapCoordinates w.toRingEquiv.toRingHom y =
      wild n (constantEmbedding n a) (constantEmbedding n b) (constantEmbedding n c) y :=
    corrected_wildAutomorphism n E hE u hu hnear y hy hc a b c
  have ht : mapCoordinates t.toRingEquiv.toRingHom y =
      tame n (constantEmbedding n η.val) y :=
    corrected_tameAutomorphism n E hE u hu hnear y hy hc η
  refine ⟨w.trans t, ?_⟩
  change mapCoordinates t.toRingEquiv.toRingHom (mapCoordinates w.toRingEquiv.toRingHom y) = _
  rw [hw, mapCoordinates_wild, ht]
  change wild n (t (constantEmbedding n a)) (t (constantEmbedding n b))
    (t (constantEmbedding n c)) _ = _
  rw [automorphism_constantEmbedding, automorphism_constantEmbedding,
    automorphism_constantEmbedding]

/-- Every solution with the same nonzero tame quotient is in the
automorphism orbit of the corrected coordinates. -/
theorem corrected_solution_automorphism_exists (n : ℕ)
    (E : Base n) (hE : baseValuation n E ≤ 1) (u : Extension n)
    (hu : u ^ (q n - 1) = 1 + algebraMap (Base n) (Extension n) E / pole n ^ (q n - 1))
    (hnear : valuation n (u - 1) < 1)
    (y : Coordinates (Extension n)) (hy : IsSolution n (pole n * u) y)
    (hc : Close (valuation n) y (coordinates n))
    (T : Extension n) (z : Coordinates (Extension n)) (hz : IsSolution n T z)
    (hq : (pole n * u) ^ (q n - 1) = T ^ (q n - 1)) :
    ∃ σ : Extension n ≃ₐ[Base n] Extension n,
      mapCoordinates σ.toRingEquiv.toRingHom y = z := by
  have hu₀ : u ≠ 0 := by
    intro he
    simpa only [he, zero_sub, (valuation n).map_neg, map_one, lt_self_iff_false] using hnear
  have hS : pole n * u ≠ 0 := mul_ne_zero (pole_ne_zero n) hu₀
  obtain ⟨η, A, B, C, hη₀, hη, hA, hB, hC, hw⟩ :=
    solution_wild_tame_exists n (pole n * u) T hS y z hy hz hq
  obtain ⟨η₀, hηmap⟩ := fixed_constant_in_range n η hη
  obtain ⟨a, ha⟩ := fixed_constant_in_range n A hA
  obtain ⟨b, hb⟩ := fixed_constant_in_range n B hB
  obtain ⟨c, hc'⟩ := fixed_constant_in_range n C hC
  have hη₀ne : η₀ ≠ 0 := by
    intro he
    apply hη₀
    rw [← hηmap, he, map_zero]
  obtain ⟨σ, hσ⟩ := corrected_wild_tame_exists n E hE u hu hnear y hy hc
    (Units.mk0 η₀ hη₀ne) a b c
  change mapCoordinates σ.toRingEquiv.toRingHom y =
    wild n (constantEmbedding n a) (constantEmbedding n b) (constantEmbedding n c)
      (tame n (constantEmbedding n η₀) y) at hσ
  rw [ha, hb, hc', hηmap, hw] at hσ
  exact ⟨σ, hσ⟩

/-- The isomorphism can be chosen to match any of the nearby corrected
generating triples, and that match determines it uniquely. -/
theorem corrected_coordinates_equiv_unique {n : ℕ} (hn : 1 ≤ n)
    (E : Base n) (hE : baseValuation n E ≤ 1) (u : Extension n)
    (hu : u ^ (q n - 1) = 1 + algebraMap (Base n) (Extension n) E / pole n ^ (q n - 1))
    (hnear : valuation n (u - 1) < 1)
    (hquot : (pole n * u) ^ (q n - 1) = algebraMap (Base n) (Extension n) (quotient n + E))
    (y : Coordinates (Extension n)) (hy : IsSolution n (pole n * u) y)
    (hc : Close (valuation n) y (coordinates n)) :
    ∃! e : EquationTower.coordinateField (Base n) n (quotient n + E) ≃ₐ[Base n] Extension n,
      mapCoordinates e.toRingEquiv.toRingHom
        (EquationTower.coordinates (Base n) n (quotient n + E)) = y := by
  let e₀ := boundedQuotientEquiv hn E hE
  let x := EquationTower.coordinates (Base n) n (quotient n + E)
  let S := EquationTower.pole (Base n) n (quotient n + E)
  apply equiv_matching_of_orbit (Base n) x y
    (EquationTower.coordinates_generate (Base n) n (quotient n + E)) e₀
  apply corrected_solution_automorphism_exists n E hE u hu hnear y hy hc (e₀ S)
    (mapCoordinates e₀.toRingEquiv.toRingHom x)
    (mapCoordinates_solution n S x e₀.toRingEquiv.toRingHom
      (EquationTower.solution (Base n) n (quotient n + E)))
  rw [← map_pow, hquot, EquationTower.pole_pow, e₀.commutes]

/-- The bounded correction supplies both nearby coordinates and their unique
matching isomorphism from the equation field. -/
theorem bounded_quotient_coordinate_comparison {n : ℕ} (hn : 1 ≤ n)
    (E : Base n) (hE : baseValuation n E ≤ 1) :
    ∃ (u : Extension n) (y : Coordinates (Extension n)),
      u ^ (q n - 1) = 1 + algebraMap (Base n) (Extension n) E / pole n ^ (q n - 1) ∧
      valuation n (u - 1) < 1 ∧
      (pole n * u) ^ (q n - 1) = algebraMap (Base n) (Extension n) (quotient n + E) ∧
      IsSolution n (pole n * u) y ∧ Close (valuation n) y (coordinates n) ∧
      (∃! e : EquationTower.coordinateField (Base n) n (quotient n + E) ≃ₐ[Base n] Extension n,
        mapCoordinates e.toRingEquiv.toRingHom
          (EquationTower.coordinates (Base n) n (quotient n + E)) = y) := by
  obtain ⟨u, y, hu, hnear, hquot, _, hy, hc, _⟩ := bounded_quotient_generators hn E hE
  exact ⟨u, y, hu, hnear, hquot, hy, hc,
    corrected_coordinates_equiv_unique hn E hE u hu hnear hquot y hy hc⟩

end Ree.LaurentTower
