/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.LaurentCoordinateComparison

@[expose] public section

/-! A constructed comparison of the two equation fields, with matched roots
and the same wild/tame labels. This still does not construct the Gross cover
or identify its completed field with the equation-field presentation. -/

namespace Ree.LaurentTower

open CoordinateChange

noncomputable abbrev PerturbedExtension (n : ℕ) (E : Base n) :=
  EquationTower.coordinateField (Base n) n (quotient n + E)

noncomputable abbrev perturbedCoordinates (n : ℕ) (E : Base n) :=
  EquationTower.coordinates (Base n) n (quotient n + E)

noncomputable def perturbedConstants (n : ℕ) (E : Base n) :
    FiniteConstants n →+* PerturbedExtension n E :=
  (algebraMap (Base n) (PerturbedExtension n E)).comp (finiteConstants n)

/-- Data of the coordinate-matching comparison, constructed below. -/
structure CoordinateComparison (n : ℕ) (E : Base n) where
  unit : Extension n
  nearby : Coordinates (Extension n)
  equiv : PerturbedExtension n E ≃ₐ[Base n] Extension n
  bounded_error : baseValuation n E ≤ 1
  unit_eq : unit ^ (q n - 1) =
    1 + algebraMap (Base n) (Extension n) E / pole n ^ (q n - 1)
  unit_near : valuation n (unit - 1) < 1
  pole_eq : (pole n * unit) ^ (q n - 1) =
    algebraMap (Base n) (Extension n) (quotient n + E)
  solution : IsSolution n (pole n * unit) nearby
  close : Close (valuation n) nearby (coordinates n)
  map_coordinates : mapCoordinates equiv.toRingEquiv.toRingHom (perturbedCoordinates n E) = nearby

theorem coordinateComparison_nonempty {n : ℕ} (hn : 1 ≤ n)
    (E : Base n) (hE : baseValuation n E ≤ 1) : Nonempty (CoordinateComparison n E) := by
  obtain ⟨u, y, hu, hnear, hquot, hy, hc, e, he, _⟩ :=
    bounded_quotient_coordinate_comparison hn E hE
  exact ⟨⟨u, y, e, hE, hu, hnear, hquot, hy, hc, he⟩⟩

noncomputable def boundedCoordinateComparison {n : ℕ} (hn : 1 ≤ n)
    (E : Base n) (hE : baseValuation n E ≤ 1) : CoordinateComparison n E :=
  Classical.choice (coordinateComparison_nonempty hn E hE)

namespace CoordinateComparison

variable {n : ℕ} {E : Base n} (d : CoordinateComparison n E)

/-- The conjugate source action is proved below to have exactly the same
finite-field translation labels on the independently chosen source roots. -/
noncomputable def wild (a b c : FiniteConstants n) :
    PerturbedExtension n E ≃ₐ[Base n] PerturbedExtension n E :=
  d.equiv.symm.autCongr (wildAutomorphism n a b c)

noncomputable def tame (η : (FiniteConstants n)ˣ) :
    PerturbedExtension n E ≃ₐ[Base n] PerturbedExtension n E :=
  d.equiv.symm.autCongr (tameAutomorphism n η)

theorem wild_coordinates (a b c : FiniteConstants n) :
    mapCoordinates (d.wild a b c).toRingEquiv.toRingHom (perturbedCoordinates n E) =
      CoordinateChange.wild n (perturbedConstants n E a) (perturbedConstants n E b)
        (perturbedConstants n E c) (perturbedCoordinates n E) := by
  apply autCongr_wild_coordinates (Base n) d.equiv (wildAutomorphism n a b c)
    n (finiteConstants n a) (finiteConstants n b) (finiteConstants n c)
  rw [d.map_coordinates]
  exact corrected_wildAutomorphism n E d.bounded_error d.unit d.unit_eq d.unit_near
    d.nearby d.solution d.close a b c

theorem tame_coordinates (η : (FiniteConstants n)ˣ) :
    mapCoordinates (d.tame η).toRingEquiv.toRingHom (perturbedCoordinates n E) =
      CoordinateChange.tame n (perturbedConstants n E η.val) (perturbedCoordinates n E) := by
  apply autCongr_tame_coordinates (Base n) d.equiv (tameAutomorphism n η)
    n (finiteConstants n η.val)
  rw [d.map_coordinates]
  exact corrected_tameAutomorphism n E d.bounded_error d.unit d.unit_eq d.unit_near
    d.nearby d.solution d.close η

/-- Equivariance is equality on every field element, with the source action's
coordinate labels verified by wild_coordinates. -/
theorem wild_equivariant (a b c : FiniteConstants n) (z : PerturbedExtension n E) :
    d.equiv (d.wild a b c z) = wildAutomorphism n a b c (d.equiv z) :=
  d.equiv.apply_symm_apply _

theorem tame_equivariant (η : (FiniteConstants n)ˣ) (z : PerturbedExtension n E) :
    d.equiv (d.tame η z) = tameAutomorphism n η (d.equiv z) :=
  d.equiv.apply_symm_apply _

/-- Coordinate matching also matches the chosen tame pole. -/
theorem map_pole : d.equiv (EquationTower.pole (Base n) n (quotient n + E)) =
    pole n * d.unit := by
  have hR : d.equiv (perturbedCoordinates n E).R = d.nearby.R :=
    congrArg Coordinates.R d.map_coordinates
  change d.equiv (lang n (perturbedCoordinates n E).R) = _
  simp only [lang, map_sub, map_pow, hR]
  exact d.solution.1

end CoordinateComparison
end Ree.LaurentTower
