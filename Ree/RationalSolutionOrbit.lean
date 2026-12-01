/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalEquationGalois

@[expose] public noncomputable section

namespace Ree.RationalEquationField

open CoordinateChange

/-- Every rational-field solution with the original tame quotient is in
the orbit of an already constructed rational-base automorphism. -/
theorem rational_solution_automorphism_exists (n : ℕ) (T : embeddedField n)
    (y : Coordinates (embeddedField n)) (hy : IsSolution n T y)
    (hq : pole n ^ (q n - 1) = T ^ (q n - 1)) :
    ∃ σ : embeddedField n ≃ₐ[Base n] embeddedField n,
      mapCoordinates σ.toRingEquiv.toRingHom (coordinates n) = y := by
  let f := (embeddedField n).val.toRingHom
  have hq' := congrArg (fun z : embeddedField n => (z : LaurentTower.Extension n)) hq
  change (pole n : LaurentTower.Extension n) ^ (q n - 1) = f T ^ (q n - 1) at hq'
  rw [pole_coe] at hq'
  obtain ⟨σ, hσ⟩ := LaurentTower.solution_automorphism_exists n (f T)
    (mapCoordinates f y) (mapCoordinates_solution n T y f hy) hq'
  refine ⟨restriction n σ, ?_⟩
  apply mapCoordinates_injective f
  exact (restriction_coordinates n σ).trans hσ

end Ree.RationalEquationField
