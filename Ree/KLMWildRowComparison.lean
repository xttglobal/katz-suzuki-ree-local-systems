/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.KLMWildRowCoefficients

@[expose] public noncomputable section

namespace Ree

open CoordinateChange Matrix

theorem klmCoordinates_inverse_row (n : ℕ) (g : ThreeGroup n (ReeField n)) :
    klmCoordinates n g⁻¹ =
      (-reeTheta n g.A, g.B - reeTheta n g.A * g.A,
        (reeTheta n g.A) ^ 2 * g.A - g.C) := by
  have : CharP (ReeField n) 3 := inferInstance
  apply Prod.ext
  · simp [klmCoordinates]
  · apply Prod.ext
    · change -(-g.B + g.A ^ (h n + 1)) = g.B - reeTheta n g.A * g.A
      rw [pow_succ, reeTheta_apply]
      ring
    · change (-g.C + 2 * g.A ^ h n * g.B - g.A ^ (2 * h n + 1)) +
        reeTheta n (-g.A) * (-g.B + g.A ^ (h n + 1)) = _
      simp only [map_neg, pow_succ, pow_two_h, reeTheta_apply]
      apply sub_eq_zero.mp
      ring_nf
      reduce_mod_char!

/-- Compare the row coefficients to KLM after the inverse coordinate substitution.
The Frobenius cube is entrywise; no finite-point argument replaces this matrix identity. -/
theorem wildRowMatrix_klmCube (n : ℕ) (r u v : ReeField n) :
    wildRowMatrix n r u v =
      (klmMatrix n (-reeTheta n r) (u - reeTheta n r * r)
        ((reeTheta n r) ^ 2 * r - v)).map (frobenius (ReeField n) 3) := by
  classical
  have : CharP (ReeField n) 3 := inferInstance
  letI := Fintype.ofFinite (ReeField n)
  have hf (z : ReeField n) : z ^ q n = z := by
    simpa only [Fintype.card_eq_nat_card, reeField_card] using FiniteField.pow_card z
  let z : Coordinates (ReeField n) := ⟨r, u, v⟩
  have hz : IsSolution n 0 z := fixed_coordinates_solution n r u v (hf r) (hf u) (hf v)
  have hc : auxiliary₃ n z = u ^ 3 - r ^ 2 * auxiliary₁ n z - r * auxiliary₂ n z := by
    linear_combination auxiliary_cubic_identity n 0 z hz
  have ha := auxiliary₆_polynomial n 0 z hz
  have hd := auxiliary₈_quadratic n 0 z hz
  obtain ⟨ht, hu, hv, hT, hU, hV⟩ := klmWildRow_coefficients n r u v
  rw [map_klmMatrix, ht, hu, hv, hT, hU, hV]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [wildRowMatrix, klmPolynomialMatrix, hd, ha, hc, auxiliary₁, auxiliary₂, z] <;>
    apply sub_eq_zero.mp <;> ring_nf <;> reduce_mod_char!

theorem wildRowMatrix_klmWild_inverse (n : ℕ) (g : ThreeGroup n (ReeField n)) :
    wildRowMatrix n g.A g.B g.C =
      (klmWildMatrixHom n g⁻¹).map (frobenius (ReeField n) 3) := by
  change wildRowMatrix n g.A g.B g.C =
    (klmMatrix n (klmCoordinates n g⁻¹).1 (klmCoordinates n g⁻¹).2.1
      (klmCoordinates n g⁻¹).2.2).map (frobenius (ReeField n) 3)
  rw [klmCoordinates_inverse_row]
  exact wildRowMatrix_klmCube n g.A g.B g.C

end Ree
