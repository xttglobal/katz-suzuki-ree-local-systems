/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.LaurentAutomorphismParameters

@[expose] public section

/-! Automorphisms realizing every finite-field wild translation and tame
scaling, together with their laws on the corrected coordinates. -/

namespace Ree.LaurentTower

open CoordinateChange

private theorem tame_one (n : ℕ) (x : Coordinates (Extension n)) : tame n 1 x = x := by
  apply Coordinates.ext <;> simp [tame]

private theorem wild_zero (n : ℕ) (x : Coordinates (Extension n)) : wild n 0 0 0 x = x := by
  apply Coordinates.ext
  · simp [wild]
  · simp only [wild, zero_pow (h_pos n).ne', zero_mul, add_zero]
  · simp only [wild, zero_pow (h_pos n).ne',
      zero_pow (Nat.mul_pos (show 0 < (2 : ℕ) by decide) (h_pos n)).ne',
      mul_zero, zero_mul, add_zero]

noncomputable def wildAutomorphism (n : ℕ) (a b c : FiniteConstants n) :
    Extension n ≃ₐ[Base n] Extension n := coordinateAutomorphism n (1, a, b, c)

noncomputable def tameAutomorphism (n : ℕ) (η : (FiniteConstants n)ˣ) :
    Extension n ≃ₐ[Base n] Extension n := coordinateAutomorphism n (η, 0, 0, 0)

theorem wildAutomorphism_coordinates (n : ℕ) (a b c : FiniteConstants n) :
    map (wildAutomorphism n a b c).toRingEquiv.toRingHom (coordinates n) =
      wild n (constantEmbedding n a) (constantEmbedding n b) (constantEmbedding n c)
        (coordinates n) := by
  have hh := coordinateAutomorphism_spec n (1, a, b, c)
  change map (wildAutomorphism n a b c).toRingEquiv.toRingHom (coordinates n) =
    wild n (constantEmbedding n a) (constantEmbedding n b) (constantEmbedding n c)
      (tame n (constantEmbedding n 1) (coordinates n)) at hh
  rw [map_one, tame_one] at hh
  exact hh

theorem tameAutomorphism_coordinates (n : ℕ) (η : (FiniteConstants n)ˣ) :
    map (tameAutomorphism n η).toRingEquiv.toRingHom (coordinates n) =
      tame n (constantEmbedding n η.val) (coordinates n) := by
  have hh := coordinateAutomorphism_spec n (η, 0, 0, 0)
  change map (tameAutomorphism n η).toRingEquiv.toRingHom (coordinates n) =
    wild n (constantEmbedding n 0) (constantEmbedding n 0) (constantEmbedding n 0)
      (tame n (constantEmbedding n η.val) (coordinates n)) at hh
  simp only [map_zero] at hh
  rw [wild_zero] at hh
  exact hh

/-- Every finite-field wild translation acts on the corrected coordinates
with the same formula. Its automorphism and valuation preservation are
constructed, with no original action hypothesis left to supply. -/
theorem corrected_wildAutomorphism (n : ℕ) (E : Base n) (hE : baseValuation n E ≤ 1)
    (u : Extension n)
    (hu : u ^ (q n - 1) = 1 + algebraMap (Base n) (Extension n) E / pole n ^ (q n - 1))
    (hnear : valuation n (u - 1) < 1)
    (y : Coordinates (Extension n)) (hy : IsSolution n (pole n * u) y)
    (hc : Close (valuation n) y (coordinates n)) (a b c : FiniteConstants n) :
    map (wildAutomorphism n a b c).toRingEquiv.toRingHom y =
      wild n (constantEmbedding n a) (constantEmbedding n b) (constantEmbedding n c) y :=
  corrected_wild_action n E hE u hu hnear y hy hc (wildAutomorphism n a b c)
    (constantEmbedding n a) (constantEmbedding n b) (constantEmbedding n c)
    (constant_pow_q n a) (constant_pow_q n b) (constant_pow_q n c)
    (wildAutomorphism_coordinates n a b c)

/-- Every finite-field tame scalar acts on the corrected coordinates with
the same three weights; the scaling automorphism is constructed. -/
theorem corrected_tameAutomorphism (n : ℕ) (E : Base n) (hE : baseValuation n E ≤ 1)
    (u : Extension n)
    (hu : u ^ (q n - 1) = 1 + algebraMap (Base n) (Extension n) E / pole n ^ (q n - 1))
    (hnear : valuation n (u - 1) < 1)
    (y : Coordinates (Extension n)) (hy : IsSolution n (pole n * u) y)
    (hc : Close (valuation n) y (coordinates n)) (η : (FiniteConstants n)ˣ) :
    map (tameAutomorphism n η).toRingEquiv.toRingHom y =
      tame n (constantEmbedding n η.val) y :=
  corrected_tame_action n E hE u hu hnear y hy hc (tameAutomorphism n η)
    (constantEmbedding n η.val) (constant_pow_q n η.val) (tameAutomorphism_coordinates n η)

end Ree.LaurentTower
