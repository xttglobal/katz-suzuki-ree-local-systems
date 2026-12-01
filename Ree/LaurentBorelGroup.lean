/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.CoordinateBorelGroup
public import Ree.LaurentAutomorphismParameters

@[expose] public section

/-! The Galois group of the constructed Laurent field is the explicit
coordinate semidirect product. Coordinate substitution reverses multiplication;
the group isomorphism therefore uses the inverse coordinate transformation.
This does not identify this field with the Gross cover or the coordinate group
with a matrix subgroup of the full Ree group. -/

namespace Ree.LaurentTower

open CoordinateChange

noncomputable def borelParameters (n : ℕ) : CoordinateBorelGroup n ≃ AutomorphismParameters n where
  toFun g := (g.right, g.left.A, g.left.B, g.left.C)
  invFun p := ⟨⟨p.2.1, p.2.2.1, p.2.2.2⟩, p.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Inversion corrects the contravariance of substitution on coordinate functions. -/
noncomputable def borelAutomorphism (n : ℕ) (g : CoordinateBorelGroup n) :
    Extension n ≃ₐ[Base n] Extension n :=
  coordinateAutomorphism n (borelParameters n (g⁻¹))

theorem borelAutomorphism_coordinates (n : ℕ) (g : CoordinateBorelGroup n) :
    map (borelAutomorphism n g).toRingEquiv.toRingHom (coordinates n) =
      CoordinateBorelGroup.action (constantEmbedding n) (g⁻¹) (coordinates n) :=
  coordinateAutomorphism_spec n (borelParameters n (g⁻¹))

theorem automorphism_map_borel_action (n : ℕ) (σ : Extension n ≃ₐ[Base n] Extension n)
    (g : CoordinateBorelGroup n) (x : Coordinates (Extension n)) :
    map σ.toRingEquiv.toRingHom (CoordinateBorelGroup.action (constantEmbedding n) g x) =
      CoordinateBorelGroup.action (constantEmbedding n) g (map σ.toRingEquiv.toRingHom x) := by
  apply CoordinateBorelGroup.map_action
  intro a
  change σ (algebraMap (Base n) (Extension n) (finiteConstants n a)) = _
  exact σ.commutes _

theorem borelAutomorphism_mul (n : ℕ) (g f : CoordinateBorelGroup n) :
    borelAutomorphism n (g * f) = borelAutomorphism n g * borelAutomorphism n f := by
  apply automorphism_eq_of_coordinates
  rw [borelAutomorphism_coordinates, mul_inv_rev, CoordinateBorelGroup.action_mul]
  change _ = map (borelAutomorphism n g).toRingEquiv.toRingHom
    (map (borelAutomorphism n f).toRingEquiv.toRingHom (coordinates n))
  rw [borelAutomorphism_coordinates, automorphism_map_borel_action,
    borelAutomorphism_coordinates]

theorem borelAutomorphism_one (n : ℕ) : borelAutomorphism n 1 = 1 := by
  apply automorphism_eq_of_coordinates
  rw [borelAutomorphism_coordinates, inv_one, CoordinateBorelGroup.action_one]
  rfl

noncomputable def borelAutomorphismHom (n : ℕ) :
    CoordinateBorelGroup n →* (Extension n ≃ₐ[Base n] Extension n) where
  toFun := borelAutomorphism n
  map_one' := borelAutomorphism_one n
  map_mul' := borelAutomorphism_mul n

theorem borelAutomorphism_bijective (n : ℕ) : Function.Bijective (borelAutomorphism n) :=
  (automorphismParameterEquiv n).symm.bijective.comp
    ((borelParameters n).bijective.comp inv_bijective)

/-- The Galois group, with multiplication and no realization hypothesis. -/
noncomputable def borelGaloisEquiv (n : ℕ) :
    CoordinateBorelGroup n ≃* (Extension n ≃ₐ[Base n] Extension n) :=
  MulEquiv.ofBijective (borelAutomorphismHom n) (borelAutomorphism_bijective n)

theorem borelGaloisEquiv_coordinates (n : ℕ) (g : CoordinateBorelGroup n) :
    map (borelGaloisEquiv n g).toRingEquiv.toRingHom (coordinates n) =
      CoordinateBorelGroup.action (constantEmbedding n) (g⁻¹) (coordinates n) :=
  borelAutomorphism_coordinates n g

end Ree.LaurentTower
