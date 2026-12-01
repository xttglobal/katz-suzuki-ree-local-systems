/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalEquationField
public import Ree.LaurentBorelGroup
public import Ree.TowerCoordinateTransport

@[expose] public section

/-! Restriction identifies the Laurent and rational equation Galois groups.
Surjectivity is proved by realizing the images of the three rational
generators in the already checked Laurent automorphism orbit. -/

namespace Ree.LaurentTower

open CoordinateChange

/-- Every solution with the original tame quotient is realized by a local
automorphism. The proof uses the wild/tame parameter realization. -/
theorem solution_automorphism_exists (n : ℕ) (T : Extension n)
    (y : Coordinates (Extension n)) (hy : IsSolution n T y)
    (hq : pole n ^ (q n - 1) = T ^ (q n - 1)) :
    ∃ σ : Extension n ≃ₐ[Base n] Extension n,
      mapCoordinates σ.toRingEquiv.toRingHom (coordinates n) = y := by
  obtain ⟨η, A, B, C, hη₀, hη, hA, hB, hC, hw⟩ :=
    solution_wild_tame_exists n (pole n) T (pole_ne_zero n)
      (coordinates n) y (equations n) hy hq
  obtain ⟨η₀, hηmap⟩ := fixed_constant_in_range n η hη
  obtain ⟨a, ha⟩ := fixed_constant_in_range n A hA
  obtain ⟨b, hb⟩ := fixed_constant_in_range n B hB
  obtain ⟨c, hc⟩ := fixed_constant_in_range n C hC
  have hη₀ne : η₀ ≠ 0 := by
    intro he
    apply hη₀
    rw [← hηmap, he, map_zero]
  let p : AutomorphismParameters n := (Units.mk0 η₀ hη₀ne, a, b, c)
  refine ⟨coordinateAutomorphism n p, ?_⟩
  have hs := coordinateAutomorphism_spec n p
  change mapCoordinates (coordinateAutomorphism n p).toRingEquiv.toRingHom (coordinates n) =
    wild n (constantEmbedding n a) (constantEmbedding n b) (constantEmbedding n c)
      (tame n (constantEmbedding n η₀) (coordinates n)) at hs
  rw [ha, hb, hc, hηmap, hw] at hs
  exact hs

end Ree.LaurentTower

namespace Ree.RationalEquationField

open CoordinateChange

/-- Restrict a Laurent-base automorphism to the normal rational subfield. -/
noncomputable def restriction (n : ℕ) :
    (LaurentTower.Extension n ≃ₐ[LaurentTower.Base n] LaurentTower.Extension n) →*
      (embeddedField n ≃ₐ[Base n] embeddedField n) :=
  (AlgEquiv.restrictNormalHom (embeddedField n)).comp (AlgEquiv.restrictScalarsHom (Base n))

theorem restriction_commutes (n : ℕ)
    (σ : LaurentTower.Extension n ≃ₐ[LaurentTower.Base n] LaurentTower.Extension n)
    (x : embeddedField n) :
    (restriction n σ x : LaurentTower.Extension n) = σ (x : LaurentTower.Extension n) :=
  AlgEquiv.restrictNormal_commutes (σ.restrictScalars (Base n)) (embeddedField n) x

theorem restriction_coordinates (n : ℕ)
    (σ : LaurentTower.Extension n ≃ₐ[LaurentTower.Base n] LaurentTower.Extension n) :
    mapCoordinates (embeddedField n).val.toRingHom
        (mapCoordinates (restriction n σ).toRingEquiv.toRingHom (coordinates n)) =
      mapCoordinates σ.toRingEquiv.toRingHom (LaurentTower.coordinates n) := by
  apply Coordinates.ext <;> exact restriction_commutes n σ _

theorem restriction_injective (n : ℕ) : Function.Injective (restriction n) := by
  intro σ τ he
  apply LaurentTower.automorphism_eq_of_coordinates n σ τ
  change mapCoordinates σ.toRingEquiv.toRingHom (LaurentTower.coordinates n) =
    mapCoordinates τ.toRingEquiv.toRingHom (LaurentTower.coordinates n)
  rw [← restriction_coordinates, ← restriction_coordinates, he]

theorem restriction_surjective (n : ℕ) : Function.Surjective (restriction n) := by
  intro τ
  let f : embeddedField n →ₐ[Base n] LaurentTower.Extension n :=
    (embeddedField n).val.comp τ.toAlgHom
  have hy := mapCoordinates_solution n (pole n) (coordinates n) f.toRingHom (equations n)
  have hq : LaurentTower.pole n ^ (q n - 1) = f (pole n) ^ (q n - 1) := by
    rw [← map_pow, quotient_equation, f.commutes, pole_pow_in_base]
  obtain ⟨σ, hσ⟩ := LaurentTower.solution_automorphism_exists n (f (pole n))
    (mapCoordinates f.toRingHom (coordinates n)) hy hq
  refine ⟨σ, ?_⟩
  apply algEquiv_eq_of_coordinates (Base n) (coordinates n) (generators n)
  apply mapCoordinates_injective (embeddedField n).val.toRingHom
  exact (restriction_coordinates n σ).trans hσ

/-- All rational automorphisms extend uniquely to the Laurent equation field,
and restriction is an isomorphism of groups. -/
noncomputable def restrictionEquiv (n : ℕ) :
    (LaurentTower.Extension n ≃ₐ[LaurentTower.Base n] LaurentTower.Extension n) ≃*
      (embeddedField n ≃ₐ[Base n] embeddedField n) :=
  MulEquiv.ofBijective (restriction n) ⟨restriction_injective n, restriction_surjective n⟩

noncomputable def borelGaloisEquiv (n : ℕ) :
    CoordinateBorelGroup n ≃* (embeddedField n ≃ₐ[Base n] embeddedField n) :=
  (LaurentTower.borelGaloisEquiv n).trans (restrictionEquiv n)

/-- The rational action has exactly the original wild/tame labels, observed
through the injective embedding. Inversion accounts for contravariance. -/
theorem borel_coordinates (n : ℕ) (g : CoordinateBorelGroup n) :
    mapCoordinates (embeddedField n).val.toRingHom
        (mapCoordinates (borelGaloisEquiv n g).toRingEquiv.toRingHom (coordinates n)) =
      CoordinateBorelGroup.action (LaurentTower.constantEmbedding n) (g⁻¹)
        (LaurentTower.coordinates n) :=
  (restriction_coordinates n (LaurentTower.borelGaloisEquiv n g)).trans
    (LaurentTower.borelGaloisEquiv_coordinates n g)

theorem full_degree (n : ℕ) :
    Module.finrank (Base n) (embeddedField n) = q n ^ 3 * (q n - 1) := by
  rw [← IsGalois.card_aut_eq_finrank]
  rw [← Nat.card_congr (restrictionEquiv n).toEquiv,
    IsGalois.card_aut_eq_finrank, LaurentTower.full_degree]

/-- The rational automorphisms preserve the restricted valuation. -/
theorem automorphism_preserves_valuation (n : ℕ)
    (τ : embeddedField n ≃ₐ[Base n] embeddedField n) (x : embeddedField n) :
    LaurentTower.valuation n (τ x : LaurentTower.Extension n) =
      LaurentTower.valuation n (x : LaurentTower.Extension n) := by
  obtain ⟨σ, rfl⟩ := restriction_surjective n τ
  rw [restriction_commutes]
  exact LaurentTower.automorphism_preserves_valuation n σ x

end Ree.RationalEquationField
