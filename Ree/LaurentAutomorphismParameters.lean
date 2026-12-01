/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.LaurentFiniteConstants

@[expose] public section

/-! Every finite-field wild/tame coordinate formula is realized by a unique
automorphism of the constructed field. The proof uses the full degree and a
parameter count. This is a set parametrization. -/

namespace Ree.LaurentTower

open CoordinateChange

abbrev AutomorphismParameters (n : ℕ) :=
  (FiniteConstants n)ˣ × FiniteConstants n × FiniteConstants n × FiniteConstants n

noncomputable def parameterCoordinates (n : ℕ) (p : AutomorphismParameters n) :
    Coordinates (Extension n) :=
  wild n (constantEmbedding n p.2.1) (constantEmbedding n p.2.2.1)
    (constantEmbedding n p.2.2.2)
    (tame n (constantEmbedding n p.1.val) (coordinates n))

theorem automorphismParameters_card (n : ℕ) :
    Nat.card (AutomorphismParameters n) = q n ^ 3 * (q n - 1) := by
  classical
  rw [Nat.card_eq_fintype_card]
  simp only [AutomorphismParameters, Fintype.card_prod, Fintype.card_units, finiteConstants_card]
  ring

theorem automorphism_eq_of_coordinates (n : ℕ)
    (σ τ : Extension n ≃ₐ[Base n] Extension n)
    (he : map σ.toRingEquiv.toRingHom (coordinates n) =
      map τ.toRingEquiv.toRingHom (coordinates n)) : σ = τ := by
  have hR : σ (coordinates n).R = τ (coordinates n).R := congrArg Coordinates.R he
  have hU : σ (coordinates n).U = τ (coordinates n).U := congrArg Coordinates.U he
  have hV : σ (coordinates n).V = τ (coordinates n).V := congrArg Coordinates.V he
  apply AlgEquiv.ext
  intro z
  have hz : z ∈ IntermediateField.adjoin (Base n)
      ({(coordinates n).R, (coordinates n).U, (coordinates n).V} : Set (Extension n)) := by
    rw [generators]
    trivial
  refine IntermediateField.adjoin_induction (Base n) (p := fun z _ => σ z = τ z)
    ?_ ?_ ?_ ?_ ?_ hz
  · intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact hR
    · exact hU
    · exact hV
  · intro b
    rw [σ.commutes, τ.commutes]
  · intro x y _ _ hx hy
    simp only [map_add, hx, hy]
  · intro x _ hx
    simp only [map_inv₀, hx]
  · intro x y _ _ hx hy
    simp only [map_mul, hx, hy]

theorem automorphism_has_parameters (n : ℕ) (σ : Extension n ≃ₐ[Base n] Extension n) :
    ∃ p : AutomorphismParameters n,
      parameterCoordinates n p = map σ.toRingEquiv.toRingHom (coordinates n) := by
  have hT : σ (pole n ^ (q n - 1)) = pole n ^ (q n - 1) := by
    rw [quotient_equation, σ.commutes]
  obtain ⟨η, hη, hS⟩ := pole_weight_of_quotient_fixed (Base n) n (pole n) σ.toAlgHom hT
  change σ (pole n) = η * pole n at hS
  have hη₀ : η ≠ 0 := by
    intro he
    rw [he, zero_mul] at hS
    exact pole_ne_zero n (σ.injective (hS.trans (map_zero σ).symm))
  obtain ⟨η₀, hη₀map⟩ := fixed_constant_in_range n η hη
  have hη₀ne : η₀ ≠ 0 := by
    intro he
    apply hη₀
    rw [← hη₀map, he, map_zero]
  have hy : IsSolution n (η * pole n) (map σ.toRingEquiv.toRingHom (coordinates n)) := by
    have hh := map_solution n (pole n) (coordinates n) σ.toRingEquiv.toRingHom (equations n)
    change IsSolution n (σ (pole n)) _ at hh
    rwa [hS] at hh
  obtain ⟨A, B, C, hA, hB, hC, hw⟩ := solution_wild_exists n (η * pole n)
    (tame n η (coordinates n)) (map σ.toRingEquiv.toRingHom (coordinates n))
    (tame_solution n (pole n) η (coordinates n) hη (equations n)) hy
  obtain ⟨a, ha⟩ := fixed_constant_in_range n A hA
  obtain ⟨b, hb⟩ := fixed_constant_in_range n B hB
  obtain ⟨c, hc⟩ := fixed_constant_in_range n C hC
  refine ⟨⟨Units.mk0 η₀ hη₀ne, a, b, c⟩, ?_⟩
  change wild n (constantEmbedding n a) (constantEmbedding n b) (constantEmbedding n c)
    (tame n (constantEmbedding n η₀) (coordinates n)) = _
  rw [ha, hb, hc, hη₀map]
  exact hw

noncomputable def automorphismParameters (n : ℕ) (σ : Extension n ≃ₐ[Base n] Extension n) :
    AutomorphismParameters n := (automorphism_has_parameters n σ).choose

theorem automorphismParameters_spec (n : ℕ) (σ : Extension n ≃ₐ[Base n] Extension n) :
    parameterCoordinates n (automorphismParameters n σ) =
      map σ.toRingEquiv.toRingHom (coordinates n) := (automorphism_has_parameters n σ).choose_spec

theorem automorphismParameters_injective (n : ℕ) : Function.Injective (automorphismParameters n) := by
  intro σ τ he
  apply automorphism_eq_of_coordinates n σ τ
  exact (automorphismParameters_spec n σ).symm.trans
    ((congrArg (parameterCoordinates n) he).trans (automorphismParameters_spec n τ))

theorem automorphismParameters_bijective (n : ℕ) : Function.Bijective (automorphismParameters n) := by
  apply (Nat.bijective_iff_injective_and_card _).mpr
  refine ⟨automorphismParameters_injective n, ?_⟩
  rw [IsGalois.card_aut_eq_finrank, full_degree, automorphismParameters_card]

noncomputable def automorphismParameterEquiv (n : ℕ) :
    (Extension n ≃ₐ[Base n] Extension n) ≃ AutomorphismParameters n :=
  Equiv.ofBijective (automorphismParameters n) (automorphismParameters_bijective n)

noncomputable def coordinateAutomorphism (n : ℕ) (p : AutomorphismParameters n) :
    Extension n ≃ₐ[Base n] Extension n := (automorphismParameterEquiv n).symm p

theorem coordinateAutomorphism_spec (n : ℕ) (p : AutomorphismParameters n) :
    map (coordinateAutomorphism n p).toRingEquiv.toRingHom (coordinates n) =
      parameterCoordinates n p := by
  have hp : automorphismParameters n (coordinateAutomorphism n p) = p :=
    (automorphismParameterEquiv n).apply_symm_apply p
  exact (automorphismParameters_spec n (coordinateAutomorphism n p)).symm.trans
    (congrArg (parameterCoordinates n) hp)

theorem coordinateAutomorphism_exists_unique (n : ℕ) (p : AutomorphismParameters n) :
    ∃! σ : Extension n ≃ₐ[Base n] Extension n,
      map σ.toRingEquiv.toRingHom (coordinates n) = parameterCoordinates n p := by
  refine ⟨coordinateAutomorphism n p, coordinateAutomorphism_spec n p, ?_⟩
  intro σ hσ
  exact automorphism_eq_of_coordinates n σ _ (hσ.trans (coordinateAutomorphism_spec n p).symm)

end Ree.LaurentTower
