/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.TowerFieldComparison

@[expose] public section

namespace Ree.CoordinateChange

variable {K L M : Type*} [Field K] [Field L] [Field M]

theorem mapCoordinates_comp (f : K →+* L) (g : L →+* M) (x : Coordinates K) :
    mapCoordinates (g.comp f) x = mapCoordinates g (mapCoordinates f x) := rfl

theorem mapCoordinates_injective (f : K →+* L) : Function.Injective (mapCoordinates f) := by
  intro x y he
  exact Coordinates.ext (f.injective (congrArg Coordinates.R he))
    (f.injective (congrArg Coordinates.U he)) (f.injective (congrArg Coordinates.V he))

theorem mapCoordinates_wild (f : K →+* L) (n : ℕ) (A B C : K) (x : Coordinates K) :
    mapCoordinates f (wild n A B C x) =
      wild n (f A) (f B) (f C) (mapCoordinates f x) := by
  ext <;> simp only [mapCoordinates, wild, map_add, map_mul, map_pow, map_ofNat]

theorem mapCoordinates_tame (f : K →+* L) (n : ℕ) (η : K) (x : Coordinates K) :
    mapCoordinates f (tame n η x) = tame n (f η) (mapCoordinates f x) := by
  ext <;> simp only [mapCoordinates, tame, map_mul, map_pow]

/-- Nonzero equal tame quotients put the two solutions in the same wild/tame orbit. -/
theorem solution_wild_tame_exists [CharP K 3] (n : ℕ) (S T : K) (hS : S ≠ 0)
    (x y : Coordinates K) (hx : IsSolution n S x) (hy : IsSolution n T y)
    (hquot : S ^ (q n - 1) = T ^ (q n - 1)) :
    ∃ η A B C : K, η ≠ 0 ∧ η ^ q n = η ∧ A ^ q n = A ∧ B ^ q n = B ∧
      C ^ q n = C ∧ wild n A B C (tame n η x) = y := by
  have hT : T ≠ 0 := by
    intro ht
    have hz : S ^ (q n - 1) = 0 := by
      rw [hquot, ht, zero_pow (Nat.sub_pos_of_lt (q_gt_one n)).ne']
    exact hS (eq_zero_of_pow_eq_zero hz)
  let η := T / S
  have he : η ^ (q n - 1) = 1 := by
    dsimp [η]
    rw [div_pow, ← hquot, div_self (pow_ne_zero _ hS)]
  have hη : η ^ q n = η := by
    rw [show q n = (q n - 1) + 1 by have := q_pos n; omega, pow_succ, he, one_mul]
  have ht : IsSolution n T (tame n η x) := by
    have ht := tame_solution n S η x hη hx
    rwa [show η * S = T from div_mul_cancel₀ T hS] at ht
  obtain ⟨A, B, C, hA, hB, hC, hw⟩ := solution_wild_exists n T (tame n η x) y ht hy
  exact ⟨η, A, B, C, div_ne_zero hT hS, hη, hA, hB, hC, hw⟩

variable (B : Type*) [Field B] [Algebra B K] [Algebra B L]

/-- A generating triple determines a base-field isomorphism uniquely. -/
theorem algEquiv_eq_of_coordinates (x : Coordinates K)
    (hgen : IntermediateField.adjoin B ({x.R, x.U, x.V} : Set K) = ⊤)
    (e f : K ≃ₐ[B] L)
    (he : mapCoordinates e.toRingEquiv.toRingHom x = mapCoordinates f.toRingEquiv.toRingHom x) :
    e = f := by
  apply AlgEquiv.ext
  intro z
  have hz : z ∈ IntermediateField.adjoin B ({x.R, x.U, x.V} : Set K) := by
    rw [hgen]
    trivial
  refine IntermediateField.adjoin_induction B (p := fun z _ => e z = f z)
    ?_ ?_ ?_ ?_ ?_ hz
  · intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact congrArg Coordinates.R he
    · exact congrArg Coordinates.U he
    · exact congrArg Coordinates.V he
  · intro b
    rw [e.commutes, f.commutes]
  · intro x y _ _ hx hy
    simp only [map_add, hx, hy]
  · intro x _ hx
    simp only [map_inv₀, hx]
  · intro x y _ _ hx hy
    simp only [map_mul, hx, hy]

/-- Adjust any isomorphism by an automorphism taking the desired target
triple to its current image. This argument is independent of the concrete
construction of either field. -/
theorem equiv_matching_of_orbit (x : Coordinates K) (y : Coordinates L)
    (hgen : IntermediateField.adjoin B ({x.R, x.U, x.V} : Set K) = ⊤)
    (e₀ : K ≃ₐ[B] L)
    (horbit : ∃ σ : L ≃ₐ[B] L, mapCoordinates σ.toRingEquiv.toRingHom y =
      mapCoordinates e₀.toRingEquiv.toRingHom x) :
    ∃! e : K ≃ₐ[B] L, mapCoordinates e.toRingEquiv.toRingHom x = y := by
  obtain ⟨σ, hσ⟩ := horbit
  have he : mapCoordinates (e₀.trans σ.symm).toRingEquiv.toRingHom x = y := by
    change mapCoordinates σ.symm.toRingEquiv.toRingHom
      (mapCoordinates e₀.toRingEquiv.toRingHom x) = y
    rw [← hσ]
    apply Coordinates.ext <;> exact σ.symm_apply_apply _
  refine ⟨e₀.trans σ.symm, he, ?_⟩
  intro e he'
  exact algEquiv_eq_of_coordinates B x hgen e _ (he'.trans he.symm)

/-- Conjugation transports an automorphism through the coordinate map. -/
theorem mapCoordinates_autCongr (e : K ≃ₐ[B] L) (σ : L ≃ₐ[B] L) (x : Coordinates K) :
    mapCoordinates e.toRingEquiv.toRingHom
        (mapCoordinates (e.symm.autCongr σ).toRingEquiv.toRingHom x) =
      mapCoordinates σ.toRingEquiv.toRingHom (mapCoordinates e.toRingEquiv.toRingHom x) := by
  apply Coordinates.ext <;>
    change e (e.symm (σ (e _))) = σ (e _) <;> rw [e.apply_symm_apply]

theorem autCongr_wild_coordinates (e : K ≃ₐ[B] L) (σ : L ≃ₐ[B] L)
    (n : ℕ) (A C D : B) (x : Coordinates K)
    (hσ : mapCoordinates σ.toRingEquiv.toRingHom (mapCoordinates e.toRingEquiv.toRingHom x) =
      wild n (algebraMap B L A) (algebraMap B L C) (algebraMap B L D)
        (mapCoordinates e.toRingEquiv.toRingHom x)) :
    mapCoordinates (e.symm.autCongr σ).toRingEquiv.toRingHom x =
      wild n (algebraMap B K A) (algebraMap B K C) (algebraMap B K D) x := by
  apply mapCoordinates_injective e.toRingEquiv.toRingHom
  rw [mapCoordinates_autCongr, hσ, mapCoordinates_wild]
  change _ = wild n (e (algebraMap B K A)) (e (algebraMap B K C))
    (e (algebraMap B K D)) _
  rw [e.commutes, e.commutes, e.commutes]

theorem autCongr_tame_coordinates (e : K ≃ₐ[B] L) (σ : L ≃ₐ[B] L)
    (n : ℕ) (η : B) (x : Coordinates K)
    (hσ : mapCoordinates σ.toRingEquiv.toRingHom (mapCoordinates e.toRingEquiv.toRingHom x) =
      tame n (algebraMap B L η) (mapCoordinates e.toRingEquiv.toRingHom x)) :
    mapCoordinates (e.symm.autCongr σ).toRingEquiv.toRingHom x =
      tame n (algebraMap B K η) x := by
  apply mapCoordinates_injective e.toRingEquiv.toRingHom
  rw [mapCoordinates_autCongr, hσ, mapCoordinates_tame]
  change _ = tame n (e (algebraMap B K η)) _
  rw [e.commutes]

end Ree.CoordinateChange
