/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SeparableLang
public import Ladic.FiniteFieldRoots
public import Ree.TowerNormal
public import Ree.TowerFinite
public import Mathlib.FieldTheory.Galois.Basic

@[expose] public section

namespace Ree.CoordinateChange

variable {K : Type*} [Field K] [CharP K 3]
    (B : Type*) [Field B] [Algebra B K]

/-- Separability follows from the tame equation and the three Lang equations;
the ambient extension need not be perfect, normal or separable. -/
theorem coordinates_separable_of_quotient (n : ℕ) (S : K) (x : Coordinates K)
    (hx : IsSolution n S x)
    (hT : S ^ (q n - 1) ∈ (⊥ : IntermediateField B K)) :
    IsSeparable B x.R ∧ IsSeparable B x.U ∧ IsSeparable B x.V := by
  obtain ⟨t, ht⟩ := IntermediateField.mem_bot.mp hT
  have hq0 : ((q n : ℕ) : K) = 0 := by
    rw [q, Nat.cast_pow, CharP.cast_eq_zero, zero_pow (by omega)]
  have hm : ((q n - 1 : ℕ) : K) ≠ 0 := by
    rw [Nat.cast_sub (by have := q_pos n; omega), hq0, Nat.cast_one, zero_sub]
    exact neg_ne_zero.mpr one_ne_zero
  have hS : IsSeparable B S := Ladic.isSeparable_of_power (q n - 1) hm
    (by rw [← ht]; exact isSeparable_algebraMap t)
  have hR : IsSeparable B x.R := Ladic.isSeparable_of_lang 3 (2 * n + 1) (by omega)
    (by change IsSeparable B (lang n x.R); rw [hx.1]; exact hS)
  have hc (d : ℕ) : IsSeparable B (x.R ^ d * S) :=
    (separableClosure B K).mul_mem
      ((separableClosure B K).toSubfield.pow_mem hR d) hS
  refine ⟨hR, ?_, ?_⟩
  · apply Ladic.isSeparable_of_lang 3 (2 * n + 1) (by omega)
    change IsSeparable B (lang n x.U)
    rw [hx.2.1]
    exact hc _
  · apply Ladic.isSeparable_of_lang 3 (2 * n + 1) (by omega)
    change IsSeparable B (lang n x.V)
    rw [hx.2.2]
    exact hc _

theorem separable_coordinateField_of_quotient (n : ℕ) (S : K) (x : Coordinates K)
    (hx : IsSolution n S x)
    (hT : S ^ (q n - 1) ∈ (⊥ : IntermediateField B K)) :
    Algebra.IsSeparable B (IntermediateField.adjoin B ({x.R, x.U, x.V} : Set K)) := by
  have hs := coordinates_separable_of_quotient B n S x hx hT
  apply (IntermediateField.isSeparable_adjoin_iff_isSeparable B K).mpr
  intro a ha
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  rcases ha with rfl | rfl | rfl
  · exact hs.1
  · exact hs.2.1
  · exact hs.2.2

/-- The generated tower is a finite Galois extension of its quotient base,
provided the ambient extension is normal and its q-Frobenius-fixed constants
are in the base. This does not assert the full expected degree or group. -/
theorem finite_galois_coordinateField [Normal B K]
    (n : ℕ) (S : K) (x : Coordinates K) (hx : IsSolution n S x)
    (hT : S ^ (q n - 1) ∈ (⊥ : IntermediateField B K))
    (hfixed : ∀ a : K, a ^ q n = a → a ∈ (⊥ : IntermediateField B K)) :
    FiniteDimensional B (IntermediateField.adjoin B ({x.R, x.U, x.V} : Set K)) ∧
    IsGalois B (IntermediateField.adjoin B ({x.R, x.U, x.V} : Set K)) := by
  refine ⟨finiteDimensional_coordinateField B n x hx hT, ?_⟩
  exact isGalois_iff.mpr ⟨separable_coordinateField_of_quotient B n S x hx hT,
    normal_coordinateField_of_quotient B n S x hx hT hfixed⟩

/-- The constant-root condition is automatic from an embedding of a
q-element field in the base. No separate assertion about ambient roots is
required. The normal ambient extension may be the algebraic closure. -/
theorem finite_galois_coordinateField_of_constants [Normal B K]
    (n : ℕ) (S : K) (x : Coordinates K) (hx : IsSolution n S x)
    (hT : S ^ (q n - 1) ∈ (⊥ : IntermediateField B K))
    (k : Type*) [Field k] [Fintype k] (c : k →+* B) (hcard : Fintype.card k = q n) :
    FiniteDimensional B (IntermediateField.adjoin B ({x.R, x.U, x.V} : Set K)) ∧
    IsGalois B (IntermediateField.adjoin B ({x.R, x.U, x.V} : Set K)) := by
  apply finite_galois_coordinateField B n S x hx hT
  intro a ha
  obtain ⟨b, hb⟩ := Ladic.finiteField_root_in_range ((algebraMap B K).comp c)
    (a := a) (by rwa [hcard])
  exact IntermediateField.mem_bot.mpr ⟨c b, hb⟩

end Ree.CoordinateChange
