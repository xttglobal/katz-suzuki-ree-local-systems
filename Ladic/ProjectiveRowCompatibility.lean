/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.GroupWithZero.Units.Lemmas

@[expose] public section

namespace Ladic

variable {k F J G : Type*} [Field k] [Field F] [Algebra k F]
  [Fintype J] [DecidableEq J] [Group G]

/-- A field automorphism realizes a matrix action on a fixed row up to nonzero scalar. -/
def RowCompatible (ρ : G →* Matrix J J F) (v : J → F)
    (g : G) (e : F ≃ₐ[k] F) : Prop :=
  ∃ a : F, a ≠ 0 ∧ ∀ i, e (v i) = a * Matrix.vecMul v (ρ g) i

omit [DecidableEq J] in
theorem aut_vecMul_fixed (e : F ≃ₐ[k] F) (v : J → F) (M : Matrix J J F)
    (hM : ∀ i j, e (M i j) = M i j) (i : J) :
    e (Matrix.vecMul v M i) = Matrix.vecMul (fun j => e (v j)) M i := by
  simp only [Matrix.vecMul, dotProduct, map_sum, map_mul, hM]

variable (ρ : G →* Matrix J J F) (v : J → F)

theorem rowCompatible_one : RowCompatible ρ v 1 (1 : F ≃ₐ[k] F) := by
  refine ⟨1, one_ne_zero, ?_⟩
  intro i
  simp only [map_one, AlgEquiv.one_apply, Matrix.vecMul_one, one_mul]

variable (hf : ∀ (e : F ≃ₐ[k] F) (g : G) i j, e (ρ g i j) = ρ g i j)

include hf

theorem rowCompatible_mul {g h : G} {e f : F ≃ₐ[k] F}
    (he : RowCompatible ρ v g e) (hh : RowCompatible ρ v h f) :
    RowCompatible ρ v (g * h) (e * f) := by
  obtain ⟨a, ha, he⟩ := he
  obtain ⟨b, hb, hh⟩ := hh
  have hv : (fun i => e (v i)) = a • Matrix.vecMul v (ρ g) := funext he
  refine ⟨e b * a, mul_ne_zero ((map_ne_zero e).mpr hb) ha, ?_⟩
  intro i
  change e (f (v i)) = _
  rw [hh i, map_mul, aut_vecMul_fixed e v (ρ h) (hf e h), hv,
    Matrix.smul_vecMul, Matrix.vecMul_vecMul, ← map_mul]
  exact (mul_assoc _ _ _).symm

theorem rowCompatible_inv {g : G} {e : F ≃ₐ[k] F}
    (he : RowCompatible ρ v g e) : RowCompatible ρ v g⁻¹ e⁻¹ := by
  obtain ⟨a, ha, he⟩ := he
  have hv : (fun i => e (v i)) = a • Matrix.vecMul v (ρ g) := funext he
  refine ⟨(e.symm a)⁻¹, inv_ne_zero ((map_ne_zero e.symm).mpr ha), ?_⟩
  intro i
  apply e.injective
  change e (e.symm (v i)) = e ((e.symm a)⁻¹ * Matrix.vecMul v (ρ g⁻¹) i)
  rw [e.apply_symm_apply, map_mul, map_inv₀, e.apply_symm_apply,
    aut_vecMul_fixed e v (ρ g⁻¹) (hf e g⁻¹), hv,
    Matrix.smul_vecMul, Matrix.vecMul_vecMul, ← map_mul,
    mul_inv_cancel, map_one, Matrix.vecMul_one]
  change v i = a⁻¹ * (a * v i)
  simp only [← mul_assoc, inv_mul_cancel₀ ha, one_mul]

/-- Matrices admitting a compatible field automorphism form a subgroup. -/
def compatibleMatrices : Subgroup G where
  carrier := {g | ∃ e : F ≃ₐ[k] F, RowCompatible ρ v g e}
  one_mem' := ⟨1, rowCompatible_one ρ v⟩
  mul_mem' := by
    rintro g h ⟨e, he⟩ ⟨f, hh⟩
    exact ⟨e * f, rowCompatible_mul ρ v hf he hh⟩
  inv_mem' := by
    rintro g ⟨e, he⟩
    exact ⟨e⁻¹, rowCompatible_inv ρ v hf he⟩

end Ladic
