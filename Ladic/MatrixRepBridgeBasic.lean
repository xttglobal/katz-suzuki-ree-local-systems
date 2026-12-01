/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Suzuki.MonodromyRepresentation
public import Mathlib.RepresentationTheory.Irreducible

@[expose] public noncomputable section

/-! The small matrix/linear representation interface and basis transport. -/

namespace Ladic

open Matrix Representation Module Suzuki

variable {E G : Type} [Field E] [Group G] {d : ℕ}

def matrixRepresentation (ρ : MonodromyRep G E d) :
    Representation E G (Fin d → E) where
  toFun g := Matrix.toLin' (ρ g : Matrix (Fin d) (Fin d) E)
  map_one' := by ext v i; simp
  map_mul' g h := by rw [map_mul, Units.val_mul, Matrix.toLin'_mul]; rfl

@[simp] theorem matrixRepresentation_apply (ρ : MonodromyRep G E d) (g : G) (v : Fin d → E) :
    matrixRepresentation ρ g v = (ρ g : Matrix (Fin d) (Fin d) E) *ᵥ v := rfl

theorem matrixRepresentation_injective {ρ : MonodromyRep G E d}
    (hρ : Function.Injective ρ) : Function.Injective (matrixRepresentation ρ) := by
  intro g h hgh
  apply hρ
  apply Units.ext
  apply sub_eq_zero.mp
  apply Suzuki.matrix_eq_zero_of_mulVec
  intro v
  rw [Matrix.sub_mulVec]
  have hv := congrArg (fun f : Module.End E (Fin d → E) => f v) hgh
  exact sub_eq_zero.mpr hv

theorem matrix_irreducible_of_representation {ρ : MonodromyRep G E d}
    (hρ : (matrixRepresentation ρ).IsIrreducible) : IsIrreducibleMatrixRep ρ := by
  intro W hW
  rcases IsSimpleOrder.eq_bot_or_eq_top
      (⟨W, fun g v hv => hW g v hv⟩ : Subrepresentation (matrixRepresentation ρ)) with hb | ht
  · exact Or.inl (congrArg Subrepresentation.toSubmodule hb)
  · exact Or.inr (congrArg Subrepresentation.toSubmodule ht)

variable {V : Type} [AddCommMonoid V] [Module E V]

def representationInBasis (b : Basis (Fin d) E V) (ρ : Representation E G V) :
    MonodromyRep G E d :=
  (Units.mapEquiv (LinearMap.toMatrixAlgEquiv b).toMulEquiv).toMonoidHom.comp
    ρ.toHomUnits

theorem representationInBasis_toLin (b : Basis (Fin d) E V)
    (ρ : Representation E G V) (g : G) :
    (Units.mapEquiv (LinearMap.toMatrixAlgEquiv b).toMulEquiv).symm
      (representationInBasis b ρ g) = ρ.toHomUnits g :=
  MulEquiv.symm_apply_apply _ _

theorem representationInBasis_ne_one (b : Basis (Fin d) E V)
    (ρ : Representation E G V) {g : G} (hg : ρ g ≠ 1) :
    representationInBasis b ρ g ≠ 1 := by
  intro hh
  have he := congrArg (Units.mapEquiv (LinearMap.toMatrixAlgEquiv b).toMulEquiv).symm hh
  rw [representationInBasis_toLin, map_one] at he
  exact hg (congrArg Units.val he)

theorem representationInBasis_injective (b : Basis (Fin d) E V)
    (ρ : Representation E G V) (hρ : Function.Injective ρ) :
    Function.Injective (representationInBasis b ρ) := by
  intro g h hgh
  apply hρ
  have he := congrArg (Units.mapEquiv (LinearMap.toMatrixAlgEquiv b).toMulEquiv).symm hgh
  rw [representationInBasis_toLin, representationInBasis_toLin] at he
  exact congrArg Units.val he

end Ladic
