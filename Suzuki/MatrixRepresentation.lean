/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Suzuki.MonodromyRepresentation
public import Suzuki.BorelCharacterTheory

@[expose] public section

namespace Suzuki

open Matrix Representation Module

variable {E : Type} [Field E] {Γ : Type} [Group Γ] {d : ℕ}

/-- A monodromy representation, as a representation on the standard module. -/
noncomputable def MonodromyRep.toRep (ρ : MonodromyRep Γ E d) :
    Representation E Γ (Fin d → E) where
  toFun g := Matrix.toLin' (ρ g : Matrix (Fin d) (Fin d) E)
  map_one' := by
    ext v i
    simp
  map_mul' g h := by
    rw [map_mul, Units.val_mul, Matrix.toLin'_mul]
    rfl

@[simp] theorem MonodromyRep.toRep_apply (ρ : MonodromyRep Γ E d) (g : Γ) (v : Fin d → E) :
    ρ.toRep g v = (ρ g : Matrix (Fin d) (Fin d) E) *ᵥ v := rfl

theorem MonodromyRep.toRep_eq (ρ : MonodromyRep Γ E d) (g : Γ) :
    ρ.toRep g = Matrix.toLin' ((ρ g : GL (Fin d) E) : Matrix (Fin d) (Fin d) E) := rfl

theorem MonodromyRep.toRep_inv (ρ : MonodromyRep Γ E d) (g : Γ) :
    ρ.toRep g⁻¹ = Matrix.toLin' (((ρ g)⁻¹ : GL (Fin d) E) : Matrix (Fin d) (Fin d) E) := by
  rw [ρ.toRep_eq, map_inv]

theorem MonodromyRep.character_toRep (ρ : MonodromyRep Γ E d) (g : Γ) :
    ρ.toRep.character g =
      Matrix.trace ((ρ g : GL (Fin d) E) : Matrix (Fin d) (Fin d) E) := by
  show LinearMap.trace E (Fin d → E) (Matrix.toLin' _) = _
  rw [Matrix.trace_toLin'_eq]

/-- Conjugate monodromy representations have the same character. -/
theorem character_eq_of_matrixRepEquiv {ρ₁ ρ₂ : MonodromyRep Γ E d}
    (heq : MatrixRepEquiv ρ₁ ρ₂) (g : Γ) :
    ρ₂.toRep.character g = ρ₁.toRep.character g := by
  obtain ⟨P, hP⟩ := heq
  rw [MonodromyRep.character_toRep, MonodromyRep.character_toRep, hP g]
  show ((P : Matrix (Fin d) (Fin d) E) * (ρ₁ g : Matrix (Fin d) (Fin d) E) *
    ((P⁻¹ : GL (Fin d) E) : Matrix (Fin d) (Fin d) E)).trace = _
  rw [Matrix.trace_mul_cycle, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    Matrix.one_mul]

theorem finrank_stdModule (d : ℕ) : Module.finrank E (Fin d → E) = d := by
  simp

/-- Matrices are determined by their action on vectors. -/
theorem matrix_ext_of_mulVec {A B : Matrix (Fin d) (Fin d) E}
    (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B := by
  have hz : ∀ v, (A - B) *ᵥ v = 0 := fun v => by
    rw [Matrix.sub_mulVec, h v, sub_self]
  exact sub_eq_zero.mp (matrix_eq_zero_of_mulVec hz)

theorem MonodromyRep.toRep_injective {ρ : MonodromyRep Γ E d}
    (hinj : Function.Injective ρ) : Function.Injective ρ.toRep := by
  intro g g' hgg
  refine hinj (Units.ext (matrix_ext_of_mulVec fun v => ?_))
  simpa using congrArg (fun f : Module.End E (Fin d → E) => f v) hgg

section Irreducible

variable {ρ : MonodromyRep Γ E d}

theorem MonodromyRep.isIrreducible_toRep (hd : 0 < d)
    (h : IsIrreducibleMatrixRep ρ) : ρ.toRep.IsIrreducible := by
  haveI : Inhabited (Fin d) := ⟨⟨0, hd⟩⟩
  haveI : Nontrivial (Fin d → E) := Pi.nontrivial
  have hnt : Nontrivial (Subrepresentation ρ.toRep) :=
    ⟨⟨⊥, ⊤, fun hc => absurd (congrArg Subrepresentation.toSubmodule hc) bot_ne_top⟩⟩
  refine ⟨fun W => ?_⟩
  rcases h W.toSubmodule (fun g v hv => W.apply_mem_toSubmodule g hv) with hb | ht
  · exact Or.inl (Subrepresentation.toSubmodule_injective hb)
  · exact Or.inr (Subrepresentation.toSubmodule_injective ht)

theorem MonodromyRep.isIrreducibleMatrixRep_of_toRep
    (h : ρ.toRep.IsIrreducible) : IsIrreducibleMatrixRep ρ := by
  intro W hW
  rcases IsSimpleOrder.eq_bot_or_eq_top
      (⟨W, fun g v hv => hW g v hv⟩ : Subrepresentation ρ.toRep) with hb | ht
  · exact Or.inl (congrArg Subrepresentation.toSubmodule hb)
  · exact Or.inr (congrArg Subrepresentation.toSubmodule ht)

end Irreducible

section Hom

theorem mul_inv_eq_iff_mul {A B : Matrix (Fin d) (Fin d) E} {u : GL (Fin d) E} :
    A * (((u⁻¹ : GL (Fin d) E)) : Matrix (Fin d) (Fin d) E) = B ↔
      A = B * ((u : GL (Fin d) E) : Matrix (Fin d) (Fin d) E) := by
  constructor
  · rintro rfl
    rw [Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one]
  · rintro rfl
    rw [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]

variable (ρ σ : MonodromyRep Γ E d)

theorem map_intertwiners :
    (intertwiners ρ σ).map
        (Matrix.toLin' (R := E) (m := Fin d) (n := Fin d)).toLinearMap =
      (linHom ρ.toRep σ.toRep).invariants := by
  ext f
  simp only [Submodule.mem_map, LinearEquiv.coe_coe, mem_invariants, linHom_apply]
  constructor
  · rintro ⟨T, hT, rfl⟩
    intro g
    rw [mem_intertwiners_iff] at hT
    rw [ρ.toRep_inv, σ.toRep_eq, ← Matrix.toLin'_mul, ← Matrix.toLin'_mul, ← Matrix.mul_assoc]
    exact congrArg _ (mul_inv_eq_iff_mul.mpr (hT g).symm)
  · intro hf
    obtain ⟨T, rfl⟩ := (Matrix.toLin' (R := E) (m := Fin d) (n := Fin d)).surjective f
    refine ⟨T, ?_, rfl⟩
    rw [mem_intertwiners_iff]
    intro g
    have hg := hf g
    rw [ρ.toRep_inv, σ.toRep_eq, ← Matrix.toLin'_mul, ← Matrix.toLin'_mul,
      ← Matrix.mul_assoc] at hg
    exact (mul_inv_eq_iff_mul.mp
      ((Matrix.toLin' (R := E) (m := Fin d) (n := Fin d)).injective hg)).symm

/-- **The dictionary's `H^0(Hom(F,G))` is the space of `Γ`-invariants of
`Hom`.** -/
noncomputable def intertwinersEquiv :
    ↥(intertwiners ρ σ) ≃ₗ[E] ↥((linHom ρ.toRep σ.toRep).invariants) :=
  (Submodule.equivMapOfInjective _
      (Matrix.toLin' (R := E) (m := Fin d) (n := Fin d)).injective _).trans
    (LinearEquiv.ofEq _ _ (map_intertwiners ρ σ))

theorem homDim_eq_finrank_invariants :
    homDim ρ σ = Module.finrank E ↥((linHom ρ.toRep σ.toRep).invariants) :=
  (intertwinersEquiv ρ σ).finrank_eq

end Hom

end Suzuki
