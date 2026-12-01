/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Suzuki.MonodromyStatement
public import Mathlib.Tactic.Group
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public noncomputable section

/-! # Abstract matrix monodromy representations

This module proves statements about group homomorphisms into GL, their
images, invariant subspaces and intertwiners. Finite image alone does not
prove continuity of an arbitrary homomorphism.

Surjective precomposition preserves the image and irreducibility; Schur's
lemma compares irreducible representations. These become sheaf statements
only after the missing geometric and cohomological interfaces are supplied.
-/

namespace Suzuki

open Matrix

universe u

variable {E : Type} [Field E] {Γ Γ' : Type} [Group Γ] [Group Γ'] {d : ℕ}

/-- An abstract matrix representation. -/
abbrev MonodromyRep (Γ : Type) [Group Γ] (E : Type) [Field E] (d : ℕ) : Type :=
  Γ →* GL (Fin d) E

/-- The image subgroup, to model geometric monodromy after the comparison. -/
def geomMonodromy (ρ : MonodromyRep Γ E d) : Subgroup (GL (Fin d) E) := ρ.range

theorem mem_geomMonodromy_iff {ρ : MonodromyRep Γ E d} {x : GL (Fin d) E} :
    x ∈ geomMonodromy ρ ↔ ∃ g, ρ g = x := Iff.rfl

/-- **Row 4, sheaf side.**  Pullback along a morphism whose induced map on
fundamental groups is surjective -- in particular along a radicial surjective
morphism, by SGA1 IX 4.10, and along the finite etale descent that is
surjective by construction -- leaves the geometric monodromy group unchanged,
on the nose. -/
theorem geomMonodromy_comp_of_surjective (ρ : MonodromyRep Γ E d) (f : Γ' →* Γ)
    (hf : Function.Surjective f) : geomMonodromy (ρ.comp f) = geomMonodromy ρ := by
  ext x
  simp only [geomMonodromy, MonoidHom.mem_range, MonoidHom.coe_comp, Function.comp_apply]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨f y, rfl⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨z, rfl⟩ := hf y
    exact ⟨z, rfl⟩

/-- Irreducibility of a lisse sheaf depends only on its geometric monodromy
group: two sheaves with the same monodromy image have the same invariant
subspaces. -/
theorem IsIrreducibleMatrixRep.of_geomMonodromy_eq {ρ₁ : MonodromyRep Γ E d}
    {ρ₂ : MonodromyRep Γ' E d} (h₁ : IsIrreducibleMatrixRep ρ₁)
    (h : geomMonodromy ρ₂ = geomMonodromy ρ₁) : IsIrreducibleMatrixRep ρ₂ := by
  intro W hW
  refine h₁ W ?_
  intro g v hv
  have hmem : ρ₁ g ∈ geomMonodromy ρ₂ := by
    rw [h]; exact ⟨g, rfl⟩
  obtain ⟨z, hz⟩ := hmem
  rw [← hz]
  exact hW z v hv

/-- **Row 4, second half.**  Pullback along a morphism surjective on `pi_1`
preserves irreducibility, because an invariant subspace for the pullback is an
invariant subspace for the original sheaf. -/
theorem IsIrreducibleMatrixRep.comp_of_surjective {ρ : MonodromyRep Γ E d}
    (h : IsIrreducibleMatrixRep ρ) {f : Γ' →* Γ} (hf : Function.Surjective f) :
    IsIrreducibleMatrixRep (ρ.comp f) :=
  h.of_geomMonodromy_eq (geomMonodromy_comp_of_surjective ρ f hf)

/-- An isomorphism of lisse sheaves: the two monodromy representations are
conjugate in `GL_d(E)`. -/
def MatrixRepEquiv (ρ₁ ρ₂ : MonodromyRep Γ E d) : Prop :=
  ∃ P : GL (Fin d) E, ∀ g, ρ₂ g = P * ρ₁ g * P⁻¹

theorem MatrixRepEquiv.refl (ρ : MonodromyRep Γ E d) : MatrixRepEquiv ρ ρ :=
  ⟨1, fun g => by simp⟩

theorem MatrixRepEquiv.symm {ρ₁ ρ₂ : MonodromyRep Γ E d} (h : MatrixRepEquiv ρ₁ ρ₂) :
    MatrixRepEquiv ρ₂ ρ₁ := by
  obtain ⟨P, hP⟩ := h
  refine ⟨P⁻¹, fun g => ?_⟩
  rw [hP g]
  group

theorem geomMonodromy_map_conj {ρ₁ ρ₂ : MonodromyRep Γ E d} {P : GL (Fin d) E}
    (h : ∀ g, ρ₂ g = P * ρ₁ g * P⁻¹) :
    (geomMonodromy ρ₁).map (MulAut.conj P : GL (Fin d) E →* GL (Fin d) E) =
      geomMonodromy ρ₂ := by
  ext x
  simp only [Subgroup.mem_map, mem_geomMonodromy_iff, MulAut.conj_apply,
    MonoidHom.coe_coe]
  constructor
  · rintro ⟨y, ⟨g, rfl⟩, rfl⟩
    exact ⟨g, h g⟩
  · rintro ⟨g, rfl⟩
    exact ⟨ρ₁ g, ⟨g, rfl⟩, (h g).symm⟩

/-- **Row 20, final identification.**  Isomorphic lisse sheaves have isomorphic
geometric monodromy groups: conjugation by the intertwining matrix is the
isomorphism. -/
noncomputable def geomMonodromyEquiv {ρ₁ ρ₂ : MonodromyRep Γ E d}
    (h : MatrixRepEquiv ρ₁ ρ₂) : geomMonodromy ρ₁ ≃* geomMonodromy ρ₂ :=
  (MulEquiv.subgroupMap (MulAut.conj h.choose) (geomMonodromy ρ₁)).trans
    (MulEquiv.subgroupCongr (geomMonodromy_map_conj h.choose_spec))

/-- The space of homomorphisms of two lisse sheaves of the same rank: the
matrices intertwining the two monodromy representations.  Under the dictionary
this is `H^0(X, Hom(F, G))`, the `pi_1`-invariants of the internal `Hom`. -/
def intertwiners (ρ₁ ρ₂ : MonodromyRep Γ E d) : Submodule E (Matrix (Fin d) (Fin d) E) where
  carrier := {T | ∀ g, T * (ρ₁ g : Matrix (Fin d) (Fin d) E) = (ρ₂ g : Matrix (Fin d) (Fin d) E) * T}
  add_mem' := by
    intro a b ha hb g
    rw [Matrix.add_mul, Matrix.mul_add, ha g, hb g]
  zero_mem' := by intro g; simp
  smul_mem' := by
    intro c a ha g
    rw [Matrix.smul_mul, ha g, Matrix.mul_smul]

theorem mem_intertwiners_iff {ρ₁ ρ₂ : MonodromyRep Γ E d} {T : Matrix (Fin d) (Fin d) E} :
    T ∈ intertwiners ρ₁ ρ₂ ↔
      ∀ g, T * (ρ₁ g : Matrix (Fin d) (Fin d) E) = (ρ₂ g : Matrix (Fin d) (Fin d) E) * T :=
  Iff.rfl

/-- A matrix all of whose products with vectors vanish is zero. -/
theorem matrix_eq_zero_of_mulVec {T : Matrix (Fin d) (Fin d) E}
    (h : ∀ v, T *ᵥ v = 0) : T = 0 := by
  ext i j
  have hij := congrFun (h (Pi.single j 1)) i
  rw [Matrix.mulVec_single] at hij
  simpa using hij

/-- **Row 20, rigidity: Schur's lemma.**  Two lisse sheaves of the same rank
that are not isomorphic, the first of them irreducible, have no nonzero
homomorphism, so `H^0(X, Hom(F, G)) = 0`.  (Irreducibility of the second is not
needed once the ranks agree: an injective intertwiner between spaces of equal
finite dimension is already an isomorphism.) -/
theorem intertwiners_eq_bot {ρ₁ ρ₂ : MonodromyRep Γ E d}
    (h₁ : IsIrreducibleMatrixRep ρ₁)
    (hne : ¬ MatrixRepEquiv ρ₁ ρ₂) : intertwiners ρ₁ ρ₂ = ⊥ := by
  refine Submodule.eq_bot_iff _ |>.2 ?_
  intro T hT
  rw [mem_intertwiners_iff] at hT
  have hstab : ∀ g : Γ, ∀ v ∈ LinearMap.ker T.mulVecLin,
      (ρ₁ g : Matrix (Fin d) (Fin d) E) *ᵥ v ∈ LinearMap.ker T.mulVecLin := by
    intro g v hv
    have hv0 : T *ᵥ v = 0 := by simpa using hv
    have hgoal : T *ᵥ ((ρ₁ g : Matrix (Fin d) (Fin d) E) *ᵥ v) = 0 := by
      rw [Matrix.mulVec_mulVec, hT g, ← Matrix.mulVec_mulVec, hv0, Matrix.mulVec_zero]
    simpa using hgoal
  rcases h₁ _ hstab with hbot | htop
  · -- the kernel is zero: `T` is invertible and conjugates one representation
    -- into the other, contradicting the assumption that they are not isomorphic
    exfalso
    have hinj : Function.Injective T.mulVec := by
      intro u v huv
      have huv' : T.mulVecLin u = T.mulVecLin v := by
        simpa [Matrix.mulVecLin_apply] using huv
      exact (LinearMap.ker_eq_bot.1 hbot) huv'
    have hu : IsUnit T := Matrix.mulVec_injective_iff_isUnit.1 hinj
    refine hne ⟨hu.unit, fun g => ?_⟩
    have hcoe : ((hu.unit : (Matrix (Fin d) (Fin d) E)ˣ) : Matrix (Fin d) (Fin d) E) = T :=
      hu.unit_spec
    have hP : (hu.unit : GL (Fin d) E) * ρ₁ g = ρ₂ g * (hu.unit : GL (Fin d) E) := by
      apply Units.ext
      simpa [hcoe] using hT g
    exact (eq_mul_inv_of_mul_eq hP.symm)
  · -- the kernel is everything: `T = 0`
    refine (Submodule.mem_bot E).2 (matrix_eq_zero_of_mulVec ?_)
    intro v
    have hv : v ∈ LinearMap.ker T.mulVecLin := htop ▸ Submodule.mem_top
    simpa using hv

/-- **The tautological representation of a geometric monodromy group.** If a
lisse sheaf of rank `D n` is irreducible and its geometric monodromy group is
`Sz(q)`, then the Suzuki conclusion of `Suzuki.MonodromyStatement` holds for
that group: the faithful irreducible degree-`D` representation is the inclusion
of the monodromy group into `GL_D(E)`, so it does not have to be constructed
from Suzuki's character theory -- the sheaf produces it. -/
theorem NMR1_of_geomMonodromy {n : ℕ} {ρ : MonodromyRep Γ E (D n)}
    (hirr : IsIrreducibleMatrixRep ρ)
    (hiso : Nonempty (↥(geomMonodromy ρ) ≃* SuzukiSimpleGroup n)) :
    NMR1 n E ↥(geomMonodromy ρ) := by
  refine ⟨hiso, (geomMonodromy ρ).subtype, Subtype.val_injective, ?_⟩
  refine hirr.of_geomMonodromy_eq ?_
  simpa [geomMonodromy] using (geomMonodromy ρ).range_subtype

/-- `dim H^0(X, Hom(F, G))` in the dictionary. -/
noncomputable def homDim (ρ₁ ρ₂ : MonodromyRep Γ E d) : ℕ :=
  Module.finrank E (intertwiners ρ₁ ρ₂)

theorem homDim_eq_zero {ρ₁ ρ₂ : MonodromyRep Γ E d}
    (h₁ : IsIrreducibleMatrixRep ρ₁)
    (hne : ¬ MatrixRepEquiv ρ₁ ρ₂) : homDim ρ₁ ρ₂ = 0 := by
  rw [homDim, intertwiners_eq_bot h₁ hne]
  simp

end Suzuki
