/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Determinant

@[expose] public noncomputable section

/-! # Splitting a surjective intertwining map

Maschke's theorem supplies an equivariant section. The resulting product
with the kernel is a representation equivalence.
-/

namespace Ladic

open Representation
open scoped MonoidAlgebra

variable {K G V W : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {ρ : Representation K G V} {σ : Representation K G W}

/-- A nonzero map to an irreducible representation is surjective. -/
theorem intertwiner_surjective [σ.IsIrreducible] (f : IntertwiningMap ρ σ) (hf : f ≠ 0) :
    Function.Surjective f := by
  let F := IntertwiningMap.equivLinearMapAsModule ρ σ f
  have hn : F ≠ 0 := by
    exact (LinearEquiv.map_eq_zero_iff (IntertwiningMap.equivLinearMapAsModule ρ σ)).not.mpr hf
  exact F.surjective_or_eq_zero.resolve_right hn

/-- Finite-group representations split surjective equivariant maps when the
order is invertible in the coefficient field. -/
theorem intertwiner_exists_section [Finite G] [NeZero (Nat.card G : K)]
    (f : IntertwiningMap ρ σ) (hf : Function.Surjective f) :
    ∃ s : IntertwiningMap σ ρ, ∀ w, f (s w) = w := by
  let F := IntertwiningMap.equivLinearMapAsModule ρ σ f
  obtain ⟨S,hS⟩ := IsSemisimpleModule.lifting_property F hf (LinearMap.id : σ.asModule →ₗ[K[G]] σ.asModule)
  refine ⟨(IntertwiningMap.equivLinearMapAsModule σ ρ).symm S, ?_⟩
  intro w
  exact DFunLike.congr_fun hS w

/-- The explicit splitting map sends (v,w) to v+s(w). -/
noncomputable def intertwinerSplitEquiv (f : IntertwiningMap ρ σ)
    (s : IntertwiningMap σ ρ) (hs : ∀ w, f (s w) = w) :
    (f.ker.toRepresentation.prod σ).Equiv ρ := by
  let e : IntertwiningMap (f.ker.toRepresentation.prod σ) ρ :=
    { toLinearMap := f.toLinearMap.ker.subtype.coprod s.toLinearMap
      isIntertwining' g := by
        apply LinearMap.ext
        rintro ⟨v,w⟩
        change ρ g v + s (σ g w) = ρ g (v + s w)
        rw [s.isIntertwining, map_add] }
  apply e.ofBijective
  constructor
  · rintro ⟨v,w⟩ ⟨v',w'⟩ heq
    change (v : V) + s w = v' + s w' at heq
    have hw : w = w' := by
      have hh := congrArg f heq
      have hv0 : f (v : V) = 0 := v.property
      have hv1 : f (v' : V) = 0 := v'.property
      simpa only [map_add, hv0, hv1, hs, zero_add] using hh
    subst w'
    have hv : v = v' := Subtype.ext (add_right_cancel heq)
    exact Prod.ext hv rfl
  · intro v
    refine ⟨(⟨v-s (f v), ?_⟩, f v), ?_⟩
    · change f (v-s (f v)) = 0
      rw [map_sub, hs, sub_self]
    · change v-s (f v)+s (f v)=v
      exact sub_add_cancel _ _

/-- Transport along a specified linear equivalence. -/
noncomputable def transportRepresentation (ρ : Representation K G V) (e : V ≃ₗ[K] W) :
    Representation K G W := e.conjRingEquiv.toMonoidHom.comp ρ

noncomputable def transportRepresentationEquiv (ρ : Representation K G V) (e : V ≃ₗ[K] W) :
    ρ.Equiv (transportRepresentation ρ e) :=
  Representation.Equiv.mk e (by
    intro g
    apply LinearMap.ext
    intro v
    simp [transportRepresentation, LinearEquiv.conjRingEquiv])

noncomputable def representationProdEquiv
    {V' W' : Type*} [AddCommGroup V'] [Module K V'] [AddCommGroup W'] [Module K W']
    {ρ' : Representation K G V'} {σ' : Representation K G W'}
    (e : ρ.Equiv σ) (e' : ρ'.Equiv σ') : (ρ.prod ρ').Equiv (σ.prod σ') :=
  Representation.Equiv.mk (e.toLinearEquiv.prodCongr e'.toLinearEquiv) (by
    intro g
    apply LinearMap.ext
    rintro ⟨v,v'⟩
    exact Prod.ext (IntertwiningMap.isIntertwining ρ σ e.toIntertwiningMap g v)
      (IntertwiningMap.isIntertwining ρ' σ' e'.toIntertwiningMap g v'))

/-- Determinant is preserved by a representation equivalence. -/
theorem representationEquiv_det (e : ρ.Equiv σ) (g : G) :
    LinearMap.det (ρ g) = LinearMap.det (σ g) := by
  rw [← e.conj_apply_self g]
  exact (LinearMap.det_conj (ρ g) e.toLinearEquiv).symm

end Ladic
