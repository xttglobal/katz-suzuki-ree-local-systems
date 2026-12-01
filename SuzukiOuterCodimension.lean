/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.Parameters
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Fixed vectors in the full outer cohomology suffice to detect the
local Fourier representation. No choice of a faithful deck character is
needed for this dimension argument. -/
noncomputable section
namespace Suzuki

theorem outer_codimension_lt (n : ℕ) (hn : 1 ≤ n) : e n - 1 < D n := by
  have hq := q_gt_one n
  have hh := h_ge_two hn
  have he := e_add_twice_h n
  have hm := Nat.mul_le_mul_right (q n - 1) (show 1 ≤ h n by omega)
  simp only [one_mul] at hm
  unfold D
  omega

variable {E G V H : Type*} [Field E] [Group G]
  [AddCommGroup V] [Module E V] [FiniteDimensional E V]
  [AddCommGroup H] [Module E H] [FiniteDimensional E H]

/-- An irreducible subspace of dimension exceeding the codimension of a
pointwise fixed space is trivial on the normal subgroup. The ambient
space need only carry the action of that subgroup. -/
theorem fixed_of_outer_codimension (ρ : Representation E G V) [ρ.IsIrreducible]
    (N : Subgroup G) [N.Normal] (T : N → Module.End E H) (i : V →ₗ[E] H)
    (hi : Function.Injective i) (W : Submodule E H)
    (equivariant : ∀ g : N, ∀ x, i (ρ g.val x) = T g (i x))
    (fixed : ∀ g : N, ∀ y ∈ W, T g y = y)
    (large : Module.finrank E H < Module.finrank E V + Module.finrank E W) :
    ∀ (g : N) (x : V), ρ g.val x = x := by
  let S : Subrepresentation ρ :=
    ⟨Representation.invariants (ρ.comp N.subtype),
      fun g _ hx => Representation.le_comap_invariants ρ N g hx⟩
  have nonzero : LinearMap.range i ⊓ W ≠ ⊥ := by
    intro h
    have d := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range i) W
    rw [h, finrank_bot, add_zero, LinearMap.finrank_range_of_inj hi] at d
    have bound := Submodule.finrank_le (LinearMap.range i ⊔ W)
    omega
  obtain ⟨y, ⟨⟨x, hx⟩, hy⟩, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nonzero
  have hxne : x ≠ 0 := by rintro rfl; exact hne (hx.symm.trans (map_zero _))
  have hxS : x ∈ S := by
    intro g
    apply hi
    exact (equivariant g x).trans (fixed g _ (hx ▸ hy))
  have hS : S = ⊤ := (eq_bot_or_eq_top S).resolve_left (fun h =>
    hxne ((Submodule.mem_bot E).mp (show x ∈ (⊥ : Subrepresentation ρ) from h ▸ hxS)))
  intro g v
  have hv : v ∈ S := hS ▸ (show v ∈ (⊤ : Subrepresentation ρ) from trivial)
  exact hv g

/-- For the Suzuki ranks the discarded dimension is exactly e−1. -/
theorem fixed_of_full_outer_rank (n : ℕ) (hn : 1 ≤ n)
    (ρ : Representation E G V) [ρ.IsIrreducible] (N : Subgroup G) [N.Normal]
    (T : N → Module.End E H) (i : V →ₗ[E] H) (hi : Function.Injective i)
    (W : Submodule E H) (equivariant : ∀ g : N, ∀ x, i (ρ g.val x) = T g (i x))
    (fixed : ∀ g : N, ∀ y ∈ W, T g y = y)
    (fourierRank : Module.finrank E V = D n)
    (fullRank : Module.finrank E H = 2 * D n + (e n - 1))
    (outerRank : Module.finrank E W = 2 * D n) :
    ∀ (g : N) (x : V), ρ g.val x = x := by
  apply fixed_of_outer_codimension ρ N T i hi W equivariant fixed
  rw [fourierRank, fullRank, outerRank]
  have := outer_codimension_lt n hn
  omega

/-- Intersection criterion with both geometric embeddings as maps.
All subspace and finite-dimensional bookkeeping takes place on abstract
linear spaces before it is specialized to a cohomology functor. -/
theorem fixed_of_two_injections {S : Type*} [AddCommGroup S] [Module E S]
    (n : ℕ) (hn : 1 ≤ n)
    (ρ : Representation E G V) [ρ.IsIrreducible] (N : Subgroup G) [N.Normal]
    (T : N → Module.End E H) (i : V →ₗ[E] H) (hi : Function.Injective i)
    (s : S →ₗ[E] H) (hs : Function.Injective s)
    (equivariant : ∀ g : N, ∀ x, i (ρ g.val x) = T g (i x))
    (fixed : ∀ g : N, ∀ x, T g (s x) = s x)
    (fourierRank : Module.finrank E V = D n)
    (fullRank : Module.finrank E H = 2 * D n + (e n - 1))
    (sourceRank : Module.finrank E S = 2 * D n) : ∀ (g : N) (x : V), ρ g.val x = x := by
  apply fixed_of_full_outer_rank n hn ρ N T i hi (LinearMap.range s) equivariant _ fourierRank fullRank
    ((LinearMap.finrank_range_of_inj hs).trans sourceRank)
  rintro g _ ⟨x, rfl⟩
  exact fixed g x

omit [FiniteDimensional E H] [FiniteDimensional E V] in
/-- The geometric maps may be supplied before restriction to the kernel.
This form keeps the finite-dimensional instances and subspace choices local
to the linear-algebra proof. -/
theorem fixed_of_restricted_embeddings {ι : Type*} (n : ℕ) (hn : 1 ≤ n)
    (ρ : Representation E G V) [ρ.IsIrreducible] (N : Subgroup G) [N.Normal]
    (index : N → ι) (S : ι → Module.End E V) (T : ι → Module.End E H)
    (pointAction : ∀ g : N, ρ g.val = S (index g))
    (embeds : ∃ i : V →ₗ[E] H, Function.Injective i ∧ ∀ a x, i (S a x) = T a (i x))
    (outer : ∃ W : Submodule E H, Module.finrank E W = 2 * D n ∧
      ∀ g : N, ∀ y ∈ W, T (index g) y = y)
    (fourierRank : Module.finrank E V = D n)
    (ambient : FiniteDimensional E H ∧ Module.finrank E H = 2 * D n + (e n - 1)) :
    ∀ (g : N) (x : V), ρ g.val x = x := by
  letI : FiniteDimensional E H := ambient.1
  obtain ⟨i, hi, he⟩ := embeds
  letI : FiniteDimensional E V := FiniteDimensional.of_injective i hi
  obtain ⟨W, hW, hfixed⟩ := outer
  exact fixed_of_full_outer_rank n hn ρ N (T ∘ index) i hi W
    (fun g x => by rw [pointAction]; exact he _ x)
    hfixed fourierRank ambient.2 hW

end Suzuki
