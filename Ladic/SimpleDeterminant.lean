/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.LinearAlgebra.Determinant

@[expose] public noncomputable section

/-! # Determinants of representations of noncommutative simple groups -/

namespace Ladic

variable {G M : Type*} [Group G] [IsSimpleGroup G] [CommGroup M]

/-- A noncommutative simple group has no nontrivial abelian character. -/
theorem simple_abelian_hom_eq_one (hnt : ∃ a b : G, a*b ≠ b*a) (χ : G →* M) (g : G) :
    χ g = 1 := by
  rcases (inferInstance : χ.ker.Normal).eq_bot_or_eq_top with hk | hk
  · have hi : Function.Injective χ := (MonoidHom.ker_eq_bot_iff χ).mp hk
    obtain ⟨a,b,hab⟩ := hnt
    exact False.elim (hab (hi (by simp only [map_mul, mul_comm])))
  · have hg : g ∈ χ.ker := by rw [hk]; trivial
    exact hg

/-- Simplicity and a noncommutativity witness force determinant one. -/
theorem simple_representation_det {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] (ρ : Representation K G V)
    (hnt : ∃ a b : G, a*b ≠ b*a) (g : G) : LinearMap.det (ρ g) = 1 := by
  let χ := (LinearMap.det.comp ρ).toHomUnits
  exact congrArg (fun u : Kˣ => (u : K)) (simple_abelian_hom_eq_one hnt χ g)

end Ladic
