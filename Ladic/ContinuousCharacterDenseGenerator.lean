/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

/-! A continuous character on a group with a dense cyclic subgroup is
determined by its value on the generator. -/

@[expose] public section
namespace Ladic
variable {G A : Type*} [Group G] [TopologicalSpace G]
  [Group A] [TopologicalSpace A] [T2Space A]

theorem continuousCharacter_eq_one_of_dense_generator
    (χ : G →* A) (hχ : Continuous χ) (g : G)
    (hd : Dense (Subgroup.zpowers g : Set G)) (hg : χ g = 1) :
    ∀ x : G, χ x = 1 := by
  have heq : (χ : G → A) = (fun _ : G => (1 : A)) := by
    apply Continuous.ext_on hd hχ continuous_const
    intro x hx
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    simp only [map_zpow, hg, one_zpow]
  intro x
  exact congrFun heq x

end Ladic
