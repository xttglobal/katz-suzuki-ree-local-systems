/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.InvariantFunctoriality
public import Mathlib.Data.ZMod.Basic

@[expose] public noncomputable section
open CategoryTheory Limits
universe u v w
namespace Ladic
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{w}} {M N : SheafOfModules.{w} R}
  {G : Type*} [Group G] [Finite G] (ρ : G →* Aut M) (c : G)

theorem invariant_fixed_pow (t : N ⟶ M) (ht : t ≫ (ρ c).hom = t) (n : ℕ) :
    t ≫ (ρ (c ^ n)).hom = t := by
  induction n with
  | zero =>
    rw [pow_zero, map_one]
    exact Category.comp_id t
  | succ n hn =>
    rw [pow_succ, map_mul]
    change t ≫ ((ρ c).hom ≫ (ρ (c ^ n)).hom) = t
    rw [← Category.assoc, ht, hn]

variable (hc : ∀ g : G, ∃ n : ℕ, c ^ n = g)

include hc in
theorem invariant_fixed_iff_generator (t : N ⟶ M) :
    (∀ g : G, t ≫ (ρ g).hom = t) ↔ t ≫ (ρ c).hom = t := by
  refine ⟨fun h => h c, fun h g => ?_⟩
  obtain ⟨n, rfl⟩ := hc g
  exact invariant_fixed_pow ρ c t h n

/-- Invariants for a specified cyclic generator are a kernel. -/
def invariantCyclicKernelIso :
    invariantSheaf ρ ≅ kernel ((ρ c).hom - 𝟙 M) := by
  let f := kernel.lift ((ρ c).hom - 𝟙 M) (invariantSheafι ρ) (by
    rw [Preadditive.comp_sub, Category.comp_id, invariantSheafι_fixed, sub_self])
  let k := kernel.ι ((ρ c).hom - 𝟙 M)
  have hk : k ≫ (ρ c).hom = k := by
    have h := kernel.condition ((ρ c).hom - 𝟙 M)
    rw [Preadditive.comp_sub, Category.comp_id] at h
    exact sub_eq_zero.mp h
  let t := invariantSheafLift ρ k
    ((invariant_fixed_iff_generator ρ c hc k).mpr hk)
  refine ⟨f, t, ?_, ?_⟩
  · apply invariantSheaf_hom_ext ρ
    change (f ≫ t) ≫ invariantSheafι ρ = 𝟙 _ ≫ invariantSheafι ρ
    rw [Category.assoc, invariantSheafLift_ι, Category.id_comp]
    exact kernel.lift_ι _ _ _
  · apply (cancel_mono k).mp
    change (t ≫ f) ≫ k = 𝟙 _ ≫ k
    rw [Category.assoc]
    change t ≫ (f ≫ kernel.ι _) = _
    rw [kernel.lift_ι, Category.id_comp]
    exact invariantSheafLift_ι _ _ _

theorem zmod_multiplicative_generator (p : ℕ) [NeZero p]
    (g : Multiplicative (ZMod p)) :
    ∃ n : ℕ, (Multiplicative.ofAdd (1 : ZMod p)) ^ n = g := by
  refine ⟨g.toAdd.val, ?_⟩
  apply Multiplicative.toAdd.injective
  simp

end Ladic
