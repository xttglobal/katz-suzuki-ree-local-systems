/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.BorelCentral
public import Ladic.ScalingCharacter

@[expose] public noncomputable section

/-! # Every abelian character of the Ree Borel group is tame

For n ≥ 1 the three weights 1, h+1 and 2h+1 lie strictly between zero
and q-1. A generator of the tame group acts nontrivially on all three
additive layers. This kills every homomorphism from the wild subgroup
to a commutative group, without a character table or coefficient assumptions.
-/

namespace Ree

open ThreeGroup

variable {n : ℕ}

/-- One tame element acts nontrivially on all three wild coordinates. -/
theorem exists_tame_distinct_weights (hn : 1 ≤ n) :
    ∃ t : (ReeField n)ˣ, (t : ReeField n) ≠ 1 ∧
      (t : ReeField n)^(h n+1) ≠ 1 ∧ (t : ReeField n)^(2*h n+1) ≠ 1 := by
  classical
  letI := Fintype.ofFinite (ReeField n)
  obtain ⟨t,ht⟩ := IsCyclic.exists_generator (α := (ReeField n)ˣ)
  have hord : orderOf t = q n-1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers ht, Nat.card_eq_fintype_card,
      Fintype.card_units, Fintype.card_eq_nat_card, reeField_card]
  have hpow (r : ℕ) (hr : 0 < r) (hlt : r < q n-1) : (t : ReeField n)^r ≠ 1 := by
    intro heq
    have hu : t^r = 1 := Units.ext (by simpa using heq)
    have hd := orderOf_dvd_of_pow_eq_one hu
    rw [hord] at hd
    exact (not_le_of_gt hlt) (Nat.le_of_dvd hr hd)
  have hh := h_ge_three hn
  have hq := three_h_lt_q hn
  refine ⟨t, ?_, hpow _ (by omega) (by omega), hpow _ (by omega) (by omega)⟩
  simpa using hpow 1 (by omega) (by omega)

variable {M : Type*} [CommGroup M] (χ : BorelGroup n →* M)

theorem borel_hom_scaling (t : (ReeField n)ˣ) (g : ThreeGroup n (ReeField n)) :
    χ (borelWild n (scaleAut t g)) = χ (borelWild n g) := by
  rw [← borel_tame_conjugation]
  simp

/-- All wild central translations are killed. -/
theorem borel_hom_central (hn : 1 ≤ n) (c : ReeField n) :
    χ (borelWild n (central c)) = 1 := by
  obtain ⟨t,_,_,ht⟩ := exists_tame_distinct_weights hn
  let ξ : AddChar (ReeField n) M := AddChar.toMonoidHomEquiv.symm (χ.comp (borelCentral n))
  have heq : ξ = 1 := Ladic.addChar_eq_one_of_scaling ξ _ ht (fun x => by
    simpa [ξ, scaleAut_central] using borel_hom_scaling χ t (central x))
  exact DFunLike.congr_fun heq c

/-- The second additive coordinate is killed. -/
theorem borel_hom_middle (hn : 1 ≤ n) (b : ReeField n) :
    χ (borelWild n ⟨0,b,0⟩) = 1 := by
  obtain ⟨t,_,ht,_⟩ := exists_tame_distinct_weights hn
  let ξ : AddChar (ReeField n) M :=
    { toFun := fun x => χ (borelWild n ⟨0,x,0⟩)
      map_zero_eq_one' := χ.map_one
      map_add_eq_mul' := fun x y => by
        have heq : (⟨0,x+y,0⟩ : ThreeGroup n (ReeField n)) = ⟨0,x,0⟩ * ⟨0,y,0⟩ := by
          ext <;> simp
        rw [heq, map_mul, map_mul] }
  have heq : ξ = 1 := Ladic.addChar_eq_one_of_scaling ξ _ ht (fun x => by
    simpa [ξ, scaleAut, scale] using borel_hom_scaling χ t ⟨0,x,0⟩)
  exact DFunLike.congr_fun heq b

/-- After killing the last two coordinates, a character depends only on A. -/
theorem borel_hom_only_first (hn : 1 ≤ n) (g : ThreeGroup n (ReeField n)) :
    χ (borelWild n g) = χ (borelWild n ⟨g.A,0,0⟩) := by
  have heq : g = ⟨0,g.B,0⟩ * central g.C * ⟨g.A,0,0⟩ := by ext <;> simp
  calc
    _ = χ (borelWild n (⟨0,g.B,0⟩ * central g.C * ⟨g.A,0,0⟩)) := congrArg (fun p => χ (borelWild n p)) heq
    _ = _ := by simp only [map_mul, borel_hom_middle χ hn, borel_hom_central χ hn, one_mul]

/-- Any homomorphism into a commutative group kills the entire wild subgroup. -/
theorem borel_hom_wild (hn : 1 ≤ n) (g : ThreeGroup n (ReeField n)) :
    χ (borelWild n g) = 1 := by
  obtain ⟨t,ht,_,_⟩ := exists_tame_distinct_weights hn
  let ξ : AddChar (ReeField n) M :=
    { toFun := fun x => χ (borelWild n ⟨x,0,0⟩)
      map_zero_eq_one' := χ.map_one
      map_add_eq_mul' := fun x y => by
        have hh := borel_hom_only_first χ hn ((⟨x,0,0⟩ : ThreeGroup n (ReeField n)) * ⟨y,0,0⟩)
        rw [map_mul, map_mul] at hh
        exact hh.symm }
  have heq : ξ = 1 := Ladic.addChar_eq_one_of_scaling ξ _ ht (fun x => by
    simpa [ξ, scaleAut, scale] using borel_hom_scaling χ t ⟨x,0,0⟩)
  rw [borel_hom_only_first χ hn]
  exact DFunLike.congr_fun heq g.A

/-- The factorization is through the tame projection. -/
theorem borel_hom_factors_tame (hn : 1 ≤ n) (g : BorelGroup n) :
    χ g = χ (borelTame n g.right) := by
  have heq : g = borelWild n g.left * borelTame n g.right :=
    (SemidirectProduct.inl_left_mul_inr_right g).symm
  calc
    χ g = χ (borelWild n g.left * borelTame n g.right) := congrArg χ heq
    _ = χ (borelTame n g.right) := by rw [map_mul, borel_hom_wild χ hn, one_mul]

end Ree
