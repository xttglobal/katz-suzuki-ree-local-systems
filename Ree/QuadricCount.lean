/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.OrthogonalForm
public import Mathlib.Data.Fintype.BigOperators

@[expose] public noncomputable section

/-! # Counting zeros by adjoining hyperbolic pairs

These counts use finite sums over the coordinates.
-/

namespace Ree

open scoped BigOperators Classical

noncomputable def finiteZeroCount {X F : Type*} [Fintype X] [Zero F] (f : X → F) : ℤ :=
  ∑ x : X, if f x = 0 then 1 else 0

theorem finiteZeroCount_equiv {X Y F : Type*} [Fintype X] [Fintype Y] [Zero F]
    (e : X ≃ Y) (f : Y → F) : finiteZeroCount (f ∘ e) = finiteZeroCount f :=
  _root_.Equiv.sum_comp e (fun y => if f y = 0 then 1 else 0)

variable {F : Type*} [Field F] [Fintype F]

theorem sum_mul_add_zero_nonzero (a c : F) (ha : a ≠ 0) :
    (∑ b : F, if a*b+c = 0 then (1 : ℤ) else 0) = 1 := by
  have he (b : F) : a*b+c = 0 ↔ b = -c/a := by
    rw [eq_div_iff ha]
    constructor <;> intro hh <;> linear_combination hh
  simp_rw [he]
  simp

theorem sum_mul_add_zero (c : F) :
    (∑ a : F, ∑ b : F, if a*b+c = 0 then (1 : ℤ) else 0) =
      (Fintype.card F : ℤ)-1 + if c = 0 then (Fintype.card F : ℤ) else 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]
  have hs : (∑ a ∈ Finset.univ.erase (0 : F), ∑ b : F,
      if a*b+c = 0 then (1 : ℤ) else 0) = (Fintype.card F : ℤ)-1 := by
    calc
      _ = ∑ _a ∈ Finset.univ.erase (0 : F), (1 : ℤ) := by
        apply Finset.sum_congr rfl
        intro a ha
        exact sum_mul_add_zero_nonzero a c (Finset.mem_erase.mp ha).1
      _ = _ := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, nsmul_eq_mul, mul_one, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  rw [hs]
  by_cases hc : c = 0 <;> simp [hc, add_comm]

theorem finiteZeroCount_hyperbolic {X : Type*} [Fintype X] (f : X → F) :
    finiteZeroCount (fun p : X × F × F => p.2.1*p.2.2+f p.1) =
      ((Fintype.card F : ℤ)-1)*(Fintype.card X : ℤ)+
      (Fintype.card F : ℤ)*finiteZeroCount f := by
  simp only [finiteZeroCount, Fintype.sum_prod_type, sum_mul_add_zero]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Finset.mul_sum]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro x _
    split_ifs <;> ring

theorem finiteZeroCount_square : finiteZeroCount (fun x : F => x^2) = 1 := by
  simp [finiteZeroCount]

theorem finiteZeroCount_ternary :
    finiteZeroCount (fun p : F × F × F => p.2.1*p.2.2+p.1^2) = (Fintype.card F : ℤ)^2 := by
  rw [finiteZeroCount_hyperbolic (fun x : F => x^2), finiteZeroCount_square]
  ring

theorem finiteZeroCount_quinary :
    finiteZeroCount (fun p : (F × F × F) × F × F =>
      p.2.1*p.2.2+(p.1.2.1*p.1.2.2+p.1.1^2)) = (Fintype.card F : ℤ)^4 := by
  rw [finiteZeroCount_hyperbolic (fun p : F × F × F => p.2.1*p.2.2+p.1^2),
    finiteZeroCount_ternary]
  simp only [Fintype.card_prod, Nat.cast_mul]
  ring

theorem finiteZeroCount_septenary :
    finiteZeroCount (fun p : ((F × F × F) × F × F) × F × F =>
      p.2.1*p.2.2+(p.1.2.1*p.1.2.2+(p.1.1.2.1*p.1.1.2.2+p.1.1.1^2))) =
      (Fintype.card F : ℤ)^6 := by
  rw [finiteZeroCount_hyperbolic (fun p : (F × F × F) × F × F =>
    p.2.1*p.2.2+(p.1.2.1*p.1.2.2+p.1.1^2)), finiteZeroCount_quinary]
  simp only [Fintype.card_prod, Nat.cast_mul]
  ring

def reeQuadricCoordinates (F : Type*) :
    (Fin 7 → F) ≃ ((F × F × F) × F × F) × F × F where
  toFun x := (((x 3,x 2,x 4),x 1,x 5),x 0,x 6)
  invFun p := ![p.2.1,p.1.2.1,p.1.1.2.1,p.1.1.1,p.1.1.2.2,p.1.2.2,p.2.2]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨⟨⟨a,b,c⟩,d,e⟩,f,g⟩; rfl

theorem reeQuadric_zeroCount : finiteZeroCount (@reeQuadric F _) = (Fintype.card F : ℤ)^6 := by
  have hh := finiteZeroCount_equiv (reeQuadricCoordinates F)
    (fun p : ((F × F × F) × F × F) × F × F =>
      p.2.1*p.2.2+(p.1.2.1*p.1.2.2+(p.1.1.2.1*p.1.1.2.2+p.1.1.1^2)))
  rw [finiteZeroCount_septenary] at hh
  convert hh using 1
  congr 1
  funext x
  simp only [Function.comp_apply, reeQuadricCoordinates, Equiv.coe_fn_mk, reeQuadric]
  ring

theorem reeQuadric_zero_card (n : ℕ) [Fintype (ReeField n)] :
    Fintype.card {x : Fin 7 → ReeField n // reeQuadric x = 0} = q n^6 := by
  have hh := reeQuadric_zeroCount (F := ReeField n)
  simp only [finiteZeroCount, Finset.sum_boole, ← Fintype.card_subtype] at hh
  rw [← Nat.card_eq_fintype_card (α := ReeField n), reeField_card] at hh
  exact_mod_cast hh

end Ree
