/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.QuinarySection

@[expose] public noncomputable section

/-! # All perpendicular sections of the five-dimensional quadric -/

namespace Ree

open scoped BigOperators Classical

def quinarySwapOuter (F : Type*) : (Fin 5 → F) ≃ (Fin 5 → F) where
  toFun x := ![x 4,x 1,x 2,x 3,x 0]
  invFun x := ![x 4,x 1,x 2,x 3,x 0]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv x := by ext i; fin_cases i <;> rfl

def quinarySwapPairs (F : Type*) : (Fin 5 → F) ≃ (Fin 5 → F) where
  toFun x := ![x 1,x 0,x 2,x 4,x 3]
  invFun x := ![x 1,x 0,x 2,x 4,x 3]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv x := by ext i; fin_cases i <;> rfl

theorem quinarySwapOuter_quadric {F : Type*} [CommRing F] (x : Fin 5 → F) :
    quinaryQuadric (quinarySwapOuter F x) = quinaryQuadric x := by
  simp [quinaryQuadric, quinarySwapOuter, mul_comm]

theorem quinarySwapPairs_quadric {F : Type*} [CommRing F] (x : Fin 5 → F) :
    quinaryQuadric (quinarySwapPairs F x) = quinaryQuadric x := by
  simp [quinaryQuadric, quinarySwapPairs]
  ring

theorem quinarySwapOuter_pairing {F : Type*} [CommRing F] (x w : Fin 5 → F) :
    quinaryPairing (quinarySwapOuter F x) (quinarySwapOuter F w) = quinaryPairing x w := by
  simp [quinaryPairing, quinarySwapOuter]
  ring

theorem quinarySwapPairs_pairing {F : Type*} [CommRing F] (x w : Fin 5 → F) :
    quinaryPairing (quinarySwapPairs F x) (quinarySwapPairs F w) = quinaryPairing x w := by
  simp [quinaryPairing, quinarySwapPairs]
  ring

theorem quinarySectionCount_equiv {F : Type*} [Field F] [Fintype F]
    (e : (Fin 5 → F) ≃ (Fin 5 → F)) (hQ : ∀ x, quinaryQuadric (e x) = quinaryQuadric x)
    (hB : ∀ x w, quinaryPairing (e x) (e w) = quinaryPairing x w) (w : Fin 5 → F) :
    quinarySectionCount (e w) = quinarySectionCount w := by
  unfold quinarySectionCount
  rw [← _root_.Equiv.sum_comp e]
  simp only [hQ, hB]

theorem quinarySectionCount_swapOuter {F : Type*} [Field F] [Fintype F] (w : Fin 5 → F) :
    quinarySectionCount (quinarySwapOuter F w) = quinarySectionCount w :=
  quinarySectionCount_equiv _ quinarySwapOuter_quadric quinarySwapOuter_pairing w

theorem quinarySectionCount_swapPairs {F : Type*} [Field F] [Fintype F] (w : Fin 5 → F) :
    quinarySectionCount (quinarySwapPairs F w) = quinarySectionCount w :=
  quinarySectionCount_equiv _ quinarySwapPairs_quadric quinarySwapPairs_pairing w

def quinaryCenterEquiv (F : Type*) : (((F × F) × F × F) × F) ≃ (Fin 5 → F) where
  toFun p := ![p.1.1.1,p.1.2.1,p.2,p.1.2.2,p.1.1.2]
  invFun x := (((x 0,x 4),x 1,x 3),x 2)
  left_inv p := by rcases p with ⟨⟨⟨a,e⟩,b,d⟩,c⟩; rfl
  right_inv x := by ext i; fin_cases i <;> rfl

theorem quinarySectionCount_center {F : Type*} [Field F] [Fintype F]
    (w : Fin 5 → F) (h0 : w 0 = 0) (h1 : w 1 = 0) (h3 : w 3 = 0) (h4 : w 4 = 0)
    (h2 : w 2 ≠ 0) :
    quinarySectionCount w = (Fintype.card F : ℤ)^3+
      (Fintype.card F : ℤ)*((Fintype.card F : ℤ)-1) := by
  unfold quinarySectionCount
  rw [← _root_.Equiv.sum_comp (quinaryCenterEquiv F), Fintype.sum_prod_type]
  have he (p : (F × F) × F × F) (c : F) :
      (quinaryQuadric (quinaryCenterEquiv F (p,c)) = 0 ∧
       quinaryPairing (quinaryCenterEquiv F (p,c)) w = 0) ↔
      (p.2.1*p.2.2+p.1.1*p.1.2 = 0 ∧ c = 0) := by
    simp [quinaryQuadric, quinaryPairing, quinaryCenterEquiv, h0,h1,h3,h4,h2]
    rintro rfl
    simp [add_comm]
  simp_rw [he]
  have hs (p : (F × F) × F × F) :
      (∑ c : F, if p.2.1*p.2.2+p.1.1*p.1.2 = 0 ∧ c = 0 then (1 : ℤ) else 0) =
      if p.2.1*p.2.2+p.1.1*p.1.2 = 0 then 1 else 0 := by
    by_cases hh : p.2.1*p.2.2+p.1.1*p.1.2 = 0 <;> simp [hh]
  simp_rw [hs]
  exact finiteZeroCount_split_four

theorem quinarySectionCount_eq (n : ℕ) [Fintype (ReeField n)]
    (w : Fin 5 → ReeField n) (hw : w ≠ 0) :
    quinarySectionCount w = (q n : ℤ)^3+
      (q n : ℤ)*((q n : ℤ)-1)*quadraticChar (ReeField n) (quinaryQuadric w) := by
  by_cases h0 : w 0 = 0
  · by_cases h1 : w 1 = 0
    · by_cases h3 : w 3 = 0
      · by_cases h4 : w 4 = 0
        · have h2 : w 2 ≠ 0 := by
            intro hz
            apply hw
            ext i
            fin_cases i <;> simp [h0,h1,h3,h4,hz]
          rw [quinarySectionCount_center w h0 h1 h3 h4 h2,
            ← Nat.card_eq_fintype_card, reeField_card]
          simp [quinaryQuadric,h0,h1,h3,h4,quadraticChar_sq_one' h2]
        · have hh := quinarySectionCount_pivot n (quinarySwapOuter (ReeField n) w) (by
            simpa [quinarySwapOuter] using h4)
          simpa only [quinarySectionCount_swapOuter, quinarySwapOuter_quadric] using hh
      · have hh := quinarySectionCount_pivot n
          (quinarySwapOuter (ReeField n) (quinarySwapPairs (ReeField n) w)) (by
            simpa [quinarySwapOuter,quinarySwapPairs] using h3)
        simpa only [quinarySectionCount_swapOuter, quinarySectionCount_swapPairs,
          quinarySwapOuter_quadric,quinarySwapPairs_quadric] using hh
    · have hh := quinarySectionCount_pivot n (quinarySwapPairs (ReeField n) w) (by
        simpa [quinarySwapPairs] using h1)
      simpa only [quinarySectionCount_swapPairs, quinarySwapPairs_quadric] using hh
  · exact quinarySectionCount_pivot n w h0

end Ree
