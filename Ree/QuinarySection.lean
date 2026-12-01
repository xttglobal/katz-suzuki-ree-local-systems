/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.BinaryQuadricCount
public import Ladic.RingCharThree

@[expose] public noncomputable section

/-! # Explicit perpendicular sections of the five-dimensional quadric

The nonzero first-coordinate case is reduced by an explicit triangular
equivalence to a binary difference of squares and a hyperbolic pair.
-/

namespace Ree

open scoped BigOperators Classical

def quinaryQuadric {F : Type*} [CommRing F] (x : Fin 5 → F) : F :=
  x 0*x 4+x 1*x 3+(x 2)^2

def quinaryPairing {F : Type*} [CommRing F] (x w : Fin 5 → F) : F :=
  x 0*w 4+x 4*w 0+x 1*w 3+x 3*w 1-x 2*w 2

noncomputable def quinarySectionCount {F : Type*} [Field F] [Fintype F] (w : Fin 5 → F) : ℤ :=
  ∑ x : Fin 5 → F, if quinaryQuadric x = 0 ∧ quinaryPairing x w = 0 then 1 else 0

def quinaryPivotEquiv {F : Type*} [Field F] (w : Fin 5 → F) :
    (((F × F) × F × F) × F) ≃ (Fin 5 → F) where
  toFun p :=
    let a := p.1.1.1
    let b := p.1.2.1+(w 1/w 0)*a
    let c := p.1.1.2+(w 2/w 0)*a
    let d := p.1.2.2+(w 3/w 0)*a
    ![a,b,c,d,p.2+(-w 4*a-w 3*b-w 1*d+w 2*c)/w 0]
  invFun x := (((x 0,x 2-(w 2/w 0)*x 0),x 1-(w 1/w 0)*x 0,x 3-(w 3/w 0)*x 0),
    x 4-(-w 4*x 0-w 3*x 1-w 1*x 3+w 2*x 2)/w 0)
  left_inv p := by rcases p with ⟨⟨⟨a,c⟩,b,d⟩,e⟩; simp
  right_inv x := by ext i; fin_cases i <;> simp

theorem quinaryPivot_pairing {F : Type*} [Field F] (w : Fin 5 → F) (hw : w 0 ≠ 0)
    (p : ((F × F) × F × F) × F) :
    quinaryPairing (quinaryPivotEquiv w p) w = w 0*p.2 := by
  simp [quinaryPairing, quinaryPivotEquiv]
  field_simp
  ring

theorem quinaryPivot_quadric (n : ℕ) (w : Fin 5 → ReeField n) (hw : w 0 ≠ 0)
    (p : ((ReeField n × ReeField n) × ReeField n × ReeField n) × ReeField n) :
    quinaryQuadric (quinaryPivotEquiv w p) =
      p.1.2.1*p.1.2.2+(p.1.1.2^2-(quinaryQuadric w/(w 0)^2)*p.1.1.1^2)+p.1.1.1*p.2 := by
  simp [quinaryQuadric, quinaryPivotEquiv]
  field_simp
  ring_char3

theorem quinaryPivot_zero_iff (n : ℕ) (w : Fin 5 → ReeField n) (hw : w 0 ≠ 0)
    (p : ((ReeField n × ReeField n) × ReeField n × ReeField n) × ReeField n) :
    (quinaryQuadric (quinaryPivotEquiv w p) = 0 ∧ quinaryPairing (quinaryPivotEquiv w p) w = 0) ↔
      (p.1.2.1*p.1.2.2+(p.1.1.2^2-(quinaryQuadric w/(w 0)^2)*p.1.1.1^2) = 0 ∧ p.2 = 0) := by
  rw [quinaryPivot_quadric n w hw, quinaryPivot_pairing w hw, mul_eq_zero]
  simp only [hw, false_or]
  constructor
  · rintro ⟨hh,hz⟩
    exact ⟨by simpa [hz] using hh,hz⟩
  · rintro ⟨hh,hz⟩
    exact ⟨by simpa [hz] using hh,hz⟩

theorem quinarySectionCount_pivot (n : ℕ) [Fintype (ReeField n)]
    (w : Fin 5 → ReeField n) (hw : w 0 ≠ 0) :
    quinarySectionCount w = (q n : ℤ)^3+
      (q n : ℤ)*((q n : ℤ)-1)*quadraticChar (ReeField n) (quinaryQuadric w) := by
  unfold quinarySectionCount
  rw [← _root_.Equiv.sum_comp (quinaryPivotEquiv w)]
  simp only [quinaryPivot_zero_iff n w hw]
  rw [Fintype.sum_prod_type]
  have hs (p : (ReeField n × ReeField n) × ReeField n × ReeField n) :
      (∑ e : ReeField n, if p.2.1*p.2.2+(p.1.2^2-(quinaryQuadric w/(w 0)^2)*p.1.1^2) = 0 ∧ e = 0
        then (1 : ℤ) else 0) =
      if p.2.1*p.2.2+(p.1.2^2-(quinaryQuadric w/(w 0)^2)*p.1.1^2) = 0 then 1 else 0 := by
    by_cases hh : p.2.1*p.2.2+(p.1.2^2-(quinaryQuadric w/(w 0)^2)*p.1.1^2) = 0 <;> simp [hh]
  simp_rw [hs]
  change finiteZeroCount (fun p : (ReeField n × ReeField n) × ReeField n × ReeField n =>
    p.2.1*p.2.2+(p.1.2^2-(quinaryQuadric w/(w 0)^2)*p.1.1^2)) = _
  rw [finiteZeroCount_quaternary (by rw [ringChar.eq (ReeField n) 3]; norm_num),
    ← Nat.card_eq_fintype_card, reeField_card]
  congr 2
  rw [div_eq_mul_inv, ← inv_pow, map_mul, quadraticChar_sq_one' (inv_ne_zero hw), mul_one]

end Ree
