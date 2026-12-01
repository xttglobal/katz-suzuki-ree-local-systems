/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.QuinarySectionAll
public import Ree.StandardPerpendicular

@[expose] public noncomputable section

/-! # Common perpendiculars to three concrete Ree cap points

The standard two points are e₀ and e₆. Their common perpendicular space
has the five-dimensional form counted in `QuinarySectionAll`.
-/

namespace Ree

open Matrix
open scoped BigOperators Classical

def reeMiddle {F : Type*} (x : Fin 7 → F) : Fin 5 → F :=
  ![x 1,x 2,x 3,x 4,x 5]

def reeMiddleCoordinates (F : Type*) : ((Fin 5 → F) × F × F) ≃ (Fin 7 → F) where
  toFun p := ![p.2.1,p.1 0,p.1 1,p.1 2,p.1 3,p.1 4,p.2.2]
  invFun x := (reeMiddle x,x 0,x 6)
  left_inv p := by
    rcases p with ⟨y,a,b⟩
    apply Prod.ext
    · ext i; fin_cases i <;> rfl
    · rfl
  right_inv x := by ext i; fin_cases i <;> rfl

theorem reeQuadric_middle {F : Type*} [CommRing F] (x : Fin 7 → F) :
    reeQuadric x = x 0*x 6+quinaryQuadric (reeMiddle x) := by
  simp [reeQuadric, quinaryQuadric, reeMiddle]
  ring

theorem reeTripleSection_sum {F : Type*} [Field F] [Fintype F] (r : Fin 7 → F) :
    (∑ x : Fin 7 → F, if reeQuadric x = 0 ∧ x 0 = 0 ∧ x 6 = 0 ∧
      reeBilinear F x r = 0 then (1 : ℤ) else 0) =
      quinarySectionCount (reeMiddle r) := by
  rw [← _root_.Equiv.sum_comp (reeMiddleCoordinates F), Fintype.sum_prod_type]
  have he (y : Fin 5 → F) (a b : F) :
      (reeQuadric (reeMiddleCoordinates F (y,a,b)) = 0 ∧
       reeMiddleCoordinates F (y,a,b) 0 = 0 ∧
       reeMiddleCoordinates F (y,a,b) 6 = 0 ∧
       reeBilinear F (reeMiddleCoordinates F (y,a,b)) r = 0) ↔
      (a = 0 ∧ b = 0 ∧ quinaryQuadric y = 0 ∧ quinaryPairing y (reeMiddle r) = 0) := by
    change (_ ∧ a = 0 ∧ b = 0 ∧ _) ↔ _
    constructor
    · rintro ⟨hQ,rfl,rfl,hB⟩
      refine ⟨rfl,rfl,?_,?_⟩
      · simpa [reeQuadric,reeMiddleCoordinates,quinaryQuadric] using hQ
      · simpa [reeBilinear_apply,reeMiddleCoordinates,quinaryPairing,reeMiddle,
          sub_eq_add_neg,add_assoc,add_left_comm,add_comm] using hB
    · rintro ⟨rfl,rfl,hQ,hB⟩
      refine ⟨?_,rfl,rfl,?_⟩
      · simpa [reeQuadric,reeMiddleCoordinates,quinaryQuadric] using hQ
      · simpa [reeBilinear_apply,reeMiddleCoordinates,quinaryPairing,reeMiddle,
          sub_eq_add_neg,add_assoc,add_left_comm,add_comm] using hB
  have hs (P : Prop) [Decidable P] :
      (∑ a : F, ∑ b : F, if a = 0 ∧ b = 0 ∧ P then (1 : ℤ) else 0) =
      if P then 1 else 0 := by
    have hi (a : F) : (∑ b : F, if a = 0 ∧ b = 0 ∧ P then (1 : ℤ) else 0) =
        if a = 0 ∧ P then 1 else 0 := by
      by_cases ha : a = 0 <;> by_cases hp : P <;> simp [ha,hp]
    simp only [hi]
    by_cases hp : P <;> simp [hp]
  conv_lhs => arg 2; ext y; rw [Fintype.sum_prod_type]
  simp_rw [he,hs]
  rfl

theorem reeTripleSection_vector_card (n : ℕ) [Fintype (ReeField n)]
    (r : Fin 7 → ReeField n) (hr : reeMiddle r ≠ 0) :
    (Nat.card {x : Fin 7 → ReeField n // reeQuadric x = 0 ∧ x 0 = 0 ∧ x 6 = 0 ∧
      reeBilinear (ReeField n) x r = 0} : ℤ) =
      (q n : ℤ)^3+(q n : ℤ)*((q n : ℤ)-1)*quadraticChar (ReeField n)
        (quinaryQuadric (reeMiddle r)) := by
  have hh := reeTripleSection_sum r
  rw [quinarySectionCount_eq n _ hr] at hh
  simp only [Finset.sum_boole, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card] at hh
  exact hh

theorem reeTripleSection_projective_card (n : ℕ) [Fintype (ReeField n)]
    (r : Fin 7 → ReeField n) (hr : reeMiddle r ≠ 0) :
    (Nat.card {p : QuadricProjective (ReeField n) //
      p.1.rep 0 = 0 ∧ p.1.rep 6 = 0 ∧ reeBilinear (ReeField n) p.1.rep r = 0} : ℤ) =
      (q n : ℤ)^2+q n+1+(q n : ℤ)*quadraticChar (ReeField n)
        (quinaryQuadric (reeMiddle r)) := by
  let R := fun x : Fin 7 → ReeField n => x 0 = 0 ∧ x 6 = 0 ∧ reeBilinear (ReeField n) x r = 0
  have h0 : R 0 := by simp [R]
  have hh := quadricSlice_projective_card_mul (ReeField n) R
    (fun a x => by simp [R, map_smul, LinearMap.smul_apply, a.ne_zero]) h0
  rw [reeField_card] at hh
  letI : Nonempty {x : Fin 7 → ReeField n // reeQuadric x = 0 ∧ R x} :=
    ⟨⟨0,by simp [reeQuadric],h0⟩⟩
  have hp : 1 ≤ Nat.card {x : Fin 7 → ReeField n // reeQuadric x = 0 ∧ R x} := Nat.card_pos
  have hq := q_gt_one n
  have hi := congrArg (fun a : ℕ => (a : ℤ)) hh
  simp only [Nat.cast_sub hp, Nat.cast_sub (show 1 ≤ q n by omega),
    Nat.cast_mul, Nat.cast_one] at hi
  change _ * ((q n : ℤ)-1) = _ at hi
  rw [reeTripleSection_vector_card n r hr] at hi
  apply mul_right_cancel₀ (show (q n : ℤ)-1 ≠ 0 by omega)
  rw [hi]
  ring

theorem reeCap_middle_quadric (n : ℕ) (u : ThreeGroup n (ReeField n)) :
    quinaryQuadric (reeMiddle (reeCapVector n (some u))) = -klmWildMatrixHom n u 0 6 := by
  have hh := reeCapVector_singular n (some u)
  rw [reeQuadric_middle] at hh
  have h6 : reeCapVector n (some u) 6 = 1 := by
    simp [reeCapVector,klmWildMatrixHom,klmMatrix]
  have h0 : reeCapVector n (some u) 0 = klmWildMatrixHom n u 0 6 := by
    simp [reeCapVector]
  rw [h0,h6,mul_one] at hh
  exact eq_neg_of_add_eq_zero_left (by simpa [add_comm] using hh)

theorem reeCap_middle_ne_zero (n : ℕ) (u : ThreeGroup n (ReeField n)) (hu : u ≠ 1) :
    reeMiddle (reeCapVector n (some u)) ≠ 0 := by
  intro hz
  have hh := reeCap_middle_quadric n u
  rw [hz] at hh
  have hc : klmWildMatrixHom n u 0 6 = 0 := by simpa [quinaryQuadric] using hh.symm
  exact hu ((klmWild_corner_eq_zero_iff n u).mp hc)

theorem reeCap_triple_perp_projective_card (n : ℕ) [Fintype (ReeField n)]
    (u : ThreeGroup n (ReeField n)) (hu : u ≠ 1) :
    (Nat.card {p : QuadricProjective (ReeField n) //
      p.1.rep 0 = 0 ∧ p.1.rep 6 = 0 ∧
        reeBilinear (ReeField n) p.1.rep (reeCapVector n (some u)) = 0} : ℤ) =
      (q n : ℤ)^2+q n+1-(q n : ℤ)*quadraticChar (ReeField n) (klmWildMatrixHom n u 0 6) := by
  rw [reeTripleSection_projective_card n _ (reeCap_middle_ne_zero n u hu), reeCap_middle_quadric]
  rw [show -klmWildMatrixHom n u 0 6 = (-1)*klmWildMatrixHom n u 0 6 by ring,
    map_mul, quadraticChar_ree_neg_one]
  ring

def reeCapPerpendicular (n : ℕ) (p : QuadricProjective (ReeField n))
    (i : MatrixCosetIndex n) : Prop :=
  reeBilinear (ReeField n) p.1.rep (reeCapVector n i) = 0

theorem reeCapPerpendicular_none (n : ℕ) (p : QuadricProjective (ReeField n)) :
    reeCapPerpendicular n p none ↔ p.1.rep 6 = 0 := by
  simp [reeCapPerpendicular,reeCapVector,reeBilinear_apply]

theorem reeCapPerpendicular_one (n : ℕ) (p : QuadricProjective (ReeField n)) :
    reeCapPerpendicular n p (some 1) ↔ p.1.rep 0 = 0 := by
  simp [reeCapPerpendicular,reeCapVector,reeBilinear_apply]

theorem reeCap_first_perp_card (n : ℕ) :
    Nat.card {p : QuadricProjective (ReeField n) // reeCapPerpendicular n p none} =
      q n*(q n+1)*(q n^2+1)+1 := by
  simpa only [reeCapPerpendicular_none] using reeQuadric_first_perp_projective_card n

theorem reeCap_pair_perp_card (n : ℕ) :
    Nat.card {p : QuadricProjective (ReeField n) //
      reeCapPerpendicular n p none ∧ reeCapPerpendicular n p (some 1)} =
      (q n+1)*(q n^2+1) := by
  simpa only [reeCapPerpendicular_none,reeCapPerpendicular_one,and_comm]
    using reeQuadric_common_perp_projective_card n

theorem reeCap_triple_perp_card (n : ℕ) [Fintype (ReeField n)]
    (u : ThreeGroup n (ReeField n)) (hu : u ≠ 1) :
    (Nat.card {p : QuadricProjective (ReeField n) //
      reeCapPerpendicular n p none ∧ reeCapPerpendicular n p (some 1) ∧
        reeCapPerpendicular n p (some u)} : ℤ) =
      (q n : ℤ)^2+q n+1+(q n : ℤ)*quadraticHeckeCoefficient n u := by
  rw [quadraticHeckeCoefficient_eq_corner n u hu]
  have hh := reeCap_triple_perp_projective_card n u hu
  simp only [sub_eq_add_neg, mul_neg] at hh ⊢
  simp only [reeCapPerpendicular_none,reeCapPerpendicular_one]
  simpa only [reeCapPerpendicular,and_left_comm] using hh

end Ree
