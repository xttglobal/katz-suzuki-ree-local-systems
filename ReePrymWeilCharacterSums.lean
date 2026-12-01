/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReePrymRelativePoints
import ReeDefiningFieldCoefficientTrace

/-! The involution x ↦ −x interchanges the opposite cubic characters,
with the constant quadratic factor χ(−1). The exact projective count
therefore gives traces at every extension degree in the original
coefficient field. -/
noncomputable section
namespace Ree.DefiningField.PrymModel
open Ladic Module Finset Polynomial Ree.RationalEquationField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {k : Type} [Field k] [CharP k 3]
theorem katzPhase_eval_neg (n : ℕ) (t z : k) :
    (prymPhase n t).eval (-z) = -(prymPhase n t).eval z := by
  have ho : Odd (h n) := by unfold h; exact Odd.pow (by decide)
  have hq := odd_q n
  have le := three_h_le_q n
  have he : Odd (e n) := by rw [e,Nat.odd_iff]; obtain ⟨_,hh⟩ := ho; obtain ⟨_,hq'⟩ := hq; omega
  have ha : Odd (a n) := by rw [a,Nat.odd_iff]; obtain ⟨_,hh⟩ := ho; obtain ⟨_,hq'⟩ := hq; omega
  have hb : Odd (3*h n+2) := by rw [Nat.odd_iff]; obtain ⟨_,hh⟩ := ho; omega
  have hc : Odd (2*h n+1) := ⟨h n,rfl⟩
  simp only [prymPhase,katzPoly,phasePoly,eval_add,eval_sub,eval_mul,eval_C,eval_comp,eval_pow,eval_X,
    he.neg_pow,ha.neg_pow,hb.neg_pow,hc.neg_pow]
  ring

variable [Fintype k] [DecidableEq k] [Algebra (ZMod 3) k] {E : Type*} [Field E] [CharZero E]

def cubicCharacterSum (φ : AddChar (ZMod 3) E) (n : ℕ) (t : k) : E :=
  ∑ z : k, ((quadraticChar k z : ℤ) : E) * φ (Algebra.trace (ZMod 3) k ((prymPhase n t).eval z))

theorem cubicCharacterSum_opposite (φ : AddChar (ZMod 3) E) (n : ℕ) (t : k) :
    cubicCharacterSum (-φ) n t = ((quadraticChar k (-1) : ℤ) : E) * cubicCharacterSum φ n t := by
  classical
  unfold cubicCharacterSum
  let w := fun z : k => ((quadraticChar k z : ℤ) : E) * (-φ) (Algebra.trace (ZMod 3) k ((prymPhase n t).eval z))
  have subst : (∑ z : k, w z) = ∑ z : k, w (-z) :=
    Fintype.sum_equiv (Equiv.neg k) w (fun z => w (-z)) (by intro z; simp)
  change (∑ z : k, w z) = _
  rw [subst,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  simp only [w,katzPhase_eval_neg,map_neg,AddChar.neg_apply,neg_neg]
  rw [show -z = (-1)*z by ring,map_mul,Int.cast_mul]
  ring

private theorem cubicCharacterFiber (φ : AddChar (ZMod 3) E) (nonzero : φ ≠ 0) (z : k) :
    (Fintype.card {y : k // y^3-y=z} : E) = 1 + φ (Algebra.trace (ZMod 3) k z) + (-φ) (Algebra.trace (ZMod 3) k z) := by
  classical
  have hc : Fintype.card {y : k // y^3-y=z} = if Algebra.trace (ZMod 3) k z = 0 then 3 else 0 := by
    have h := Ladic.finiteTernaryAS_fiber_card k z
    simp only [← Nat.card_eq_fintype_card] at h ⊢
    exact h
  rw [hc]
  let i := Algebra.trace (ZMod 3) k z
  change ((if i=0 then 3 else 0 : ℕ) : E) = 1 + φ i + φ (-i)
  have h := AddChar.sum_eq_zero_iff_ne_zero.mpr nonzero
  change (∑ j : Fin 3, φ j) = 0 at h
  rw [Fin.sum_univ_three] at h
  change φ 0 + φ 1 + φ (-1) = 0 at h
  rw [φ.map_zero_eq_one] at h
  rcases (show ∀ i : ZMod 3, i=0 ∨ i=1 ∨ i= -1 by decide) i with ha|ha|ha
  · norm_num [ha]
  · rw [ha]; norm_num; exact h.symm
  · rw [ha]; norm_num; linear_combination -h

theorem cubicCharacterSum_projective (φ : AddChar (ZMod 3) E) (nonzero : φ ≠ 0) (n : ℕ) (t : k) :
    let f := prymPhase n t
    (Nat.card (compactPoints k (f.comp (X^2))) : E) - Nat.card (compactPoints k f) =
      (1+((quadraticChar k (-1) : ℤ) : E))*cubicCharacterSum φ n t := by
  classical
  let f := prymPhase n t
  have hp := D_mod_three n
  have pos : 0 < f.natDegree := by rw [show f.natDegree = _ from prymPhase_degree n t]; omega
  have prim : ¬3∣f.natDegree := by rw [show f.natDegree = _ from prymPhase_degree n t]; omega
  have pos' : 0 < (f.comp (X^2)).natDegree := by rw [natDegree_comp,natDegree_X_pow]; omega
  have prim' : ¬3∣(f.comp (X^2)).natDegree := by rw [natDegree_comp,natDegree_X_pow]; omega
  change (Nat.card (compactPoints k (f.comp (X^2))) : E) - Nat.card (compactPoints k f) = _
  rw [compactPoints_card k _ pos' prim',compactPoints_card k _ pos prim]
  let c := fun z : k => (Fintype.card {y : k // y^3-y=f.eval z} : E)
  have hc : ringChar k ≠ 2 := by rw [ringChar.eq k 3]; decide
  have eq : (∑ x : k, c (x^2)) = ∑ z : k, (((quadraticChar k z : ℤ) : E)+1)*c z := by
    calc
      _ = ∑ z : k, ∑ x ∈ univ.filter (fun y : k => y^2=z), c (x^2) :=
        (sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _).symm
      _ = _ := by
        apply sum_congr rfl
        intro z _
        have sq : ((univ.filter (fun y : k => y^2=z)).card : E) = ((quadraticChar k z : ℤ) : E)+1 := by
          have h := quadraticChar_card_sqrts hc z
          simp only [Set.toFinset_setOf] at h
          exact_mod_cast h
        rw [← sq,← nsmul_eq_mul,← sum_const]
        exact sum_congr rfl fun x hx => congrArg c (mem_filter.mp hx).2
  have zero : (∑ z : k, ((quadraticChar k z : ℤ) : E)) = 0 := by exact_mod_cast quadraticChar_sum_zero hc
  have total : (∑ x : k, c (x^2)) - ∑ x : k, c x = cubicCharacterSum φ n t + cubicCharacterSum (-φ) n t := by
    rw [eq]
    simp only [add_mul,one_mul,sum_add_distrib,add_sub_cancel_right]
    simp_rw [show ∀ z : k, c z = 1+φ (Algebra.trace (ZMod 3) k (f.eval z))+(-φ) (Algebra.trace (ZMod 3) k (f.eval z)) from
      fun z => cubicCharacterFiber φ nonzero _,mul_add,mul_one]
    rw [sum_add_distrib,sum_add_distrib,zero,zero_add]
    rfl
  rw [cubicCharacterSum_opposite] at total
  simp only [Nat.cast_add,Nat.cast_one,add_sub_add_right_eq_sub,Nat.card_eq_fintype_card,
    ASPoints,Fintype.card_sigma,Nat.cast_sum,eval_comp,eval_pow,eval_X]
  change (∑ x : k, c (x^2)) - ∑ x : k, c x = _
  rw [total,one_add_mul]

end Ree.DefiningField.PrymModel
