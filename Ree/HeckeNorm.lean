/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.HeckeSquare

@[expose] public noncomputable section

/-! # The Hecke coefficient as a concrete matrix-corner character sum -/

namespace Ree

open Matrix ThreeGroup
open scoped BigOperators Classical

variable (n : ℕ)

theorem klmBorel_weyl_wild_corner (b : BorelGroup n) (u : ThreeGroup n (ReeField n)) :
    ((klmBorelGL n b * reeWeylGL n * klmWildGL n u : GL (Fin 7) (ReeField n)) :
      Matrix (Fin 7) (Fin 7) (ReeField n)) 6 0 =
      -((klmTorusWeights n (thetaUnit n (thetaUnit n b.right)) 6 : (ReeField n)ˣ) : ReeField n) := by
  have hcol (k : Fin 7) :
      klmWildMatrixHom n u k 0 = if k = 0 then 1 else 0 := by
    fin_cases k <;> simp [klmWildMatrixHom, klmMatrix]
  change (((klmBorelGL n b : Matrix (Fin 7) (Fin 7) (ReeField n)) *
    reeWeylMatrix (ReeField n)) * klmWildMatrixHom n u) 6 0 = _
  rw [Matrix.mul_apply]
  simp only [hcol, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [mul_reeWeyl_entry]
  change -(klmBorelGL n b : Matrix (Fin 7) (Fin 7) (ReeField n)) 6 6 = _
  congr 1
  change (klmMatrix n (klmCoordinates n b.left).1 (klmCoordinates n b.left).2.1
    (klmCoordinates n b.left).2.2 * Matrix.diagonal (fun i =>
      (klmTorusWeights n (thetaUnit n (thetaUnit n b.right)) i).val)) 6 6 = _
  rw [Matrix.mul_diagonal]
  simp [klmMatrix]

theorem oppositeBruhat_corner (u : ThreeGroup n (ReeField n)) (hu : u ≠ 1) :
    klmWildMatrixHom n u 0 6 =
      -((klmTorusWeights n (thetaUnit n (thetaUnit n (oppositeBruhatBorel n u).right)) 6 :
        (ReeField n)ˣ) : ReeField n) := by
  obtain ⟨p,hp⟩ := oppositeBruhat_normal_form n u hu
  have hg := congrArg Subtype.val hp
  simp only [Subgroup.coe_mul,matrixGroupWeyl_val,matrixGroupWild_val] at hg
  change reeWeylGL n * klmWildGL n u * reeWeylGL n =
    klmBorelGL n (oppositeBruhatBorel n u) * reeWeylGL n * klmWildGL n p at hg
  have hv := congrArg (fun g : GL (Fin 7) (ReeField n) =>
    (g : Matrix (Fin 7) (Fin 7) (ReeField n)) 6 0) hg
  change (reeWeylMatrix (ReeField n) * klmWildMatrixHom n u * reeWeylMatrix (ReeField n)) 6 0 =
    ((klmBorelGL n (oppositeBruhatBorel n u) * reeWeylGL n * klmWildGL n p :
      GL (Fin 7) (ReeField n)) : Matrix (Fin 7) (Fin 7) (ReeField n)) 6 0 at hv
  rw [reeWeyl_conj_entry,klmBorel_weyl_wild_corner] at hv
  exact hv

variable [Fintype (ReeField n)]

theorem quadraticChar_reeTheta (x : ReeField n) :
    quadraticChar (ReeField n) (reeTheta n x) = quadraticChar (ReeField n) x := by
  have hh := (quadraticChar_isQuadratic (F := ReeField n)).pow_odd
    (show Odd (h n) from (by simpa [h] using (show Odd (3 : ℕ) by decide).pow (n := n)))
  have hx := congrArg (fun χ : MulChar (ReeField n) ℤ => χ x) hh
  simpa only [reeTheta_apply,map_pow,
    MulChar.pow_apply' _ (Nat.ne_of_gt (h_pos n))] using hx

theorem quadraticChar_ree_neg_one : quadraticChar (ReeField n) (-1) = -1 := by
  rw [quadraticChar_neg_one (by rw [ringChar.eq (ReeField n) 3]; norm_num)]
  rw [← Nat.card_eq_fintype_card,reeField_card,ZMod.χ₄_nat_eq_if_mod_four,q_mod_four]
  norm_num [q,Nat.pow_mod]

theorem quadraticChar_tame_last (t : (ReeField n)ˣ) :
    quadraticChar (ReeField n)
      ((klmTorusWeights n (thetaUnit n (thetaUnit n t)) 6 : (ReeField n)ˣ) : ReeField n) =
      quadraticChar (ReeField n) (t : ReeField n) := by
  have hi (x : ReeField n) : quadraticChar (ReeField n) x⁻¹ = quadraticChar (ReeField n) x := by
    rw [← MulChar.inv_apply',(quadraticChar_isQuadratic (F := ReeField n)).inv]
  change quadraticChar (ReeField n)
    (↑(((thetaUnit n (thetaUnit n t))^2 * (thetaUnit n (thetaUnit n (thetaUnit n t)))^3)⁻¹) : ReeField n) = _
  simp only [Units.val_inv_eq_inv_val,Units.val_mul,Units.val_pow_eq_pow_val,thetaUnit_val,
    hi,map_mul,map_pow,quadraticChar_reeTheta]
  have ht := quadraticChar_sq_one (F := ReeField n) t.ne_zero
  calc
    _ = quadraticChar (ReeField n) (t : ReeField n)^2 *
        (quadraticChar (ReeField n) (t : ReeField n)^2 * quadraticChar (ReeField n) (t : ReeField n)) := by ring
    _ = _ := by rw [ht]; ring

theorem quadraticHeckeCoefficient_eq_corner (u : ThreeGroup n (ReeField n)) (hu : u ≠ 1) :
    quadraticHeckeCoefficient n u = -quadraticChar (ReeField n) (klmWildMatrixHom n u 0 6) := by
  rw [oppositeBruhat_corner n u hu,show -(↑(klmTorusWeights n
    (thetaUnit n (thetaUnit n (oppositeBruhatBorel n u).right)) 6) : ReeField n) =
      -1 * ↑(klmTorusWeights n (thetaUnit n (thetaUnit n (oppositeBruhatBorel n u).right)) 6) by ring,
    map_mul,quadraticChar_ree_neg_one,quadraticChar_tame_last]
  simp [quadraticHeckeCoefficient]

noncomputable local instance heckeNormWildFintype : Fintype (ThreeGroup n (ReeField n)) :=
  Fintype.ofEquiv (ReeField n × ReeField n × ReeField n) ThreeGroup.equivProd.symm

theorem quadraticHeckeParameter_eq_corner_sum :
    quadraticHeckeParameter n =
      -∑ u : ThreeGroup n (ReeField n), quadraticChar (ReeField n) (klmWildMatrixHom n u 0 6) := by
  unfold quadraticHeckeParameter
  calc
    _ = ∑ u ∈ Finset.univ.erase (1 : ThreeGroup n (ReeField n)),
        -quadraticChar (ReeField n) (klmWildMatrixHom n u 0 6) := by
      apply Finset.sum_congr rfl
      intro u hu
      exact quadraticHeckeCoefficient_eq_corner n u (Finset.mem_erase.mp hu).1
    _ = _ := by
      rw [Finset.sum_neg_distrib]
      congr 1
      apply Finset.sum_erase
      simp

end Ree
