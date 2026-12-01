/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.HeckeNorm

@[expose] public noncomputable section

/-! # Rewriting the concrete Hecke parameter as a Ree norm sum

All changes of variables are explicit bijections.
-/

namespace Ree

open scoped BigOperators Classical

variable (n : ℕ) [Fintype (ReeField n)]

theorem quadraticChar_reeTitsTheta (x : ReeField n) :
    quadraticChar (ReeField n) (reeTitsTheta n x) = quadraticChar (ReeField n) x := by
  rw [reeTitsTheta_apply, map_pow, quadraticChar_reeTheta]
  by_cases hx : x = 0
  · simp [hx]
  · have hh := quadraticChar_sq_one (F := ReeField n) hx
    calc
      _ = quadraticChar (ReeField n) x ^ 2 * quadraticChar (ReeField n) x := by ring
      _ = _ := by rw [hh, one_mul]

/-- Triangular change from the KLM coordinates to the De Medts–Weiss norm. -/
noncomputable def klmNormCoordinates :
    (ReeField n × ReeField n × ReeField n) ≃ (ReeField n × ReeField n × ReeField n) where
  toFun p := (p.1, p.2.1 + p.1 * reeTitsTheta n p.1, p.2.2 - p.1 * p.2.1)
  invFun p := (p.1, p.2.1 - p.1 * reeTitsTheta n p.1,
    p.2.2 + p.1 * (p.2.1 - p.1 * reeTitsTheta n p.1))
  left_inv p := by rcases p with ⟨t,u,v⟩; simp
  right_inv p := by rcases p with ⟨t,u,v⟩; simp

theorem quadraticChar_reeNorm_klm (t u v : ReeField n) :
    quadraticChar (ReeField n)
      (reeNorm n t (u + t * reeTitsTheta n t) (v - t * u)) =
      -quadraticChar (ReeField n) (klmMatrix n t u v 0 6) := by
  rw [reeNorm_klm_corner, show -reeTitsTheta n (klmMatrix n t u v 0 6) =
    -1 * reeTitsTheta n (klmMatrix n t u v 0 6) by ring,
    map_mul, quadraticChar_ree_neg_one, quadraticChar_reeTitsTheta, neg_one_mul]

noncomputable local instance normSumWildFintype : Fintype (ThreeGroup n (ReeField n)) :=
  Fintype.ofEquiv (ReeField n × ReeField n × ReeField n) ThreeGroup.equivProd.symm

theorem quadraticHeckeParameter_eq_norm_sum :
    quadraticHeckeParameter n =
      ∑ a : ReeField n, ∑ b : ReeField n, ∑ c : ReeField n,
        quadraticChar (ReeField n) (reeNorm n a b c) := by
  rw [quadraticHeckeParameter_eq_corner_sum, ← Finset.sum_neg_distrib]
  have hc := _root_.Equiv.sum_comp ((klmCoordinates n).trans (klmNormCoordinates n))
    (fun p : ReeField n × ReeField n × ReeField n =>
      quadraticChar (ReeField n) (reeNorm n p.1 p.2.1 p.2.2))
  simp only [Equiv.trans_apply, klmNormCoordinates, Equiv.coe_fn_mk,
    quadraticChar_reeNorm_klm] at hc
  change (∑ u : ThreeGroup n (ReeField n),
    -quadraticChar (ReeField n) (klmMatrix n (klmCoordinates n u).1
      (klmCoordinates n u).2.1 (klmCoordinates n u).2.2 0 6)) = _
  rw [hc, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  exact Fintype.sum_prod_type _

theorem quadraticChar_reeNorm_scale (t a b c : ReeField n) (ht : t ≠ 0) :
    quadraticChar (ReeField n)
      (reeNorm n (t*a) (t*reeTitsTheta n t*b) (t^2*reeTitsTheta n t*c)) =
      quadraticChar (ReeField n) (reeNorm n a b c) := by
  rw [reeNorm_scale, map_mul, map_mul, map_pow, map_pow, quadraticChar_reeTitsTheta]
  have hh := quadraticChar_sq_one (F := ReeField n) ht
  calc
    _ = (quadraticChar (ReeField n) t ^ 2)^3 *
        quadraticChar (ReeField n) (reeNorm n a b c) := by ring
    _ = _ := by rw [hh]; ring

theorem reeNorm_sum_nonzero_first (a : ReeField n) (ha : a ≠ 0) :
    (∑ b : ReeField n, ∑ c : ReeField n, quadraticChar (ReeField n) (reeNorm n a b c)) =
      ∑ b : ReeField n, ∑ c : ReeField n, quadraticChar (ReeField n) (reeNorm n 1 b c) := by
  have hθ : reeTitsTheta n a ≠ 0 := (map_ne_zero (reeTitsTheta n)).mpr ha
  have hb := _root_.Equiv.sum_comp (Equiv.mulLeft₀ (a*reeTitsTheta n a) (mul_ne_zero ha hθ))
    (fun b => ∑ c : ReeField n, quadraticChar (ReeField n) (reeNorm n a b c))
  rw [← hb]
  apply Finset.sum_congr rfl
  intro b _
  change (∑ c : ReeField n,
    quadraticChar (ReeField n) (reeNorm n a (a*reeTitsTheta n a*b) c)) = _
  have hc := _root_.Equiv.sum_comp
    (Equiv.mulLeft₀ (a^2*reeTitsTheta n a) (mul_ne_zero (pow_ne_zero _ ha) hθ))
    (fun c => quadraticChar (ReeField n) (reeNorm n a (a*reeTitsTheta n a*b) c))
  rw [← hc]
  apply Finset.sum_congr rfl
  intro c _
  simpa using quadraticChar_reeNorm_scale n a 1 b c ha

theorem quadraticHeckeParameter_eq_norm_slices :
    quadraticHeckeParameter n =
      (∑ b : ReeField n, ∑ c : ReeField n, quadraticChar (ReeField n) (reeNorm n 0 b c)) +
      ((q n : ℤ)-1) *
        ∑ b : ReeField n, ∑ c : ReeField n, quadraticChar (ReeField n) (reeNorm n 1 b c) := by
  rw [quadraticHeckeParameter_eq_norm_sum,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ReeField n))]
  congr 1
  calc
    _ = ∑ _a ∈ Finset.univ.erase (0 : ReeField n),
        ∑ b : ReeField n, ∑ c : ReeField n, quadraticChar (ReeField n) (reeNorm n 1 b c) := by
      apply Finset.sum_congr rfl
      intro a ha
      exact reeNorm_sum_nonzero_first n a (Finset.mem_erase.mp ha).1
    _ = _ := by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one,
        ← Nat.card_eq_fintype_card, reeField_card]

omit [Fintype (ReeField n)] in
theorem reeNorm_one_shift (d c : ReeField n) :
    reeNorm n 1 (d-1) c = d*reeTitsTheta n d-d^2+c^2-reeTitsTheta n c-1 := by
  simp only [reeNorm, map_one, map_sub]
  ring

end Ree
