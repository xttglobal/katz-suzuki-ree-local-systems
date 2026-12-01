/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalLaurentThreeEquationTower
import Ree.RecenterPolarCoboundary
import Mathlib.FieldTheory.IsAlgClosed.Basic

/- Critical-cluster constants and translated r in the unchanged original
Laurent field. The recentering AS witness is constructed for every
finite-field label, with no delta or scalar equation input. -/
noncomputable section
namespace Ree.LaurentTower
open CoordinateChange
set_option autoImplicit false

def originalClusterCoefficientMap (n : ℕ) : Constants n →+* Extension n :=
  (algebraMap (Base n) (Extension n)).comp HahnSeries.C

def originalClusterDelta (n : ℕ) : Constants n :=
  Classical.choose (IsAlgClosed.exists_pow_nat_eq (-1 : Constants n)
    (Nat.sub_pos_of_lt (q_gt_one n)))

theorem originalClusterDelta_spec (n : ℕ) : originalClusterDelta n ^ (q n - 1) = -1 :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (-1 : Constants n)
    (Nat.sub_pos_of_lt (q_gt_one n)))

def originalClusterNativeDelta (n : ℕ) : Extension n :=
  originalClusterCoefficientMap n (originalClusterDelta n)

theorem originalClusterNativeDelta_spec (n : ℕ) :
    originalClusterNativeDelta n ^ (q n - 1) = -1 := by
  rw [originalClusterNativeDelta, ← map_pow, originalClusterDelta_spec, map_neg, map_one]

theorem originalClusterNativeDelta_ne_zero (n : ℕ) : originalClusterNativeDelta n ≠ 0 := by
  intro hh
  have he := originalClusterNativeDelta_spec n
  rw [hh, zero_pow (Nat.sub_pos_of_lt (q_gt_one n)).ne'] at he
  exact neg_ne_zero.mpr one_ne_zero he.symm

theorem originalClusterNativeDelta_pow_q (n : ℕ) :
    originalClusterNativeDelta n ^ q n = -originalClusterNativeDelta n :=
  recenterCluster_pow_q n _ (originalClusterNativeDelta_spec n)

theorem originalFiniteUnit_pow_q_sub_one (n : ℕ) (eta : (FiniteConstants n)ˣ) :
    constantEmbedding n eta.val ^ (q n - 1) = 1 := by
  have hc : constantEmbedding n eta.val ≠ 0 :=
    by
      intro he
      exact eta.ne_zero ((constantEmbedding n).injective (he.trans (map_zero _).symm))
  apply mul_right_cancel₀ hc
  calc
    _ = constantEmbedding n eta.val ^ q n := by
      rw [← pow_succ, Nat.sub_add_cancel (q_pos n)]
    _ = _ := (constant_pow_q n eta.val).trans (one_mul _).symm

def originalClusterZeta (n : ℕ) (eta : (FiniteConstants n)ˣ) : Extension n :=
  originalClusterNativeDelta n * constantEmbedding n eta.val

theorem originalClusterZeta_spec (n : ℕ) (eta : (FiniteConstants n)ˣ) :
    originalClusterZeta n eta ^ (q n - 1) = -1 := by
  rw [originalClusterZeta, mul_pow, originalClusterNativeDelta_spec,
    originalFiniteUnit_pow_q_sub_one, mul_one]

theorem originalClusterZeta_injective (n : ℕ) :
    Function.Injective (originalClusterZeta n) := by
  intro eta theta he
  apply Units.ext
  apply (constantEmbedding n).injective
  exact mul_left_cancel₀ (originalClusterNativeDelta_ne_zero n) he

theorem originalClusterZeta_card (n : ℕ) :
    Nat.card (Set.range (originalClusterZeta n)) = q n - 1 := by
  classical
  letI : Fintype (FiniteConstants n) := Fintype.ofFinite _
  rw [← Nat.card_congr (Equiv.ofInjective _ (originalClusterZeta_injective n)),
    Nat.card_eq_fintype_card, Fintype.card_units, finiteConstants_card]

def originalClusterS (n : ℕ) : Extension n := originalClusterNativeDelta n * pole n

def originalClusterR (n : ℕ) (a : FiniteConstants n) : Extension n :=
  originalClusterNativeDelta n * ((coordinates n).R + constantEmbedding n a)

theorem originalClusterR_lang (n : ℕ) (a : FiniteConstants n) :
    originalClusterR n a ^ q n + originalClusterR n a = -originalClusterS n := by
  have ha : lang n ((coordinates n).R + constantEmbedding n a) = pole n := by
    rw [lang_add, (equations n).1]
    simp only [lang, constant_pow_q, sub_self, add_zero]
  change (originalClusterNativeDelta n * ((coordinates n).R + constantEmbedding n a)) ^ q n +
    originalClusterNativeDelta n * ((coordinates n).R + constantEmbedding n a) =
      -(originalClusterNativeDelta n * pole n)
  rw [mul_pow, originalClusterNativeDelta_pow_q]
  change ((coordinates n).R + constantEmbedding n a) ^ q n -
    ((coordinates n).R + constantEmbedding n a) = pole n at ha
  linear_combination -originalClusterNativeDelta n * ha

def originalClusterRecenterASPrimitive (n : ℕ) (eta : (FiniteConstants n)ˣ)
    (a : FiniteConstants n) : Extension n :=
  recenterPolarASPrimitive n (originalClusterZeta n eta) (originalClusterR n a)

theorem originalClusterRecenterASPrimitive_equation (n : ℕ)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    originalClusterRecenterASPrimitive n eta a ^ 3 -
      originalClusterRecenterASPrimitive n eta a =
        -originalClusterZeta n eta ^ (2 * h n - 1) * originalClusterR n a ^ (q n * h n) -
          originalClusterZeta n eta ^ e n * originalClusterR n a :=
  recenterPolarASPrimitive_equation n _ _ (originalClusterZeta_spec n eta)

end Ree.LaurentTower
