/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.LaurentScaling
import Suzuki.FirstGalois
import Suzuki.ApproximateCenterAlgebra

/-! Tame scaling automorphisms of the constructed first local extension.
The parameter and the whole Laurent-series coefficient field are rescaled;
the maps are lifted through the root-adjoining presentation.
-/

namespace Suzuki

open Polynomial

variable (k : Type*) [Field k] (n : ℕ) (c : SuzukiField n →+* k)

noncomputable def tameBase (η : (SuzukiField n)ˣ) : LaurentSeries k ≃ₐ[k] LaurentSeries k :=
  laurentScaling k (Units.map c.toMonoidHom η⁻¹)

theorem tameBase_parameter (η : (SuzukiField n)ˣ) :
    tameBase k n c η (localParameter k) = algebraMap k (LaurentSeries k) (c (↑η⁻¹ : SuzukiField n)) * localParameter k :=
  laurentScaling_parameter k _

theorem tameBase_S (η : (SuzukiField n)ˣ) :
    tameBase k n c η (localS k) = algebraMap k (LaurentSeries k) (c (η : SuzukiField n)) * localS k := by
  rw [tameBase, laurentScaling_S]
  simp

theorem tameBase_one : tameBase k n c 1 = 1 := by simp [tameBase, laurentScaling_one]

theorem tameBase_mul (η θ : (SuzukiField n)ˣ) : tameBase k n c (η * θ) = tameBase k n c η * tameBase k n c θ := by
  simp only [tameBase, mul_inv, map_mul]
  rw [laurentScaling_mul]

noncomputable def firstTameCoefficient (η : (SuzukiField n)ˣ) : LaurentSeries k →ₐ[k] FirstExtension k n :=
  (IsScalarTower.toAlgHom k (LaurentSeries k) (FirstExtension k n)).comp (tameBase k n c η).toAlgHom

theorem firstTameCoefficient_parameter (η : (SuzukiField n)ˣ) :
    firstTameCoefficient k n c η (localParameter k) = firstConstants k n c (↑η⁻¹ : SuzukiField n) *
      algebraMap (LaurentSeries k) (FirstExtension k n) (localParameter k) := by
  change algebraMap _ _ (tameBase k n c η (localParameter k)) = _
  rw [tameBase_parameter, map_mul]
  rfl

theorem firstTameImage_eval (η : (SuzukiField n)ˣ) :
    (reciprocalTowerPolynomial n (localParameter k)).eval₂ (firstTameCoefficient k n c η)
      (firstConstants k n c (↑η⁻¹ : SuzukiField n) * firstUniformizer k n) = 0 := by
  have hd : firstConstants k n c (↑η⁻¹ : SuzukiField n) ≠ 0 :=
    (_root_.map_ne_zero _).mpr (Units.ne_zero _)
  have hdq := firstConstants_pow_q k n c (↑η⁻¹ : SuzukiField n)
  have hdq' := fixed_pow_q_sub_one n _ hd hdq
  simp only [reciprocalTowerPolynomial, eval₂_add, eval₂_pow, eval₂_X, eval₂_mul, eval₂_C, eval₂_one,
    mul_pow, hdq, hdq', one_mul]
  change firstConstants k n c (↑η⁻¹ : SuzukiField n) * firstUniformizer k n ^ q n +
    firstTameCoefficient k n c η (localParameter k) * (firstUniformizer k n ^ (q n - 1) + 1) = 0
  rw [firstTameCoefficient_parameter]
  calc
    _ = firstConstants k n c (↑η⁻¹ : SuzukiField n) *
        (firstUniformizer k n ^ q n + algebraMap (LaurentSeries k) (FirstExtension k n) (localParameter k) *
          (firstUniformizer k n ^ (q n - 1) + 1)) := by ring
    _ = 0 := by rw [firstUniformizer_equation, mul_zero]

noncomputable def firstTameHom (η : (SuzukiField n)ˣ) : FirstExtension k n →ₐ[k] FirstExtension k n :=
  AdjoinRoot.liftAlgHom _ (firstTameCoefficient k n c η)
    (firstConstants k n c (↑η⁻¹ : SuzukiField n) * firstUniformizer k n) (firstTameImage_eval k n c η)

theorem firstTameHom_base (η : (SuzukiField n)ˣ) (x : LaurentSeries k) :
    firstTameHom k n c η (algebraMap (LaurentSeries k) (FirstExtension k n) x) =
      algebraMap (LaurentSeries k) (FirstExtension k n) (tameBase k n c η x) :=
  AdjoinRoot.liftAlgHom_of _ _ _ _ x

theorem firstTameHom_uniformizer (η : (SuzukiField n)ˣ) :
    firstTameHom k n c η (firstUniformizer k n) = firstConstants k n c (↑η⁻¹ : SuzukiField n) * firstUniformizer k n :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

theorem firstTameHom_R (η : (SuzukiField n)ˣ) :
    firstTameHom k n c η (firstR k n) = firstConstants k n c (η : SuzukiField n) * firstR k n := by
  rw [firstR, map_inv₀, firstTameHom_uniformizer, mul_inv_rev]
  simp [← map_inv₀, mul_comm]

theorem firstTameHom_constants (η : (SuzukiField n)ˣ) (a : SuzukiField n) :
    firstTameHom k n c η (firstConstants k n c a) = firstConstants k n c a :=
  (firstTameHom k n c η).commutes (c a)

theorem firstTameHom_one : firstTameHom k n c 1 = AlgHom.id k (FirstExtension k n) := by
  apply AdjoinRoot.algHom_ext'
  · ext x
    change firstTameHom k n c 1 (algebraMap (LaurentSeries k) (FirstExtension k n) x) = _
    rw [firstTameHom_base, tameBase_one]
    rfl
  · change firstTameHom k n c 1 (firstUniformizer k n) = firstUniformizer k n
    simp [firstTameHom_uniformizer]

theorem firstTameHom_mul (η θ : (SuzukiField n)ˣ) :
    firstTameHom k n c (η * θ) = (firstTameHom k n c η).comp (firstTameHom k n c θ) := by
  apply AdjoinRoot.algHom_ext'
  · ext x
    change firstTameHom k n c (η * θ) (algebraMap (LaurentSeries k) (FirstExtension k n) x) =
      firstTameHom k n c η (firstTameHom k n c θ (algebraMap (LaurentSeries k) (FirstExtension k n) x))
    rw [firstTameHom_base, firstTameHom_base, firstTameHom_base, tameBase_mul, AlgEquiv.mul_apply]
  · change firstTameHom k n c (η * θ) (firstUniformizer k n) =
      firstTameHom k n c η (firstTameHom k n c θ (firstUniformizer k n))
    simp only [firstTameHom_uniformizer, map_mul, firstTameHom_constants, mul_inv, Units.val_mul]
    ring

noncomputable def firstTame (η : (SuzukiField n)ˣ) : FirstExtension k n ≃ₐ[k] FirstExtension k n :=
  AlgEquiv.ofAlgHom (firstTameHom k n c η) (firstTameHom k n c η⁻¹)
    (by rw [← firstTameHom_mul, mul_inv_cancel, firstTameHom_one])
    (by rw [← firstTameHom_mul, inv_mul_cancel, firstTameHom_one])

theorem firstTame_base (η : (SuzukiField n)ˣ) (x : LaurentSeries k) :
    firstTame k n c η (algebraMap (LaurentSeries k) (FirstExtension k n) x) =
      algebraMap (LaurentSeries k) (FirstExtension k n) (tameBase k n c η x) := firstTameHom_base k n c η x

theorem firstTame_R (η : (SuzukiField n)ˣ) :
    firstTame k n c η (firstR k n) = firstConstants k n c (η : SuzukiField n) * firstR k n := firstTameHom_R k n c η

theorem firstTame_one : firstTame k n c 1 = 1 := by
  apply AlgEquiv.coe_toAlgHom_injective
  exact firstTameHom_one k n c

theorem firstTame_mul (η θ : (SuzukiField n)ˣ) : firstTame k n c (η * θ) = firstTame k n c η * firstTame k n c θ := by
  apply AlgEquiv.coe_toAlgHom_injective
  exact firstTameHom_mul k n c η θ

end Suzuki
