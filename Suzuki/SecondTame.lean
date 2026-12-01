/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.FirstTame
import Suzuki.SecondGalois

/-! Tame scaling on the second local field. These are coefficient field
automorphisms, since they rescale the Laurent-series parameter.
-/

namespace Suzuki

open Polynomial

variable (k : Type*) [Field k] [CharP k 2] (n : ℕ) (c : SuzukiField n →+* k)

omit [CharP k 2] in
theorem first_coefficient_algHom_ext {M : Type*} [Field M] [Algebra k M]
    {f g : FirstExtension k n →ₐ[k] M}
    (hbase : ∀ x : LaurentSeries k, f (algebraMap _ _ x) = g (algebraMap _ _ x))
    (hR : f (firstR k n) = g (firstR k n)) : f = g := by
  apply AdjoinRoot.algHom_ext'
  · exact AlgHom.ext hbase
  · change f (firstUniformizer k n) = g (firstUniformizer k n)
    rw [firstR, map_inv₀, map_inv₀] at hR
    exact inv_injective hR

include c in
theorem second_coefficient_algHom_ext {M : Type*} [Field M] [Algebra k M]
    {f g : SecondExtension k n →ₐ[k] M}
    (hbase : ∀ x : LaurentSeries k, f (algebraMap _ _ x) = g (algebraMap _ _ x))
    (hR : f (secondR k n) = g (secondR k n)) (hZ : f (secondZ k n) = g (secondZ k n)) : f = g := by
  have hc : f.comp (IsScalarTower.toAlgHom k (FirstExtension k n) (SecondExtension k n)) =
      g.comp (IsScalarTower.toAlgHom k (FirstExtension k n) (SecondExtension k n)) :=
    first_coefficient_algHom_ext k n hbase hR
  let e := (secondPresentation k n c).restrictScalars k
  have he : f.comp e.toAlgHom = g.comp e.toAlgHom := by
    apply AdjoinRoot.algHom_ext'
    · apply AlgHom.ext
      intro x
      change f (secondPresentation k n c (algebraMap _ _ x)) = g (secondPresentation k n c (algebraMap _ _ x))
      rw [(secondPresentation k n c).commutes]
      exact DFunLike.congr_fun hc x
    · change f (secondPresentation k n c _) = g (secondPresentation k n c _)
      rw [secondPresentation_root]
      exact hZ
  ext x
  obtain ⟨y, rfl⟩ := e.surjective x
  exact DFunLike.congr_fun he y

noncomputable def secondTameCoefficient (η : (SuzukiField n)ˣ) : FirstExtension k n →ₐ[k] SecondExtension k n :=
  (IsScalarTower.toAlgHom k (FirstExtension k n) (SecondExtension k n)).comp (firstTame k n c η).toAlgHom

omit [CharP k 2] in
theorem secondTameCoefficient_R (η : (SuzukiField n)ˣ) :
    secondTameCoefficient k n c η (firstR k n) = secondConstants k n c (η : SuzukiField n) * secondR k n := by
  change algebraMap _ _ (firstTame k n c η (firstR k n)) = _
  rw [firstTame_R, map_mul]
  rfl

omit [CharP k 2] in
theorem secondTameCoefficient_base (η : (SuzukiField n)ˣ) (x : LaurentSeries k) :
    secondTameCoefficient k n c η (algebraMap (LaurentSeries k) (FirstExtension k n) x) =
      algebraMap (LaurentSeries k) (SecondExtension k n) (tameBase k n c η x) := by
  change algebraMap _ _ (firstTame k n c η (algebraMap (LaurentSeries k) (FirstExtension k n) x)) = _
  rw [firstTame_base]
  rfl

omit [CharP k 2] in
theorem secondTameCoefficient_parameter (η : (SuzukiField n)ˣ) :
    secondTameCoefficient k n c η (secondParameter k n) =
      secondConstants k n c (η : SuzukiField n) ^ (h n + 1) * (secondR k n ^ h n * secondS k n) := by
  change secondTameCoefficient k n c η
    (firstR k n ^ h n * algebraMap (LaurentSeries k) (FirstExtension k n) (localS k)) = _
  rw [map_mul, map_pow, secondTameCoefficient_R, secondTameCoefficient_base, tameBase_S, map_mul]
  change (secondConstants k n c (η : SuzukiField n) * secondR k n) ^ h n *
    (secondConstants k n c (η : SuzukiField n) * secondS k n) = _
  rw [mul_pow, pow_succ]
  ring

theorem secondTameImage_eval (η : (SuzukiField n)ˣ) :
    (additiveTowerPolynomial n (secondParameter k n)).eval₂ (secondTameCoefficient k n c η)
      (secondConstants k n c (η : SuzukiField n) ^ (h n + 1) * secondZ k n) = 0 := by
  have hdq : (secondConstants k n c (η : SuzukiField n) ^ (h n + 1)) ^ q n =
      secondConstants k n c (η : SuzukiField n) ^ (h n + 1) := by
    rw [← pow_mul, Nat.mul_comm (h n + 1) (q n), pow_mul, secondConstants_pow_q]
  simp only [additiveTowerPolynomial, eval₂_add, eval₂_pow, eval₂_X, eval₂_C, mul_pow, hdq]
  rw [← add_assoc]
  change secondConstants k n c (η : SuzukiField n) ^ (h n + 1) * secondZ k n ^ q n +
    secondConstants k n c (η : SuzukiField n) ^ (h n + 1) * secondZ k n +
    secondTameCoefficient k n c η (secondParameter k n) = 0
  rw [← mul_add, secondZ_equation, secondTameCoefficient_parameter, CharTwo.add_self_eq_zero]

noncomputable def secondTameHom (η : (SuzukiField n)ˣ) : SecondExtension k n →ₐ[k] SecondExtension k n :=
  (AdjoinRoot.liftAlgHom _ (secondTameCoefficient k n c η)
    (secondConstants k n c (η : SuzukiField n) ^ (h n + 1) * secondZ k n) (secondTameImage_eval k n c η)).comp
    ((secondPresentation k n c).symm.restrictScalars k).toAlgHom

theorem secondTameHom_first (η : (SuzukiField n)ˣ) (x : FirstExtension k n) :
    secondTameHom k n c η (algebraMap (FirstExtension k n) (SecondExtension k n) x) =
      secondTameCoefficient k n c η x := by
  change AdjoinRoot.liftAlgHom _ _ _ (secondTameImage_eval k n c η)
    ((secondPresentation k n c).symm (algebraMap _ _ x)) = _
  rw [(secondPresentation k n c).symm.commutes]
  exact AdjoinRoot.liftAlgHom_of _ _ _ _ x

theorem secondTameHom_base (η : (SuzukiField n)ˣ) (x : LaurentSeries k) :
    secondTameHom k n c η (algebraMap (LaurentSeries k) (SecondExtension k n) x) =
      algebraMap (LaurentSeries k) (SecondExtension k n) (tameBase k n c η x) :=
  (secondTameHom_first k n c η _).trans (secondTameCoefficient_base k n c η x)

theorem secondTameHom_R (η : (SuzukiField n)ˣ) :
    secondTameHom k n c η (secondR k n) = secondConstants k n c (η : SuzukiField n) * secondR k n :=
  (secondTameHom_first k n c η _).trans (secondTameCoefficient_R k n c η)

theorem secondTameHom_Z (η : (SuzukiField n)ˣ) :
    secondTameHom k n c η (secondZ k n) = secondConstants k n c (η : SuzukiField n) ^ (h n + 1) * secondZ k n := by
  change AdjoinRoot.liftAlgHom _ _ _ (secondTameImage_eval k n c η)
    ((secondPresentation k n c).symm (secondZ k n)) = _
  rw [secondPresentation_symm_root, AdjoinRoot.liftAlgHom_root]

theorem secondTameHom_constants (η : (SuzukiField n)ˣ) (a : SuzukiField n) :
    secondTameHom k n c η (secondConstants k n c a) = secondConstants k n c a :=
  (secondTameHom k n c η).commutes (c a)

theorem secondTameHom_one : secondTameHom k n c 1 = AlgHom.id k (SecondExtension k n) := by
  apply second_coefficient_algHom_ext k n c
  · intro x
    rw [secondTameHom_base, tameBase_one]
    rfl
  · change secondTameHom k n c 1 (secondR k n) = secondR k n
    simp [secondTameHom_R]
  · change secondTameHom k n c 1 (secondZ k n) = secondZ k n
    simp [secondTameHom_Z]

theorem secondTameHom_mul (η θ : (SuzukiField n)ˣ) :
    secondTameHom k n c (η * θ) = (secondTameHom k n c η).comp (secondTameHom k n c θ) := by
  apply second_coefficient_algHom_ext k n c
  · intro x
    change secondTameHom k n c (η * θ) (algebraMap (LaurentSeries k) (SecondExtension k n) x) =
      secondTameHom k n c η (secondTameHom k n c θ (algebraMap (LaurentSeries k) (SecondExtension k n) x))
    rw [secondTameHom_base, secondTameHom_base, secondTameHom_base, tameBase_mul, AlgEquiv.mul_apply]
  · change secondTameHom k n c (η * θ) (secondR k n) = secondTameHom k n c η (secondTameHom k n c θ (secondR k n))
    simp only [secondTameHom_R, map_mul, secondTameHom_constants, Units.val_mul]
    ring
  · change secondTameHom k n c (η * θ) (secondZ k n) = secondTameHom k n c η (secondTameHom k n c θ (secondZ k n))
    simp only [secondTameHom_Z, map_mul, map_pow, secondTameHom_constants, Units.val_mul, mul_pow]
    ring

noncomputable def secondTame (η : (SuzukiField n)ˣ) : SecondExtension k n ≃ₐ[k] SecondExtension k n :=
  AlgEquiv.ofAlgHom (secondTameHom k n c η) (secondTameHom k n c η⁻¹)
    (by rw [← secondTameHom_mul, mul_inv_cancel, secondTameHom_one])
    (by rw [← secondTameHom_mul, inv_mul_cancel, secondTameHom_one])

theorem secondTame_base (η : (SuzukiField n)ˣ) (x : LaurentSeries k) :
    secondTame k n c η (algebraMap (LaurentSeries k) (SecondExtension k n) x) =
      algebraMap (LaurentSeries k) (SecondExtension k n) (tameBase k n c η x) := secondTameHom_base k n c η x

theorem secondTame_R (η : (SuzukiField n)ˣ) :
    secondTame k n c η (secondR k n) = secondConstants k n c (η : SuzukiField n) * secondR k n := secondTameHom_R k n c η

theorem secondTame_Z (η : (SuzukiField n)ˣ) :
    secondTame k n c η (secondZ k n) = secondConstants k n c (η : SuzukiField n) ^ (h n + 1) * secondZ k n := secondTameHom_Z k n c η

theorem secondTame_constants (η : (SuzukiField n)ˣ) (a : SuzukiField n) :
    secondTame k n c η (secondConstants k n c a) = secondConstants k n c a := secondTameHom_constants k n c η a

theorem secondTame_one : secondTame k n c 1 = 1 := by
  apply AlgEquiv.coe_toAlgHom_injective
  exact secondTameHom_one k n c

theorem secondTame_mul (η θ : (SuzukiField n)ˣ) : secondTame k n c (η * θ) = secondTame k n c η * secondTame k n c θ := by
  apply AlgEquiv.coe_toAlgHom_injective
  exact secondTameHom_mul k n c η θ

noncomputable def secondTameHomGroup : (SuzukiField n)ˣ →* (SecondExtension k n ≃ₐ[k] SecondExtension k n) where
  toFun := secondTame k n c
  map_one' := secondTame_one k n c
  map_mul' := secondTame_mul k n c

end Suzuki
