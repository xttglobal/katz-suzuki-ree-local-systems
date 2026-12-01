/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.RingTheory.Localization.Away.Basic

/-! Injective algebra maps extend injectively to principal localizations
when the inverted element maps to a unit. The distinguished inverse has
the expected image in a field.
-/

namespace Suzuki

variable {A R S P : Type*} [CommSemiring A] [CommSemiring R] [CommSemiring S]
  [CommSemiring P] [Algebra A R] [Algebra A S] [Algebra A P] [Algebra R S]
  [IsScalarTower A R S] (r : R) [IsLocalization.Away r S]

theorem awayLiftAlgHom_injective (f : R →ₐ[A] P) (hf : IsUnit (f r))
    (hinj : Function.Injective f) :
    Function.Injective (IsLocalization.Away.liftAlgHom r hf : S →ₐ[A] P) := by
  apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers r)
    (IsLocalization.Away.liftAlgHom r hf : S →ₐ[A] P).toRingHom).mpr
  intro x y
  constructor
  · exact congrArg _
  · intro hxy
    change IsLocalization.Away.lift r hf (algebraMap R S x) =
      IsLocalization.Away.lift r hf (algebraMap R S y) at hxy
    rw [IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq] at hxy
    rw [hinj hxy]

include r in
omit [Algebra A R] [IsScalarTower A R S] in
theorem awayAlgHom_ext {f g : S →ₐ[A] P}
    (heq : ∀ x : R, f (algebraMap R S x) = g (algebraMap R S x)) : f = g := by
  apply AlgHom.coe_ringHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers r)
  exact RingHom.ext heq

theorem map_away_invSelf_of_mul_eq_one {P' : Type*} [CommSemiring P'] (f : S →+* P')
    (y : P') (hy : f (algebraMap R S r) * y = 1) :
    f (IsLocalization.Away.invSelf r) = y := by
  have h1 : f (algebraMap R S r) * f (IsLocalization.Away.invSelf r) = 1 := by
    rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  calc
    f (IsLocalization.Away.invSelf r)
        = (f (algebraMap R S r) * y) * f (IsLocalization.Away.invSelf r) := by
          rw [hy, one_mul]
    _ = y * (f (algebraMap R S r) * f (IsLocalization.Away.invSelf r)) := by ring
    _ = y := by rw [h1, mul_one]

variable {F : Type*} [Field F]

theorem map_away_invSelf_to_field (f : S →+* F) (hf : f (algebraMap R S r) ≠ 0) :
    f (IsLocalization.Away.invSelf r) = (f (algebraMap R S r))⁻¹ := by
  apply mul_left_cancel₀ hf
  rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one, mul_inv_cancel₀ hf]

end Suzuki
