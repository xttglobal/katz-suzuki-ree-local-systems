/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.RingTheory.Localization.FractionRing

/-! Extension of algebra automorphisms to a fraction field is a faithful
homomorphism of automorphism groups.
-/

namespace Suzuki

theorem algEquiv_fourfold_of_pow_four_eq_one {R A : Type*} [CommSemiring R] [CommRing A]
    [Algebra R A] (σ : A ≃ₐ[R] A) (hσ : σ ^ 4 = 1) (x : A) :
    σ (σ (σ (σ x))) = x := by
  have hh := congrArg (fun f : A ≃ₐ[R] A => f x) hσ
  simpa only [pow_succ, pow_zero, AlgEquiv.mul_apply, AlgEquiv.one_apply] using hh

variable {R A F : Type*} [CommSemiring R] [CommRing A] [Field F]
  [Algebra R A] [Algebra R F] [Algebra A F] [IsFractionRing A F] [IsScalarTower R A F]

noncomputable def fractionAlgAutHom : (A ≃ₐ[R] A) →* (F ≃ₐ[R] F) where
  toFun := IsFractionRing.algEquivOfAlgEquiv
  map_one' := by
    apply AlgEquiv.coe_toAlgHom_injective
    apply AlgHom.coe_ringHom_injective
    apply IsFractionRing.ringHom_ext (A := A)
    intro x
    change (IsFractionRing.algEquivOfAlgEquiv (1 : A ≃ₐ[R] A)) (algebraMap A F x) = algebraMap A F x
    rw [IsFractionRing.algEquivOfAlgEquiv_algebraMap]
    rfl
  map_mul' f g := by
    apply AlgEquiv.coe_toAlgHom_injective
    apply AlgHom.coe_ringHom_injective
    apply IsFractionRing.ringHom_ext (A := A)
    intro x
    change (IsFractionRing.algEquivOfAlgEquiv (f * g)) (algebraMap A F x) =
      (IsFractionRing.algEquivOfAlgEquiv f) ((IsFractionRing.algEquivOfAlgEquiv g) (algebraMap A F x))
    rw [IsFractionRing.algEquivOfAlgEquiv_algebraMap,
      IsFractionRing.algEquivOfAlgEquiv_algebraMap, IsFractionRing.algEquivOfAlgEquiv_algebraMap]
    rfl

theorem fractionAlgAutHom_base (f : A ≃ₐ[R] A) (x : A) :
    fractionAlgAutHom (F := F) f (algebraMap A F x) = algebraMap A F (f x) :=
  IsFractionRing.algEquivOfAlgEquiv_algebraMap f x

theorem fractionAlgAutHom_injective [IsDomain A] :
    Function.Injective (fractionAlgAutHom (R := R) (A := A) (F := F)) := by
  intro f g hh
  ext x
  apply IsFractionRing.injective A F
  have hh' := congrArg (fun σ : F ≃ₐ[R] F => σ (algebraMap A F x)) hh
  simpa only [fractionAlgAutHom_base] using hh'

end Suzuki
