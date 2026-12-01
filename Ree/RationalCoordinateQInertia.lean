/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalCoordinateQNormalizationAction
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-! Every prime of the complementary normalization has trivial Q
inertia. The triangular affine coordinate calculation applies to its
residue character, without a localization-finiteness assumption. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

local instance coordinateQInertiaBase_algebra (n : ℕ) : Algebra (Base n) (embeddedField n) :=
  (embeddedField n).toSubalgebra.algebra
local instance coordinateQInertiaBase_smul (n : ℕ) : SMul (Base n) (embeddedField n) :=
  (coordinateQInertiaBase_algebra n).toSMul
local instance coordinateQInertiaBase_module (n : ℕ) : Module (Base n) (embeddedField n) :=
  Algebra.toModule

private theorem coordinateQ_inl (n : ℕ) (g : coordinateQSubgroup n) :
    (g : BorelGroup n) = SemidirectProduct.inl (g : BorelGroup n).left := by
  have hr := ((mem_coordinateQSubgroup n (g : BorelGroup n)).mp g.property).1
  exact (SemidirectProduct.inl_left_mul_inr_right (g : BorelGroup n)).symm.trans (by simp [hr])

private theorem coordinateQ_wild_action (n : ℕ) (g : coordinateQSubgroup n)
    (x : infinityNormalization n) :
    g • x = infinityWildAutomorphism n ((g : BorelGroup n).left⁻¹) x := by
  apply Subtype.val_injective
  change borelGaloisEquiv n (g : BorelGroup n) (x : embeddedField n) =
    ((borelGaloisEquiv n (SemidirectProduct.inl ((g : BorelGroup n).left⁻¹)))⁻¹)
      (x : embeddedField n)
  have hσ : (borelGaloisEquiv n (SemidirectProduct.inl ((g : BorelGroup n).left⁻¹)))⁻¹ =
      borelGaloisEquiv n (g : BorelGroup n) := by
    rw [map_inv, map_inv, inv_inv, ← coordinateQ_inl n g]
  exact congrArg (fun σ : embeddedField n ≃ₐ[Base n] embeddedField n =>
    σ (x : embeddedField n)) hσ.symm

theorem coordinateQNormalization_no_fixed_character (n : ℕ)
    (g : coordinateQSubgroup n) {B : Type*} [CommRing B] [Nontrivial B]
    (χ : infinityNormalization n →+* B)
    (he : χ.comp (MulSemiringAction.toRingHom (coordinateQSubgroup n)
      (infinityNormalization n) g) = χ) : g = 1 := by
  have hw : χ.comp (infinityWildAutomorphism n ((g : BorelGroup n).left⁻¹)).toRingHom = χ := by
    apply RingHom.ext
    intro x
    have hx := RingHom.congr_fun he x
    change χ (g • x) = χ x at hx
    change χ (infinityWildAutomorphism n ((g : BorelGroup n).left⁻¹) x) = χ x
    simpa only [coordinateQ_wild_action] using hx
  have ha := infinityWildAutomorphism_no_fixed_character n _ χ hw
  have ha' : (g : BorelGroup n).left = 1 := inv_eq_one.mp ha
  apply Subtype.ext
  rw [coordinateQ_inl n g, ha', map_one]
  rfl

theorem coordinateQNormalization_kernel_inertia (n : ℕ) {B : Type*}
    [CommRing B] [Nontrivial B] (χ : infinityNormalization n →+* B) :
    (RingHom.ker χ).inertia (coordinateQSubgroup n) = ⊥ := by
  apply eq_bot_iff.mpr
  intro g hg
  change g = 1
  apply coordinateQNormalization_no_fixed_character n g χ
  apply RingHom.ext
  intro x
  have hx := hg x
  change χ (g • x - x) = 0 at hx
  change χ (g • x) = χ x
  exact sub_eq_zero.mp ((χ.map_sub (g • x) x).symm.trans hx)

theorem coordinateQNormalization_prime_inertia (n : ℕ)
    (P : Ideal (infinityNormalization n)) [P.IsPrime] :
    P.inertia (coordinateQSubgroup n) = ⊥ := by
  rw [← P.ker_algebraMap_residueField]
  exact coordinateQNormalization_kernel_inertia n _

end Ree.RationalEquationField
