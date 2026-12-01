/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.GrossWildAffineCoordinates

/-! A nonidentity Borel element can fix an algebra-valued point of the
complementary normalization chart only over its zero parameter. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CoordinateChange

def infinityBorelAutomorphism (n : ℕ) (g : CoordinateBorelGroup n) :
    infinityNormalization n ≃ₐ[infinityBase n] infinityNormalization n :=
  infinityIntegralAutomorphism n ((borelGaloisEquiv n g)⁻¹)

def infinityParameter (n : ℕ) : infinityNormalization n :=
  algebraMap (infinityBase n) (infinityNormalization n) (infinityCoordinate n)

theorem infinityParameter_eq (n : ℕ) :
    infinityParameter n = (infinityR n ^ q n - infinityR n) ^ (q n - 1) := by
  apply Subtype.val_injective
  change algebraMap (Base n) (embeddedField n) (infinityCoordinate n : Base n) =
    ((coordinates n).R ^ q n - (coordinates n).R) ^ (q n - 1)
  rw [infinityCoordinate_coe, ← quotient_equation]
  exact congrArg (fun z => z ^ (q n - 1)) (equations n).1.symm

theorem infinityBorelAutomorphism_R (n : ℕ) (g : CoordinateBorelGroup n) :
    infinityBorelAutomorphism n g (infinityR n) =
      infinityFiniteConstants n g.right.val * infinityR n + infinityFiniteConstants n g.left.A := by
  apply Subtype.val_injective
  apply (embeddedField n).val.injective
  change (embeddedField n).val ((borelGaloisEquiv n g)⁻¹ (coordinates n).R) =
    (embeddedField n).val ((infinityFiniteConstants n g.right.val : embeddedField n) *
      (infinityR n : embeddedField n) + (infinityFiniteConstants n g.left.A : embeddedField n))
  have hc (b : ReeField n) : (embeddedField n).val
      (infinityFiniteConstants n b : embeddedField n) = LaurentTower.constantEmbedding n b :=
    infinityFiniteConstants_laurent n b
  have he := congrArg Coordinates.R (borel_coordinates n g⁻¹)
  rw [inv_inv] at he
  simpa only [map_inv, mapCoordinates, CoordinateBorelGroup.action, wild, tame,
    map_add, map_mul, hc, infinityR, coordinates, IntermediateField.val_mk,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, RingEquiv.toRingHom_eq_coe,
    AlgEquiv.toRingEquiv_toRingHom, RingHom.coe_coe, RingEquiv.coe_toRingHom,
    AlgEquiv.coe_ringEquiv] using he

theorem infinityBorel_fixed_character_parameter_zero (n : ℕ) (g : CoordinateBorelGroup n)
    (hg : g ≠ 1) {K : Type*} [Field K] (χ : infinityNormalization n →+* K)
    (he : χ.comp (infinityBorelAutomorphism n g).toRingHom = χ) :
    χ (infinityParameter n) = 0 := by
  by_cases hr : g.right = 1
  · have hgw : g = (SemidirectProduct.inl g.left : CoordinateBorelGroup n) := by
      apply SemidirectProduct.ext
      · rfl
      · exact hr
    have hleft : g.left = 1 := infinityWildAutomorphism_no_fixed_character n g.left χ (by
      rw [hgw] at he
      exact he)
    exact False.elim (hg (by rw [hgw, hleft, map_one]))
  · let c := χ.comp (infinityFiniteConstants n)
    have ht : (g.right.val : ReeField n) ≠ 1 := fun h => hr (Units.ext h)
    have hd : 1 - c g.right.val ≠ 0 := by
      intro h
      exact ht (c.injective ((sub_eq_zero.mp h).symm.trans (map_one c).symm))
    have hR := DFunLike.congr_fun he (infinityR n)
    change χ (infinityBorelAutomorphism n g (infinityR n)) = χ (infinityR n) at hR
    rw [infinityBorelAutomorphism_R, χ.map_add, χ.map_mul] at hR
    change c g.right.val * χ (infinityR n) + c g.left.A = χ (infinityR n) at hR
    have hmul : χ (infinityR n) * (1 - c g.right.val) = c g.left.A := by
      linear_combination -hR
    have hv : χ (infinityR n) = c (g.left.A / (1 - g.right.val)) := by
      rw [map_div₀, map_sub, map_one]
      exact (eq_div_iff hd).mpr hmul
    have hp (b : ReeField n) : b ^ q n = b := by
      rw [← reeField_card, Nat.card_eq_fintype_card]
      exact FiniteField.pow_card b
    rw [infinityParameter_eq, χ.map_pow, χ.map_sub, χ.map_pow, hv, ← c.map_pow, hp,
      sub_self, zero_pow (Nat.sub_pos_of_lt (q_gt_one n)).ne']

end Ree.RationalEquationField
