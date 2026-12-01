/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalInfinityNormalization

/-! Regular tower coordinates on the normalization over k[t⁻¹]. The wild
Galois action is triangular on these regular functions. This is the
affine calculation needed to exclude additional wild inertia. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CoordinateChange Polynomial

private theorem integral_of_lang {B L : Type*} [CommRing B] [Nontrivial B]
    [CommRing L] [Algebra B L] {m : ℕ} (hm : 1 < m) {x : L}
    (hx : IsIntegral B (x ^ m - x)) : IsIntegral B x := by
  have hd : (X : B[X]).natDegree < (X ^ m : B[X]).natDegree := by
    simpa only [natDegree_X, natDegree_X_pow] using hm
  apply IsIntegral.of_aeval_monic (p := (X : B[X]) ^ m - X)
  · apply monic_X_pow_sub
    rw [degree_X]
    exact_mod_cast hm
  · rw [natDegree_sub_eq_left_of_natDegree_lt hd, natDegree_X_pow]
    omega
  · simpa only [map_sub, map_pow, aeval_X] using hx

theorem infinityCoordinates_integral (n : ℕ) :
    IsIntegral (infinityBase n) (coordinates n).R ∧
    IsIntegral (infinityBase n) (coordinates n).U ∧
    IsIntegral (infinityBase n) (coordinates n).V := by
  have hS : IsIntegral (infinityBase n) (pole n) :=
    IsIntegral.of_pow (Nat.sub_pos_of_lt (q_gt_one n)) (by
      rw [quotient_equation]
      have he : algebraMap (infinityBase n) (embeddedField n) (infinityCoordinate n) =
          algebraMap (Base n) (embeddedField n) (quotient n) :=
        by
          change algebraMap (Base n) (embeddedField n) (infinityCoordinate n : Base n) = _
          exact congrArg (algebraMap (Base n) (embeddedField n)) (infinityCoordinate_coe n)
      rw [← he]
      exact isIntegral_algebraMap)
  have hR : IsIntegral (infinityBase n) (coordinates n).R :=
    integral_of_lang (q_gt_one n) (by
      change IsIntegral (infinityBase n) (lang n (coordinates n).R)
      rw [(equations n).1]
      exact hS)
  refine ⟨hR, integral_of_lang (q_gt_one n) ?_, integral_of_lang (q_gt_one n) ?_⟩
  · change IsIntegral (infinityBase n) (lang n (coordinates n).U)
    rw [(equations n).2.1]
    exact (hR.pow _).mul hS
  · change IsIntegral (infinityBase n) (lang n (coordinates n).V)
    rw [(equations n).2.2]
    exact (hR.pow _).mul hS

def infinityR (n : ℕ) : infinityNormalization n :=
  ⟨(coordinates n).R, (infinityCoordinates_integral n).1⟩
def infinityU (n : ℕ) : infinityNormalization n :=
  ⟨(coordinates n).U, (infinityCoordinates_integral n).2.1⟩
def infinityV (n : ℕ) : infinityNormalization n :=
  ⟨(coordinates n).V, (infinityCoordinates_integral n).2.2⟩

def infinityFiniteConstants (n : ℕ) : ReeField n →+* infinityNormalization n :=
  (algebraMap (infinityBase n) (infinityNormalization n)).comp
    ((algebraMap (LaurentTower.Constants n) (infinityBase n)).comp
      (algebraMap (ReeField n) (LaurentTower.Constants n)))

theorem infinityFiniteConstants_laurent (n : ℕ) (a : ReeField n) :
    ((infinityFiniteConstants n a : embeddedField n) : LaurentTower.Extension n) =
      LaurentTower.constantEmbedding n a := by
  change algebraMap (Base n) (LaurentTower.Extension n)
    (algebraMap (LaurentTower.Constants n) (Base n)
      (algebraMap (ReeField n) (LaurentTower.Constants n) a)) = _
  rw [IsScalarTower.algebraMap_apply (Base n) (LaurentTower.Base n) (LaurentTower.Extension n)]
  change algebraMap (LaurentTower.Base n) (LaurentTower.Extension n)
    (algebraMap (Base n) (LaurentTower.Base n)
      (algebraMap (LaurentTower.Constants n) (Base n)
        (algebraMap (ReeField n) (LaurentTower.Constants n) a))) =
    algebraMap (LaurentTower.Base n) (LaurentTower.Extension n) _
  apply congrArg (algebraMap (LaurentTower.Base n) (LaurentTower.Extension n))
  change algebraMap (Base n) (LaurentTower.Base n)
    (algebraMap (PolynomialBase n) (Base n) (Polynomial.C _)) = _
  rw [← IsScalarTower.algebraMap_apply (PolynomialBase n) (Base n) (LaurentTower.Base n)]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  rw [Polynomial.algebraMap_hahnSeries_apply]
  change ((Polynomial.C (algebraMap (ReeField n) (LaurentTower.Constants n) a) :
      PowerSeries (LaurentTower.Constants n)) : LaurentTower.Base n) = _
  simpa only [Polynomial.coe_C, LaurentTower.finiteConstants, RingHom.comp_apply] using
    (PowerSeries.coe_C (algebraMap (ReeField n) (LaurentTower.Constants n) a))

def infinityIntegralAutomorphism (n : ℕ)
    (τ : embeddedField n ≃ₐ[Base n] embeddedField n) :
    infinityNormalization n ≃ₐ[infinityBase n] infinityNormalization n :=
  let e : embeddedField n ≃ₐ[infinityBase n] embeddedField n :=
    { τ.toRingEquiv with
      commutes' := fun x => τ.commutes (x : Base n) }
  e.mapIntegralClosure

def infinityWildAutomorphism (n : ℕ) (a : ThreeGroup n (ReeField n)) :
    infinityNormalization n ≃ₐ[infinityBase n] infinityNormalization n :=
  infinityIntegralAutomorphism n ((borelGaloisEquiv n (SemidirectProduct.inl a : CoordinateBorelGroup n))⁻¹)

theorem infinityWildAutomorphism_R (n : ℕ) (a : ThreeGroup n (ReeField n)) :
    infinityWildAutomorphism n a (infinityR n) = infinityR n + infinityFiniteConstants n a.A := by
  apply Subtype.val_injective
  apply (embeddedField n).val.injective
  change (embeddedField n).val (((borelGaloisEquiv n
    (SemidirectProduct.inl a : CoordinateBorelGroup n))⁻¹) (coordinates n).R) =
      (embeddedField n).val ((infinityR n : embeddedField n) + (infinityFiniteConstants n a.A : embeddedField n))
  have hc (b : ReeField n) : (embeddedField n).val
      (infinityFiniteConstants n b : embeddedField n) = LaurentTower.constantEmbedding n b :=
    infinityFiniteConstants_laurent n b
  have he := congrArg Coordinates.R (borel_coordinates n ((SemidirectProduct.inl a : CoordinateBorelGroup n)⁻¹))
  rw [inv_inv] at he
  simpa only [map_inv, mapCoordinates, CoordinateBorelGroup.action,
    CoordinateChange.wild, CoordinateChange.tame, SemidirectProduct.left_inl,
    SemidirectProduct.right_inl, Units.val_one, map_one, one_mul, map_add,
    hc, infinityR, infinityU, infinityV, coordinates, IntermediateField.val_mk, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    RingEquiv.toRingHom_eq_coe, AlgEquiv.toRingEquiv_toRingHom, RingHom.coe_coe,
    RingEquiv.coe_toRingHom, AlgEquiv.coe_ringEquiv] using he

theorem infinityWildAutomorphism_U (n : ℕ) (a : ThreeGroup n (ReeField n)) :
    infinityWildAutomorphism n a (infinityU n) = infinityU n +
      infinityFiniteConstants n a.A ^ h n * infinityR n + infinityFiniteConstants n a.B := by
  apply Subtype.val_injective
  apply (embeddedField n).val.injective
  change (embeddedField n).val (((borelGaloisEquiv n
    (SemidirectProduct.inl a : CoordinateBorelGroup n))⁻¹) (coordinates n).U) =
      (embeddedField n).val ((infinityU n : embeddedField n) + (infinityFiniteConstants n a.A : embeddedField n) ^ h n * (infinityR n : embeddedField n) + (infinityFiniteConstants n a.B : embeddedField n))
  have hc (b : ReeField n) : (embeddedField n).val
      (infinityFiniteConstants n b : embeddedField n) = LaurentTower.constantEmbedding n b :=
    infinityFiniteConstants_laurent n b
  have he := congrArg Coordinates.U (borel_coordinates n ((SemidirectProduct.inl a : CoordinateBorelGroup n)⁻¹))
  rw [inv_inv] at he
  simpa only [map_inv, mapCoordinates, CoordinateBorelGroup.action,
    CoordinateChange.wild, CoordinateChange.tame, SemidirectProduct.left_inl,
    SemidirectProduct.right_inl, Units.val_one, map_one, one_mul, one_pow,
    map_add, map_mul, map_pow, hc, infinityR, infinityU, infinityV, coordinates, IntermediateField.val_mk, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    RingEquiv.toRingHom_eq_coe, AlgEquiv.toRingEquiv_toRingHom, RingHom.coe_coe,
    RingEquiv.coe_toRingHom, AlgEquiv.coe_ringEquiv] using he

theorem infinityWildAutomorphism_V (n : ℕ) (a : ThreeGroup n (ReeField n)) :
    infinityWildAutomorphism n a (infinityV n) = infinityV n +
      (2 * infinityFiniteConstants n a.A ^ h n) * infinityU n +
      infinityFiniteConstants n a.A ^ (2 * h n) * infinityR n + infinityFiniteConstants n a.C := by
  apply Subtype.val_injective
  apply (embeddedField n).val.injective
  change (embeddedField n).val (((borelGaloisEquiv n
    (SemidirectProduct.inl a : CoordinateBorelGroup n))⁻¹) (coordinates n).V) =
      (embeddedField n).val ((infinityV n : embeddedField n) + (2 * (infinityFiniteConstants n a.A : embeddedField n) ^ h n) * (infinityU n : embeddedField n) + (infinityFiniteConstants n a.A : embeddedField n) ^ (2 * h n) * (infinityR n : embeddedField n) + (infinityFiniteConstants n a.C : embeddedField n))
  have hc (b : ReeField n) : (embeddedField n).val
      (infinityFiniteConstants n b : embeddedField n) = LaurentTower.constantEmbedding n b :=
    infinityFiniteConstants_laurent n b
  have he := congrArg Coordinates.V (borel_coordinates n ((SemidirectProduct.inl a : CoordinateBorelGroup n)⁻¹))
  rw [inv_inv] at he
  simpa only [map_inv, mapCoordinates, CoordinateBorelGroup.action,
    CoordinateChange.wild, CoordinateChange.tame, SemidirectProduct.left_inl,
    SemidirectProduct.right_inl, Units.val_one, map_one, one_mul, one_pow,
    map_add, map_mul, map_pow, map_ofNat, hc, infinityR, infinityU, infinityV, coordinates, IntermediateField.val_mk, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    RingEquiv.toRingHom_eq_coe, AlgEquiv.toRingEquiv_toRingHom, RingHom.coe_coe,
    RingEquiv.coe_toRingHom, AlgEquiv.coe_ringEquiv] using he

/-- Every nonidentity wild element acts freely on all algebra-valued
points of this normalization chart, including nonreduced test algebras. -/
theorem infinityWildAutomorphism_no_fixed_character (n : ℕ)
    (a : ThreeGroup n (ReeField n)) {B : Type*} [CommRing B] [Nontrivial B]
    (χ : infinityNormalization n →+* B)
    (he : χ.comp (infinityWildAutomorphism n a).toRingHom = χ) : a = 1 := by
  have hR := DFunLike.congr_fun he (infinityR n)
  have hU := DFunLike.congr_fun he (infinityU n)
  have hV := DFunLike.congr_fun he (infinityV n)
  change χ (infinityWildAutomorphism n a (infinityR n)) = χ (infinityR n) at hR
  rw [infinityWildAutomorphism_R, χ.map_add] at hR
  have hA : a.A = 0 := (χ.comp (infinityFiniteConstants n)).injective
    ((add_left_cancel (hR.trans (add_zero _).symm)).trans (map_zero _).symm)
  change χ (infinityWildAutomorphism n a (infinityU n)) = χ (infinityU n) at hU
  simp only [infinityWildAutomorphism_U, hA, map_zero, zero_pow (h_pos n).ne', zero_mul, add_zero,
    χ.map_add] at hU
  have hB : a.B = 0 := (χ.comp (infinityFiniteConstants n)).injective
    ((add_left_cancel (hU.trans (add_zero _).symm)).trans (map_zero _).symm)
  change χ (infinityWildAutomorphism n a (infinityV n)) = χ (infinityV n) at hV
  simp only [infinityWildAutomorphism_V, hA, map_zero, zero_pow (h_pos n).ne',
    zero_pow (Nat.mul_ne_zero (by decide : (2 : ℕ) ≠ 0) (h_pos n).ne'), zero_mul, mul_zero, add_zero, χ.map_add] at hV
  have hC : a.C = 0 := (χ.comp (infinityFiniteConstants n)).injective
    ((add_left_cancel (hV.trans (add_zero _).symm)).trans (map_zero _).symm)
  ext <;> assumption

end Ree.RationalEquationField
