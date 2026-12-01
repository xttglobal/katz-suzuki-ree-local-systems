/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.QuadraticInfinityDeckCoordinates

/-! The infinity local ring embeds in the generic field. The fractional
coordinate formulas of the cyclic generator have local-ring values.
-/

namespace Suzuki

open IsLocalRing

variable {K : Type*} [Field K]

attribute [local instance] quadraticASGenericField

noncomputable def quadraticInfinityLocalEmbedding (n : ℕ) :
    QuadraticInfinityLocalRing K n →ₐ[K] QuadraticASGeneric K n :=
  (quadraticInfinityLocalFractionEquiv n).toAlgHom.comp
    (IsScalarTower.toAlgHom K (QuadraticInfinityLocalRing K n) (FractionRing (QuadraticInfinityLocalRing K n)))

theorem quadraticInfinityLocalEmbedding_injective (n : ℕ) :
    Function.Injective (quadraticInfinityLocalEmbedding (K := K) n) :=
  (quadraticInfinityLocalFractionEquiv n).injective.comp (IsFractionRing.injective _ _)

theorem quadraticInfinityLocalEmbedding_base (n : ℕ) (x : QuadraticInfinityAlgebra K n) :
    quadraticInfinityLocalEmbedding n (algebraMap _ (QuadraticInfinityLocalRing K n) x) =
      quadraticInfinityGenericMap n x :=
  quadraticInfinityLocalFractionEquiv_base n x

theorem quadraticInfinityLocalEmbedding_Z (n : ℕ) :
    quadraticInfinityLocalEmbedding (K := K) n (quadraticInfinityLocalZ n) = quadraticASInfinityZ n :=
  quadraticInfinityLocalFractionEquiv_Z n

theorem quadraticInfinityLocalEmbedding_W (n : ℕ) :
    quadraticInfinityLocalEmbedding (K := K) n (quadraticInfinityLocalW n) = quadraticASInfinityW n :=
  quadraticInfinityLocalFractionEquiv_W n

noncomputable def quadraticInfinityLocalReduction (n : ℕ) : QuadraticInfinityLocalRing K n →+* K :=
  (quadraticInfinityLocalResidueEquiv n).toRingHom.comp (residue (QuadraticInfinityLocalRing K n))

theorem quadraticInfinityLocalReduction_base (n : ℕ) (x : QuadraticInfinityAlgebra K n) :
    quadraticInfinityLocalReduction n (algebraMap _ (QuadraticInfinityLocalRing K n) x) =
      quadraticInfinityOrigin n x :=
  quadraticInfinityLocalResidueEquiv_mk n x

theorem quadraticInfinityLocalReduction_Z (n : ℕ) :
    quadraticInfinityLocalReduction (K := K) n (quadraticInfinityLocalZ n) = 0 :=
  (quadraticInfinityLocalReduction_base n _).trans (quadraticInfinityOrigin_Z (K := K) n)

theorem quadraticInfinityLocalReduction_W (n : ℕ) :
    quadraticInfinityLocalReduction (K := K) n (quadraticInfinityLocalW n) = 0 :=
  (quadraticInfinityLocalReduction_base n _).trans (quadraticInfinityOrigin_W (K := K) n)

theorem quadraticInfinityLocalReduction_const (n : ℕ) (c : K) :
    quadraticInfinityLocalReduction n (algebraMap K (QuadraticInfinityLocalRing K n) c) = c := by
  rw [IsScalarTower.algebraMap_eq K (QuadraticInfinityAlgebra K n) (QuadraticInfinityLocalRing K n),
    RingHom.comp_apply, quadraticInfinityLocalReduction_base, AlgHom.commutes]
  rfl

noncomputable def quadraticInfinityLocalReductionAlgHom (n : ℕ) :
    QuadraticInfinityLocalRing K n →ₐ[K] K where
  __ := quadraticInfinityLocalReduction n
  commutes' := quadraticInfinityLocalReduction_const n

theorem quadraticInfinityLocal_isUnit_iff (n : ℕ) (x : QuadraticInfinityLocalRing K n) :
    IsUnit x ↔ quadraticInfinityLocalReduction n x ≠ 0 := by
  change IsUnit x ↔ quadraticInfinityLocalResidueEquiv n (residue (QuadraticInfinityLocalRing K n) x) ≠ 0
  rw [map_ne_zero, residue_ne_zero_iff_isUnit]

theorem quadraticInfinityLocal_one_add_Z_isUnit (n : ℕ) :
    IsUnit (1 + quadraticInfinityLocalZ (K := K) n) := by
  rw [quadraticInfinityLocal_isUnit_iff, map_add, map_one, quadraticInfinityLocalReduction_Z, add_zero]
  exact one_ne_zero

theorem map_ring_inverse_to_field {A : Type*} [CommRing A] (f : A →+* K) (x : A) (hx : IsUnit x) :
    f (Ring.inverse x) = (f x)⁻¹ := by
  apply mul_left_cancel₀ (hx.map f).ne_zero
  rw [← map_mul, Ring.mul_inverse_cancel x hx, map_one, mul_inv_cancel₀ (hx.map f).ne_zero]

noncomputable def quadraticInfinityLocalShiftZ (n : ℕ) : QuadraticInfinityLocalRing K n :=
  quadraticInfinityLocalZ n * Ring.inverse (1 + quadraticInfinityLocalZ n)

noncomputable def quadraticInfinityLocalShiftW (n : ℕ) : QuadraticInfinityLocalRing K n :=
  (quadraticInfinityLocalW n + quadraticInfinityLocalZ n) *
    Ring.inverse (1 + quadraticInfinityLocalZ n) ^ (h n + 1)

theorem quadraticInfinityLocalReduction_shiftZ (n : ℕ) :
    quadraticInfinityLocalReduction (K := K) n (quadraticInfinityLocalShiftZ n) = 0 := by
  rw [quadraticInfinityLocalShiftZ, map_mul, quadraticInfinityLocalReduction_Z, zero_mul]

theorem quadraticInfinityLocalReduction_shiftW (n : ℕ) :
    quadraticInfinityLocalReduction (K := K) n (quadraticInfinityLocalShiftW n) = 0 := by
  rw [quadraticInfinityLocalShiftW, map_mul, map_add, quadraticInfinityLocalReduction_Z,
    quadraticInfinityLocalReduction_W, zero_add, zero_mul]

variable [CharP K 2]

instance quadraticInfinityLocal_charP (n : ℕ) : CharP (QuadraticInfinityLocalRing K n) 2 :=
  charP_of_injective_algebraMap (FaithfulSMul.algebraMap_injective K (QuadraticInfinityLocalRing K n)) 2

theorem quadraticInfinityLocalEmbedding_shiftZ (n : ℕ) (a : K) (ha : a ≠ 0) :
    quadraticInfinityLocalEmbedding n (quadraticInfinityLocalShiftZ n) =
      quadraticASGenericDeckGenerator n a ha (quadraticASInfinityZ n) := by
  rw [quadraticInfinityLocalShiftZ, map_mul]
  rw [show quadraticInfinityLocalEmbedding n (Ring.inverse (1 + quadraticInfinityLocalZ n)) =
      (quadraticInfinityLocalEmbedding n (1 + quadraticInfinityLocalZ n))⁻¹ from
    map_ring_inverse_to_field (quadraticInfinityLocalEmbedding n).toRingHom _
      (quadraticInfinityLocal_one_add_Z_isUnit n)]
  rw [map_add, map_one, quadraticInfinityLocalEmbedding_Z, quadraticASGenericDeckGenerator_Z, div_eq_mul_inv]

theorem quadraticInfinityLocalEmbedding_shiftW (n : ℕ) (a : K) (ha : a ≠ 0) :
    quadraticInfinityLocalEmbedding n (quadraticInfinityLocalShiftW n) =
      quadraticASGenericDeckGenerator n a ha (quadraticASInfinityW n) := by
  rw [quadraticInfinityLocalShiftW, map_mul, map_add, map_pow]
  rw [show quadraticInfinityLocalEmbedding n (Ring.inverse (1 + quadraticInfinityLocalZ n)) =
      (quadraticInfinityLocalEmbedding n (1 + quadraticInfinityLocalZ n))⁻¹ from
    map_ring_inverse_to_field (quadraticInfinityLocalEmbedding n).toRingHom _
      (quadraticInfinityLocal_one_add_Z_isUnit n)]
  rw [map_add, map_one, quadraticInfinityLocalEmbedding_Z, quadraticInfinityLocalEmbedding_W,
    quadraticASGenericDeckGenerator_W, div_eq_mul_inv, inv_pow]

end Suzuki
