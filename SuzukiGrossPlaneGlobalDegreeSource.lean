/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossPlaneQuotientDegreeSource
import SuzukiGrossPlaneCompletionSource

/-! Degree of the standard plane field over the explicit quotient field. -/
noncomputable section
namespace Suzuki.GrossPlane
open IntermediateField
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "k" => GeometricConstants
local notation "K₀" => RatFunc GeometricConstants
variable (n : ℕ)
local notation "K" => FieldModel n
local notation "Q" => quotientField n

private def xInclusion : K₀ →ₐ[k] K := AdjoinRoot.ofAlgHom k (equation n)

private theorem quotient_eval : xInclusion n (rationalQuotient n) = quotientCoordinate n := by
  simp [rationalQuotient,quotientNumerator,quotientDenominator,quotientCoordinate,
    dicksonNumerator,borelPolynomial,borelCoordinate,RatFunc.algebraMap_X,R,xInclusion]

theorem quotientField_eq_adjoin : Q = adjoin k {quotientCoordinate n} := by
  let x := quotientCoordinate n
  let a := RatFunc.algEquivOfTranscendental x (quotient_transcendental n)
  ext y
  change (∃ z, (a z : K) = y) ↔ y ∈ adjoin k {x}
  constructor
  · rintro ⟨z,rfl⟩
    exact (a z).property
  · intro hy
    exact ⟨a.symm ⟨y,hy⟩,congrArg Subtype.val (a.apply_symm_apply ⟨y,hy⟩)⟩

theorem quotient_degree : Module.finrank Q K = (q n ^ 2 + 1) * q n ^ 2 * (q n - 1) := by
  let S := adjoin k {rationalQuotient n}
  have hs : S.map (xInclusion n) = Q := by
    rw [quotientField_eq_adjoin,adjoin_map,Set.image_singleton,quotient_eval]
  let a := (S.equivMap (xInclusion n)).trans (IntermediateField.equivOfEq hs)
  have deg := Algebra.finrank_eq_of_equiv_equiv a.toRingEquiv (RingEquiv.refl K) (by
    ext x
    rfl : (algebraMap Q K).comp a.toRingEquiv.toRingHom =
      (RingEquiv.refl K).toRingHom.comp (algebraMap S K))
  rw [←deg,←Module.finrank_mul_finrank S K₀ K,rationalQuotient_degree,projection_degree]
  ring

end Suzuki.GrossPlane
