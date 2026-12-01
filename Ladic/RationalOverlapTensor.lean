/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.RationalChartOverlap
public import Mathlib.RingTheory.TensorProduct.Basic

@[expose] public noncomputable section

namespace Ladic.RationalChartOverlap

variable (k : Type*) [Field k]

def polynomialToOverlap : Polynomial k →ₐ[k] overlap k :=
  IsScalarTower.toAlgHom k (Polynomial k) (overlap k)

def inverseToOverlap : inverseRing k →ₐ[k] overlap k where
  toRingHom := algebraMap (inverseRing k) (overlap k)
  commutes' _ := Subtype.ext rfl

theorem constants_compatible :
    (algebraMap (Polynomial k) (overlap k)).comp (algebraMap k (Polynomial k)) =
      (algebraMap (inverseRing k) (overlap k)).comp (algebraMap k (inverseRing k)) := by
  apply RingHom.ext
  intro r
  exact Subtype.ext rfl

open scoped TensorProduct in
def tensorToOverlap : Polynomial k ⊗[k] inverseRing k →ₐ[k] overlap k :=
  Algebra.TensorProduct.lift (polynomialToOverlap k) (inverseToOverlap k)
    (fun _ _ => Commute.all _ _)

open scoped TensorProduct in
theorem tensorToOverlap_surjective : Function.Surjective (tensorToOverlap k) := by
  let F := ((overlap k).val.restrictScalars k).comp (tensorToOverlap k)
  have h : Algebra.adjoin k ({RatFunc.X, RatFunc.X⁻¹} : Set (RatFunc k)) ≤ F.range := by
    apply Algebra.adjoin_le
    intro x hx
    rcases hx with rfl | hx
    · refine ⟨Polynomial.X ⊗ₜ[k] (1 : inverseRing k), ?_⟩
      change ((tensorToOverlap k) (Polynomial.X ⊗ₜ[k] (1 : inverseRing k)) : RatFunc k) = _
      rw [tensorToOverlap, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
      exact RatFunc.algebraMap_X (K := k)
    · have hx' : x = (RatFunc.X : RatFunc k)⁻¹ := Set.mem_singleton_iff.mp hx
      subst x
      refine ⟨(1 : Polynomial k) ⊗ₜ[k] inverseCoordinate k, ?_⟩
      change ((tensorToOverlap k) ((1 : Polynomial k) ⊗ₜ[k] inverseCoordinate k) : RatFunc k) = _
      rw [tensorToOverlap, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
      exact inverseCoordinate_coe k
  intro z
  have hz : (z : RatFunc k) ∈ Algebra.adjoin k ({RatFunc.X, RatFunc.X⁻¹} : Set (RatFunc k)) := by
    rw [← overlap_generated k]
    exact z.property
  obtain ⟨w, hw⟩ := h hz
  exact ⟨w, Subtype.ext hw⟩

end Ladic.RationalChartOverlap
