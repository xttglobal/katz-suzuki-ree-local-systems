/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeCompactCoproductCoordinates
import Ladic.QuadraticASProperCoefficientHOneReflection

/-! The reflection on the one-puncture compact Gaussian cohomology. Use
localization and the functorial change from integral to field coefficients on
its smooth proper completion. -/
noncomputable section
namespace Ree.LaurentTower
open AlgebraicGeometry CategoryTheory Ladic Ladic.GaussianProper Katz.GaussChartSpecialization
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

def SmoothProperCompactCoefficientComparison (ℓ : ℕ) [Fact ℓ.Prime]
    (E : Type) [NormedField E] [NormedAlgebra ℚ_[ℓ] E] [FiniteDimensional ℚ_[ℓ] E]
    [Algebra ℤ_[ℓ] E] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] E] : Prop :=
  ∀ {k : Type} [Field k] [IsAlgClosed k] [NeZero (ℓ : k)] {U P : Scheme}
    (j : U ⟶ P) [IsOpenImmersion j] (p : P ⟶ Spec (.of k)) [IsProper p] [Smooth p],
    Function.Bijective (compactToProperHOne E j) →
    ∃ t : CompactHOne E j ≃ₗ[E] (E ⊗[ℤ_[ℓ]] P.EllAdicCohomology ℓ 1),
      ∀ a : CompactPairAut j, a.proper.hom ≫ p = p →
      ∀ x, t (compactHOneAction E a x) =
        (ellAdicCohomologyPullbackLinearMap a.proper.hom ℓ 1).baseChange E (t x)

variable {k : Type} [Field k] [CharP k 3] [IsAlgClosed k]
  (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : k)]
  (E : Type) [NormedField E] [NormedAlgebra ℚ_[ℓ] E] [FiniteDimensional ℚ_[ℓ] E]
  [Algebra ℤ_[ℓ] E] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] E]
local notation "j" => affineInclusion (K := k)

theorem gaussianIntegralReflection (hunit : IsUnit (ℓ : k))
    (x : E ⊗[ℤ_[ℓ]] (curve (K := k)).EllAdicCohomology ℓ 1) :
    (ellAdicCohomologyPullbackLinearMap (reflection (K := k)) ℓ 1).baseChange E x = -x := by
  refine TensorProduct.induction_on x ?_ ?_ ?_
  · simp only [map_zero, neg_zero]
  · intro a v
    rw [LinearMap.baseChange_tmul]
    change a ⊗ₜ[ℤ_[ℓ]] ellAdicCohomologyPullback (reflection (K := k)) ℓ 1 v = -(a ⊗ₜ[ℤ_[ℓ]] v)
    rw [coefficientHOne_reflection_neg ℓ hunit, TensorProduct.tmul_neg]
  · intro x y hx hy
    rw [map_add, hx, hy, neg_add]

theorem gaussianCompactReflection
    (rank : OnePoleArtinSchreierCompactHOne ℓ E)
    (compare : SmoothProperCompactCoefficientComparison ℓ E)
    (x : CompactHOne E j) :
    compactHOneAction E (reeGaussianCompactPair true 1) x = -x := by
  let a : CompactPairAut j := reeGaussianCompactPair true 1
  have ar : a.proper.hom = reflection (K := k) := by
    change reflection ≫ cubicDeck (1 : Multiplicative (ZMod 3)) = _
    rw [cubicDeck_one, Category.comp_id]
  have baseFixed : a.proper.hom ≫ structureMap = structureMap := by
    rw [ar]
    unfold structureMap
    rw [← Category.assoc, reflection_projection]
  obtain ⟨t, natural⟩ := compare j structureMap (gaussianOpen_compactRank (k := k) ℓ E rank).1
  apply t.injective
  change t (compactHOneAction E a x) = t (-x)
  rw [natural a baseFixed, ar, map_neg]
  exact gaussianIntegralReflection ℓ E (isUnit_iff_ne_zero.mpr (NeZero.ne (ℓ : k))) _

end Ree.LaurentTower
