/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeGaussianCompactCharacter
import Ladic.EllAdicHOnePullbackLaws
import Ladic.QuadraticASProperCoefficientHOneCubicNormZero

/-! Identity and composition on the compact Gaussian sheet follow from
functorial change of coefficients and the proved pullback laws on
integral étale H¹ of its smooth proper elliptic curve. -/
noncomputable section
namespace Ree.LaurentTower
open AlgebraicGeometry CategoryTheory Ladic Ladic.GaussianProper Katz.GaussChartSpecialization
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
variable {k : Type} [Field k] [CharP k 3] [IsAlgClosed k]
  (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : k)]
  (E : Type) [NormedField E] [NormedAlgebra ℚ_[ℓ] E] [FiniteDimensional ℚ_[ℓ] E]
  [Algebra ℤ_[ℓ] E] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] E]
local notation "P" => curve (K := k)
local notation "j" => affineInclusion (K := k)
local notation "p" => structureMap (K := k)

private theorem deck_over (s : Bool) (d : Multiplicative (ZMod 3)) :
    (reeGaussianCompactPair (k := k) s d).proper.hom ≫ p = p := by
  cases s
  · exact cubicDeck_structureMap d
  · change (reflection ≫ cubicDeck d) ≫ p = p
    rw [Category.assoc,cubicDeck_structureMap]
    unfold structureMap
    rw [← Category.assoc,reflection_projection]

private theorem baseChangePullback_id (v : E ⊗[ℤ_[ℓ]] (P).EllAdicCohomology ℓ 1) :
    (ellAdicCohomologyPullbackLinearMap (𝟙 P) ℓ 1).baseChange E v = v := by
  refine TensorProduct.induction_on v (by simp) ?_ (fun x y hx hy => by rw [map_add,hx,hy])
  intro a v
  rw [LinearMap.baseChange_tmul]
  exact congrArg (fun z => a ⊗ₜ[ℤ_[ℓ]] z) (ellAdicHOnePullback_id ℓ P v)

private theorem baseChangePullback_comp (f g : P ⟶ P) (v : E ⊗[ℤ_[ℓ]] (P).EllAdicCohomology ℓ 1) :
    (ellAdicCohomologyPullbackLinearMap (f ≫ g) ℓ 1).baseChange E v =
      (ellAdicCohomologyPullbackLinearMap f ℓ 1).baseChange E
        ((ellAdicCohomologyPullbackLinearMap g ℓ 1).baseChange E v) := by
  refine TensorProduct.induction_on v (by simp) ?_ (fun x y hx hy => by simp only [map_add,hx,hy])
  intro a v
  simp only [LinearMap.baseChange_tmul]
  exact congrArg (fun z => a ⊗ₜ[ℤ_[ℓ]] z) (ellAdicHOnePullback_comp ℓ f g v)

theorem gaussianDeckPullback_of_coefficients (rank : OnePoleArtinSchreierCompactHOne ℓ E)
    (compare : SmoothProperCompactCoefficientComparison ℓ E) : GaussianDeckPullbackLaws (k := k) E := by
  obtain ⟨t,nat⟩ := compare j p (gaussianOpen_compactRank (k := k) ℓ E rank).1
  constructor
  · intro x
    apply t.injective
    rw [nat _ (deck_over (k := k) false 1)]
    have id : (reeGaussianCompactPair (k := k) false 1).proper.hom = 𝟙 P := cubicDeck_one
    rw [id,baseChangePullback_id (k := k)]
  · intro r s t' a b c comp x
    apply t.injective
    rw [nat _ (deck_over (k := k) t' c),nat _ (deck_over (k := k) r a),nat _ (deck_over (k := k) s b), ← comp,baseChangePullback_comp (k := k)]

end Ree.LaurentTower
