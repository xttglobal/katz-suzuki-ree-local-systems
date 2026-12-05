/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.DiscChartLift

/-! # Chart lifts of maps into the generic chart ring

The variant of `chartFactory` for a ring map `ψ : R₀ → T` directly into the
generic chart ring `T = K⟨w⟩ ⊗ A` (not through `A`), and its integral-algebra
form `gaussChartLift`: if `R` is integral over `O[X]` and `ψ ∘ algebraMap`
factors through `O⟨w⟩` by some `γ : O[X] → O⟨w⟩` (for example `X ↦` an element
of norm `≤ 1`), then `ψ` lifts through the generic map. Used for the charts that
land in the infinity chart of another component model. -/
noncomputable section
namespace Katz.ComponentModel
open Polynomial Ladic Katz.GaussChartSpecialization Suzuki Suzuki.ChartImage
open scoped TensorProduct
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

variable {L k : Type} [Field L] [Field k] [CharP L 2] [CharP k 2]
  {v : Valuation L NNReal} {c : k →+* L}
  {unit : ∀ x : k, x ≠ 0 → v (c x) = 1} {a : L} {r : Lˣ}
  {A : Type} [CommRing A] [Algebra L[X] A] (φ : W₂ k[X])
  (red : GaussSectionReduction v c unit) (chosen : ChartModelEquiv v c a r A (WittAlgebra φ))

local notation "O" => v.valuationSubring

theorem chartFactoryT {R₀ : Type} [CommRing R₀] (ψ : R₀ →+* finitePullback v a r A)
    (hint : ∀ x, ((algebraMap (unitGaussCompletion v) (finitePullback v a r A)).comp
      (integralGauss v).subtype).IsIntegralElem (ψ x)) :
    ∃ χ : R₀ →+* boundedConstantPullback v c unit (WittAlgebra φ),
      (canonicalChartModel v c a r A (WittAlgebra φ) unit red chosen).generic.comp χ = ψ := by
  haveI : CharP (integralGauss v) 2 := integralGauss_charP c unit
  letI : Algebra L[X] (unitGaussCompletion v) := (coordinate v a r).toAlgebra
  letI : Algebra k[X] (unitGaussCompletion v) :=
    ((polynomialUnitGaussEmbedding v).comp (Polynomial.mapRingHom c)).toAlgebra
  letI : Algebra k[X] (integralGauss v) := (integralGaussConstants v c unit).toAlgebra
  let inclusion : integralGauss v →ₐ[k[X]] unitGaussCompletion v :=
    { toRingHom := (integralGauss v).subtype
      commutes' := fun _ => rfl }
  let G := (Algebra.TensorProduct.map inclusion (AlgHom.id k[X] (WittAlgebra φ))).toRingHom
  have hG : IntegrallyClosedImage G :=
    tensorMap_integrallyClosed φ inclusion (integralGauss_integrallyClosed v)
  let m := canonicalChartModel v c a r A (WittAlgebra φ) unit red chosen
  have hgen : m.generic = chosen.symm.toRingHom.comp G := rfl
  have hmem : ∀ x, chosen (ψ x) ∈ G.range := by
    intro x
    apply hG.2
    have h1 := (hint x).map chosen.toRingEquiv.toRingHom
    have hc : chosen.toRingEquiv.toRingHom.comp
        ((algebraMap (unitGaussCompletion v) (finitePullback v a r A)).comp (integralGauss v).subtype) =
        G.comp (algebraMap (integralGauss v) (boundedConstantPullback v c unit (WittAlgebra φ))) := by
      apply RingHom.ext
      intro i
      change chosen (algebraMap _ _ (i : unitGaussCompletion v)) = G (i ⊗ₜ 1)
      rw [AlgEquiv.commutes]
      change _ = inclusion i ⊗ₜ AlgHom.id k[X] (WittAlgebra φ) 1
      rw [map_one, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
      rfl
    rw [hc] at h1
    exact RingHom.IsIntegralElem.of_comp h1
  let e := RingEquiv.ofBijective G.rangeRestrict ⟨fun x y h => hG.1 (congrArg Subtype.val h),
    G.rangeRestrict_surjective⟩
  let χ : R₀ →+* boundedConstantPullback v c unit (WittAlgebra φ) :=
    e.symm.toRingHom.comp ((chosen.toRingEquiv.toRingHom.comp ψ).codRestrict G.range hmem)
  refine ⟨χ, RingHom.ext fun x => ?_⟩
  have hχ : G (χ x) = chosen (ψ x) := by
    have := congrArg Subtype.val (e.apply_symm_apply ⟨chosen (ψ x), hmem x⟩)
    exact this
  change m.generic (χ x) = ψ x
  rw [hgen, RingHom.comp_apply, hχ]
  exact chosen.symm_apply_apply _

/-- **Chart lift into the generic chart ring.** -/
theorem gaussChartLift {R : Type} [CommRing R] [Algebra O[X] R] [Algebra.IsIntegral O[X] R]
    (ψ : R →+* finitePullback v a r A) (γ : O[X] →+* integralGauss v)
    (hψ : ψ.comp (algebraMap O[X] R) =
      ((algebraMap (unitGaussCompletion v) (finitePullback v a r A)).comp
        (integralGauss v).subtype).comp γ) :
    ∃ χ : R →+* boundedConstantPullback v c unit (WittAlgebra φ),
      (canonicalChartModel v c a r A (WittAlgebra φ) unit red chosen).generic.comp χ = ψ := by
  apply chartFactoryT φ red chosen ψ
  intro x
  have hx : (algebraMap O[X] R).IsIntegralElem x := Algebra.IsIntegral.isIntegral x
  have h1 := hx.map ψ
  rw [hψ] at h1
  exact RingHom.IsIntegralElem.of_comp h1

end Katz.ComponentModel

#print axioms Katz.ComponentModel.gaussChartLift
