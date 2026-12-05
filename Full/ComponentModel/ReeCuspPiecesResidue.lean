/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.ReeChartFactory

/-! # Residue constants of a canonical chart model

Let `e : κ(O) ≃ k` be a residue identification compatible with the constant section
`c : k → L` (`residue (c x) = e⁻¹ x`). Then the Gauss section reduction sends the constant
`o ∈ O` to `C (e (residue o))` (`gaussReduce_coefficient`), and for every canonical chart model

  `q ∘ boundedConstant = ((k[X] → D) ∘ C ∘ e) ∘ residue`   (`canonical_reduce_boundedConstant`),

i.e. the hypothesis `hκ` of the chart maps holds for `κ = (k[X] → D) ∘ C ∘ e`.
-/
noncomputable section
namespace Katz.ComponentModel
open Polynomial Ladic Katz.GaussChartSpecialization
set_option autoImplicit false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

variable {L k : Type} [Field L] [Field k] {v : Valuation L NNReal} {c : k →+* L}
    {unit : ∀ x : k, x ≠ 0 → v (c x) = 1}

theorem gaussReduce_coefficient (red : GaussSectionReduction v c unit)
    (e : IsLocalRing.ResidueField v.valuationSubring ≃+* k)
    (he : ∀ x : k, ∃ hx : c x ∈ v.valuationSubring,
      IsLocalRing.residue v.valuationSubring ⟨c x, hx⟩ = e.symm x)
    (o : v.valuationSubring) :
    red.reduce (integralGaussCoefficient v o) = C (e (IsLocalRing.residue v.valuationSubring o)) := by
  set x := e (IsLocalRing.residue v.valuationSubring o)
  obtain ⟨hx, hres⟩ := he x
  have hm : (o - ⟨c x, hx⟩ : v.valuationSubring) ∈ IsLocalRing.maximalIdeal v.valuationSubring := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, hres]
    simp [x]
  have hv : v ((o : L) - c x) < 1 := by
    have h1 := (ValuationSubring.valuation_lt_one_iff v.valuationSubring _).mp hm
    have h2 := (Valuation.isEquiv_valuation_valuationSubring v).lt_one_iff_lt_one.mpr h1
    exact h2
  have hdiff : integralGaussCoefficient v o - integralGaussConstants v c unit (C x) ∈
      RingHom.ker red.reduce := by
    rw [red.kernel]
    change ‖(((integralGaussCoefficient v o - integralGaussConstants v c unit (C x) :
      integralGauss v)) : unitGaussCompletion v)‖ < 1
    have hcoe : (((integralGaussCoefficient v o - integralGaussConstants v c unit (C x) :
        integralGauss v)) : unitGaussCompletion v) =
        polynomialUnitGaussEmbedding v (C ((o : L) - c x)) := by
      change polynomialUnitGaussEmbedding v (C (o : L)) -
        polynomialUnitGaussEmbedding v ((C x).map c) = _
      rw [Polynomial.map_C, ← map_sub, ← C_sub]
    rw [hcoe, polynomialUnitGaussEmbedding_norm, gaussNorm_C]
    exact_mod_cast hv
  have h0 := RingHom.mem_ker.mp hdiff
  rw [RingHom.map_sub, sub_eq_zero] at h0
  rw [h0]
  exact RingHom.congr_fun red.fixesSection (C x)

variable {a : L} {r : Lˣ} {A D : Type} [CommRing A] [Algebra L[X] A] [CommRing D] [Algebra k[X] D]
    [Module.Free k[X] D] [Module.Finite k[X] D] [IsReduced D]
    (red : GaussSectionReduction v c unit) (model : ChartModelEquiv v c a r A D)

/-- **The residue constants of a canonical chart model.** -/
theorem canonical_reduce_boundedConstant (e : IsLocalRing.ResidueField v.valuationSubring ≃+* k)
    (he : ∀ x : k, ∃ hx : c x ∈ v.valuationSubring,
      IsLocalRing.residue v.valuationSubring ⟨c x, hx⟩ = e.symm x) :
    (canonicalChartModel v c a r A D unit red model).reduce.comp
        (boundedConstant (c := c) (unit := unit) (D := D)) =
      ((((algebraMap k[X] D).comp C).comp (e : IsLocalRing.ResidueField v.valuationSubring →+* k)).comp
        (IsLocalRing.residue v.valuationSubring)) := by
  apply RingHom.ext
  intro o
  change (canonicalChartModel v c a r A D unit red model).reduce
    (reeBoundedScalar (c := c) (unit := unit) (D := D) (integralGaussCoefficient v o)) = _
  rw [reduce_boundedScalar red model, gaussReduce_coefficient red e he]
  rfl

end Katz.ComponentModel

#print axioms Katz.ComponentModel.canonical_reduce_boundedConstant
