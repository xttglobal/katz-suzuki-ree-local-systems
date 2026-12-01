/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.GrossBorelFiberOrbit
public import Ree.GrossBorelZeroFiber

/-! Every nonidentity element of every conjugate of the Borel subgroup
has fixed-locus support inside the marked orbit. This excludes these
elements from any additional branch orbit of the full Ree quotient. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem infinity_parameter_zero_mem_markedOrbit (n : ℕ) (p : infinityChart n)
    (hp : infinityParameter n ∈ p.asIdeal) : infinityToGlued n p ∈ reeMarkedOrbit n := by
  obtain ⟨q, hq, hzero⟩ := weylMarkedPoint_infinity_zero n
  obtain ⟨b, hb⟩ := infinity_same_fiber_borel_orbit n p q
    (infinity_parameter_zero_same_fiber n p q hp hzero)
  refine ⟨matrixGroupBorel n b * ⟨reeWeylGL n, reeWeyl_mem n⟩, ?_⟩
  exact (matrixCurveAction_mul_apply n (matrixGroupBorel n b)
    ⟨reeWeylGL n, reeWeyl_mem n⟩ (markedPoint n)).trans
      ((congrArg (matrixCurveAction n (matrixGroupBorel n b)).hom hq.symm).trans hb)

theorem reeBorel_fixedLocus_subset_markedOrbit (n : ℕ) (b : BorelGroup n) (hb : b ≠ 1) :
    reeFixedLocus n (matrixGroupBorel n b) ⊆ reeMarkedOrbit n := by
  rintro _ ⟨w, rfl⟩
  by_cases hx : reeFixedInclusion n (matrixGroupBorel n b) w = markedPoint n
  · rw [hx]
    exact markedPoint_mem_reeMarkedOrbit n
  · let T := reeFixedScheme n (matrixGroupBorel n b)
    let K := T.residueField w
    let q : Spec (.of K) ⟶ gluedScheme n :=
      T.fromSpecResidueField w ≫ reeFixedInclusion n (matrixGroupBorel n b)
    have hr : Set.range q ⊆ Set.range (infinityToGlued n) := by
      rintro _ ⟨x, rfl⟩
      change reeFixedInclusion n (matrixGroupBorel n b) (T.fromSpecResidueField w x) ∈ _
      rw [Scheme.fromSpecResidueField_apply]
      exact ne_marked_mem_infinity_chart n _ hx
    let p := IsOpenImmersion.lift (infinityToGlued n) q hr
    have hp : p ≫ infinityToGlued n = q := IsOpenImmersion.lift_fac _ _ _
    have hfix : (p ≫ infinityToGlued n) ≫ (matrixCurveAction n (matrixGroupBorel n b)).hom =
        p ≫ infinityToGlued n := by
      rw [hp]
      exact (Category.assoc _ _ _).trans
        ((congrArg (fun k => T.fromSpecResidueField w ≫ k)
          (equalizer.condition (matrixCurveAction n (matrixGroupBorel n b)).hom
            (𝟙 (gluedScheme n)))).trans (by simp only [Category.comp_id]; rfl))
    let z : Spec (.of K) := IsLocalRing.closedPoint K
    have hz := infinity_parameter_zero_mem_markedOrbit n (p z)
      (infinityBorel_fixed_fieldPoint_parameter_zero n b hb p hfix z)
    have hv : infinityToGlued n (p z) = reeFixedInclusion n (matrixGroupBorel n b) w :=
      (congrArg (fun k : Spec (.of K) ⟶ gluedScheme n => k z) hp).trans (by
        change reeFixedInclusion n (matrixGroupBorel n b) (T.fromSpecResidueField w z) = _
        rw [Scheme.fromSpecResidueField_apply])
    exact hv ▸ hz

theorem reeBorelConjugate_fixedLocus_subset_markedOrbit (n : ℕ)
    (c : ReeMatrixGroup n) (b : BorelGroup n) (hb : b ≠ 1) :
    reeFixedLocus n (c * matrixGroupBorel n b * c⁻¹) ⊆ reeMarkedOrbit n := by
  rw [reeFixedLocus_conjugate]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨g, rfl⟩ := reeBorel_fixedLocus_subset_markedOrbit n b hb hx
  exact ⟨c * g, matrixCurveAction_mul_apply n c g (markedPoint n)⟩

theorem reeBorelConjugate_fixedLocus_quotient_image_subset (n : ℕ)
    (c : ReeMatrixGroup n) (b : BorelGroup n) (hb : b ≠ 1) :
    reeQuotientCurve n '' reeFixedLocus n (c * matrixGroupBorel n b * c⁻¹) ⊆
      {reeQuotientCurve n (markedPoint n)} := by
  rw [← reeMarkedOrbit_quotient_image n]
  exact Set.image_mono (reeBorelConjugate_fixedLocus_subset_markedOrbit n c b hb)

end Ree.RationalEquationField
