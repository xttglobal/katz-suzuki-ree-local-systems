/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.SuzukiChartImage.TensorIntegralClosure
import GaussChartSpecialization

/-! # Chart maps into a model, independently of the chosen chart comparison

For a canonical chart model `m = canonicalChartModel … chosen` whose residue
algebra is a length-two Artin–Schreier–Witt algebra `D = WittAlgebra φ` over
`k[X]` (characteristic two), the bounded ring `B = O⟨w⟩ ⊗ D` is exactly the
integral closure of `O⟨w⟩` in the generic chart ring `T`, read through
*any* chosen comparison `chosen : T ≃ K⟨w⟩ ⊗ D`:

* `integralGauss_integrallyClosed`: `O⟨w⟩ = {‖x‖ ≤ 1}` is integrally closed in
  the unit Gauss completion (the Gauss norm is multiplicative);
* `chartFactory`: every ring map `ψ : R₀ → A` whose restriction to `T` takes
  values integral over `O⟨w⟩` factors as `m.generic ∘ χ` for a ring map
  `χ : R₀ → B`.

This produces the `chart` field of a `ProperChartModel` from an affine
piece `Spec R₀` of a model, with `chart_generic` by construction, whatever
`chosen` is (the Suzuki charts use `Classical.choice`). -/
noncomputable section
namespace Suzuki.ChartImage
open Polynomial Ladic Katz.GaussChartSpecialization
open scoped TensorProduct
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

section Gauss
variable {L : Type} [Field L] (v : Valuation L NNReal)

theorem unitGauss_norm_mul (x y : unitGaussCompletion v) : ‖x * y‖ = ‖x‖ * ‖y‖ := by
  induction x, y using UniformSpace.Completion.induction_on₂ with
  | hp =>
    exact isClosed_eq (continuous_norm.comp continuous_mul)
      ((continuous_norm.comp continuous_fst).mul (continuous_norm.comp continuous_snd))
  | ih a b =>
    rw [← UniformSpace.Completion.coe_mul, UniformSpace.Completion.norm_coe,
      UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
    exact (polynomialUnitGaussAbsoluteValue v).map_mul a.ofAbs b.ofAbs

theorem unitGauss_norm_pow (x : unitGaussCompletion v) (n : ℕ) : ‖x ^ n‖ = ‖x‖ ^ n := by
  induction n with
  | zero => simp [Ladic.unitGaussCoordinateNorm_one v]
  | succ n ih => rw [pow_succ, unitGauss_norm_mul, ih, pow_succ]

private theorem sum_norm_le (x : Finset ℕ) (f : ℕ → unitGaussCompletion v) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ i ∈ x, ‖f i‖ ≤ B) : ‖∑ i ∈ x, f i‖ ≤ B := by
  induction x using Finset.induction_on with
  | empty => simpa using hB
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (Ladic.unitGaussCompletion_norm_nonarchimedean v _ _).trans
      (max_le (h j (Finset.mem_insert_self j s))
        (ih (fun i hi => h i (Finset.mem_insert_of_mem hi))))

/-- The power-bounded subring `O⟨w⟩` is integrally closed in the unit Gauss
completion. -/
theorem integralGauss_integrallyClosed :
    IntegrallyClosedImage (integralGauss v).subtype := by
  refine ⟨Subtype.val_injective, fun x hx => ?_⟩
  obtain ⟨p, hp, hev⟩ := hx
  suffices hle : ‖x‖ ≤ 1 from ⟨⟨x, hle⟩, rfl⟩
  by_contra hgt
  push_neg at hgt
  set n := p.natDegree
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · have : p = 1 := (Polynomial.Monic.natDegree_eq_zero hp).mp h0
      rw [this, eval₂_one] at hev
      exact absurd hev one_ne_zero
    · exact h0
  have hsum := hp.as_sum
  rw [hsum, eval₂_add, eval₂_X_pow, eval₂_finsetSum] at hev
  have hxn : x ^ n = -∑ i ∈ Finset.range n, eval₂ (integralGauss v).subtype x (C (p.coeff i) * X ^ i) :=
    eq_neg_of_add_eq_zero_left hev
  have hbound : ‖∑ i ∈ Finset.range n, eval₂ (integralGauss v).subtype x (C (p.coeff i) * X ^ i)‖ ≤
      ‖x‖ ^ (n - 1) := by
    apply sum_norm_le v _ _ _ (by positivity)
    intro i hi
    rw [eval₂_mul, eval₂_C, eval₂_X_pow]
    calc ‖(integralGauss v).subtype (p.coeff i) * x ^ i‖
        = ‖((p.coeff i : integralGauss v) : unitGaussCompletion v)‖ * ‖x‖ ^ i := by
          rw [unitGauss_norm_mul, unitGauss_norm_pow]; rfl
      _ ≤ 1 * ‖x‖ ^ i := by
          apply mul_le_mul_of_nonneg_right (p.coeff i).property (by positivity)
      _ ≤ ‖x‖ ^ (n - 1) := by
          rw [one_mul]
          exact pow_le_pow_right₀ hgt.le (by have := Finset.mem_range.mp hi; omega)
  have h1 : ‖x‖ ^ n ≤ ‖x‖ ^ (n - 1) := by
    rw [← unitGauss_norm_pow, hxn, norm_neg]
    exact hbound
  have h2 : ‖x‖ ^ (n - 1) < ‖x‖ ^ n := pow_lt_pow_right₀ hgt (by omega)
  exact absurd h1 (not_le.mpr h2)

end Gauss

section Factory
variable {L k : Type} [Field L] [Field k] [CharP L 2] [CharP k 2]
  {v : Valuation L NNReal} {c : k →+* L}
  {unit : ∀ x : k, x ≠ 0 → v (c x) = 1} {a : L} {r : Lˣ}
  {A : Type} [CommRing A] [Algebra L[X] A] (φ : W₂ k[X])
  (red : GaussSectionReduction v c unit) (chosen : ChartModelEquiv v c a r A (WittAlgebra φ))

instance unitGauss_charP : CharP (unitGaussCompletion v) 2 :=
  charP_of_injective_ringHom (polynomialUnitGaussEmbedding_injective v) 2

omit [CharP L 2] in
theorem integralGaussConstants_injective : Function.Injective (integralGaussConstants v c unit) := by
  intro x y h
  have h' := congrArg Subtype.val h
  exact (Polynomial.map_injective c c.injective) (polynomialUnitGaussEmbedding_injective v h')

omit [CharP L 2] in
theorem integralGauss_charP (c : k →+* L) (unit : ∀ x : k, x ≠ 0 → v (c x) = 1) :
    CharP (integralGauss v) 2 :=
  charP_of_injective_ringHom (integralGaussConstants_injective (v := v) (c := c) (unit := unit)) 2

instance integralGauss_nontrivial : Nontrivial (integralGauss v) :=
  (integralGauss v).subtype.domain_nontrivial

/-- **Chart factory.** A ring map `ψ : R₀ → A` whose restrictions to the
generic chart ring `T` are integral over `O⟨w⟩` lifts uniquely through the
generic map `B → T` of the canonical chart model, for every chosen comparison. -/
theorem chartFactory {R₀ : Type} [CommRing R₀] (ψ : R₀ →+* A)
    (hint : ∀ x, ((algebraMap (unitGaussCompletion v) (finitePullback v a r A)).comp
      (integralGauss v).subtype).IsIntegralElem
        ((canonicalChartModel v c a r A (WittAlgebra φ) unit red chosen).restrict (ψ x))) :
    ∃ χ : R₀ →+* boundedConstantPullback v c unit (WittAlgebra φ),
      (canonicalChartModel v c a r A (WittAlgebra φ) unit red chosen).generic.comp χ =
        (canonicalChartModel v c a r A (WittAlgebra φ) unit red chosen).restrict.comp ψ := by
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
  -- every chart value lands in the image of `G`
  have hmem : ∀ x, chosen (m.restrict (ψ x)) ∈ G.range := by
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
    e.symm.toRingHom.comp
      ((chosen.toRingEquiv.toRingHom.comp (m.restrict.comp ψ)).codRestrict G.range hmem)
  refine ⟨χ, RingHom.ext fun x => ?_⟩
  have hχ : G (χ x) = chosen (m.restrict (ψ x)) := by
    have := congrArg Subtype.val (e.apply_symm_apply
      ⟨chosen (m.restrict (ψ x)), hmem x⟩)
    exact this
  change m.generic (χ x) = m.restrict (ψ x)
  rw [hgen, RingHom.comp_apply, hχ]
  exact chosen.symm_apply_apply _

end Factory

end Suzuki.ChartImage
