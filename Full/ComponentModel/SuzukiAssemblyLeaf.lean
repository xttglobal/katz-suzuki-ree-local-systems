/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.SuzukiResidueField
import Suzuki.CenterPolynomial

/-! # Suzuki assembly: the side conditions of `ν₀` at the component `z`

The generic `ν₀` (`Suzuki.ComponentModel.Nu`) takes a constant `a ≠ 0`, the level-one phase
`F₀ = C a * X`, `G = wittCoverG F₀ (quadraticSecond n (C a * X))`, `1 ≤ m`, `F₀.natDegree ≤ 2m`,
`h n + 1 ≤ 2M`. At the closed fibre of `𝒞_z` (`suzukiClosedFibreIso`) the data are
`a = leafConstant n z = geometricFiniteEmbedding n z ^ (e n - 1)`, `F₀ = leaf₀ n z`,
`F₁ = leaf₁ n z`, `m = compM₀`, `M = compM₁`:

* `leaf₀_eq`, `leaf₁_eq` (definitional);
* `one_le_compM₀ : 1 ≤ compM₀` and `h_succ_le_compM₁ : h n + 1 ≤ 2 * compM₁`, both from the
  reduction `compF_i.map residue = leaf_i` and `natDegree leaf₁ = h n + 1`
  (`quadraticSecond_linear_natDegree`).
-/
noncomputable section
namespace Suzuki.ComponentModel
open Suzuki Polynomial Ladic Katz.GaussChartSpecialization Katz.ComponentModel
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

/-- `natDegree (quadraticSecond n (a X)) = h n + 1` for `n ≥ 1`, `a ≠ 0`. -/
theorem quadraticSecond_linear_natDegree {K : Type} [Field K] (n : ℕ) (hn : 1 ≤ n) {a : K}
    (ha : a ≠ 0) : (quadraticSecond n (C a * X : K[X])).natDegree = h n + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hlin : (C a * X : K[X]).natDegree = 1 := natDegree_C_mul_X a ha
  have hsq : ((C a * X : K[X]) ^ 2).natDegree = 2 := by rw [natDegree_pow, hlin]
  have hcomp : frobeniusSum (k + 1) ((C a * X : K[X]) ^ 2) =
      (frobeniusSum (k + 1) (X : K[X])).comp ((C a * X : K[X]) ^ 2) := by
    simp [frobeniusSum, sum_comp]
  have hdeg : (frobeniusSum (k + 1) ((C a * X : K[X]) ^ 2)).natDegree = 2 ^ (k + 1) := by
    rw [hcomp, natDegree_comp, (frobeniusSum_X_degree (k := K) k).1, hsq, pow_succ]
  have hne : frobeniusSum (k + 1) ((C a * X : K[X]) ^ 2) ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hdeg
    exact absurd hdeg.symm (by positivity)
  have hlne : (C a * X : K[X]) ≠ 0 := mul_ne_zero (C_ne_zero.mpr ha) X_ne_zero
  rw [quadraticSecond, natDegree_mul hlne hne, hlin, hdeg, h]
  omega

variable (n : ℕ) (hn : 1 ≤ n) [Fintype (SuzukiField n)ˣ]
  {Ω : Type} [Field Ω] [CharP Ω 2] [Algebra (OuterChartField n) Ω]
  (w : Valuation Ω NNReal)
  (extendsValue : ∀ x, w (algebraMap (OuterChartField n) Ω x) =
    originalSuzukiSecondRealValuation n x)
  (z : (SuzukiField n)ˣ)
  (eR : IsLocalRing.ResidueField w.valuationSubring ≃+* GeometricConstants)
  (heR : (residueMap eR).comp (componentConstants n hn w extendsValue) = RingHom.id _)

/-- The phase constant of the leaf `z`. -/
abbrev leafConstant : GeometricConstants := geometricFiniteEmbedding n z ^ (Suzuki.e n - 1)

theorem leafConstant_ne_zero : leafConstant n z ≠ 0 :=
  pow_ne_zero _ ((map_ne_zero (geometricFiniteEmbedding n)).mpr z.ne_zero)

theorem leaf₀_eq : leaf₀ n z = C (leafConstant n z) * X := rfl

theorem leaf₁_eq : leaf₁ n z = quadraticSecond n (C (leafConstant n z) * X) := rfl

include hn in
theorem leaf₁_natDegree : (leaf₁ n z).natDegree = h n + 1 :=
  quadraticSecond_linear_natDegree n hn (leafConstant_ne_zero n z)

include heR in
theorem one_le_compM₀ : 1 ≤ compM₀ n hn w extendsValue z := by
  have h1 : (leaf₀ n z).natDegree = 1 := natDegree_C_mul_X _ (leafConstant_ne_zero n z)
  rw [← h1, ← compF₀_reduce n hn w extendsValue z eR heR]
  exact natDegree_map_le

include heR in
theorem h_succ_le_compM₁ : h n + 1 ≤ 2 * compM₁ n hn w extendsValue z := by
  have h1 : h n + 1 ≤ (compF₁ n hn w extendsValue z).natDegree := by
    rw [← leaf₁_natDegree n hn z, ← compF₁_reduce n hn w extendsValue z eR heR]
    exact natDegree_map_le
  have h2 : compM₁ n hn w extendsValue z =
      (compF₁ n hn w extendsValue z).natDegree + 3 * compM₀ n hn w extendsValue z := rfl
  omega

end Suzuki.ComponentModel

#print axioms Suzuki.ComponentModel.quadraticSecond_linear_natDegree
#print axioms Suzuki.ComponentModel.one_le_compM₀
#print axioms Suzuki.ComponentModel.h_succ_le_compM₁
