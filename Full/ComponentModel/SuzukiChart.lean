/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.SuzukiPhase
import Full.ComponentModel.DiscChartLift
import Full.SuzukiChartImage.Statement

/-! # The affine chart of the Suzuki component model, and its chart lift

Over the valuation ring `O = O_Ω`, for each residue label `z`:

* `componentPhase z : W₂ O[w]`, equal to the constant leaf phase plus an error
  whose coefficients lie in the maximal ideal (`componentPhase_error`), with
  `W₂.map ι phase = W₂.map discCoord (componentPhase z) + ℘ y` in `W₂(Ω[x])`
  (`componentPhase_identity`); `discCoord` is `w ↦ (x − c_z)/r`;
* `componentAffineRing z = WittAlgebra (componentPhase z)`, the affine chart
  `O[w] ⊗ Witt` of the two-level Witt model `𝒞_z` over `ℙ¹_O`;
* `componentGeneric z : componentAffineRing z →ₐ[O[w]] A`, the map from the
  chart to the outer geometric algebra `A` (`Y ↦ Y_gen − y`);
* `componentChartLift_exists`: a lift `χ` of `componentGeneric z` through the generic map of the
  Suzuki chart model of `z` (`generic ∘ χ = restrict ∘ componentGeneric z`).
-/
noncomputable section
namespace Suzuki.ComponentModel
open Suzuki Polynomial Ladic Katz.GaussChartSpecialization Katz.ComponentModel
open scoped TensorProduct
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

variable (n : ℕ) (hn : 1 ≤ n) [Fintype (SuzukiField n)ˣ]
  {Ω : Type} [Field Ω] [CharP Ω 2] [Algebra (OuterChartField n) Ω]
  (w : Valuation Ω NNReal)
  (extendsValue : ∀ x, w (algebraMap (OuterChartField n) Ω x) =
    originalSuzukiSecondRealValuation n x)

local notation "M" => OuterChartField n
local notation "O" => w.valuationSubring
local notation "ι" => algebraMap (OuterChartField n) Ω

include extendsValue hn in
/-- The constants, into the valuation ring. -/
def componentConstants : GeometricConstants →+* O :=
  (outerGeometricConstants n).codRestrict w.valuationSubring.toSubring (fun x => by
    change w (outerGeometricConstants n x) ≤ 1
    by_cases hx : x = 0
    · rw [hx, map_zero, map_zero]; exact zero_le_one
    · exact (outerGeometricConstants_unit n w extendsValue hn x hx).le)

theorem maximalIdeal_of_lt_one (o : O) (ho : w (o : Ω) < 1) : o ∈ IsLocalRing.maximalIdeal O := by
  apply (ValuationSubring.valuation_lt_one_iff O o).mpr
  rwa [← (Valuation.isEquiv_valuation_valuationSubring w).lt_one_iff_lt_one]

/-- The inverse disc substitution `x ↦ (x − c)/r` on `Ω[x]`. -/
def discInverse (c : Ω) (r : Ωˣ) : (Polynomial Ω) →+* (Polynomial Ω) :=
  (aeval (C ((r : Ω)⁻¹) * (X - C c))).toRingHom

theorem discCoord_eq (c : Ω) (r : Ωˣ) :
    discCoord w c r = (discInverse c r).comp (Polynomial.mapRingHom w.valuationSubring.subtype) := rfl

/-- The inverse substitution undoes the descended chart map. -/
theorem discInverse_descended (z : (SuzukiField n)ˣ) :
    ((discInverse (outerGeometricCentre n hn z) (outerGeometricScale n)).comp
        (Polynomial.mapRingHom ι)).comp
      (descendedChartMap n (secondParameterUnit n)
        (algebraMap _ M (selectedOuterCenter n hn z))) = Polynomial.mapRingHom ι := by
  apply Polynomial.ringHom_ext
  · intro x
    simp [discInverse, descendedChartMap]
  · let σ : Ω := ι (secondParameterUnit n : M)
    let α : Ω := ι (algebraMap _ M (selectedOuterCenter n hn z))
    have hσ : σ ≠ 0 := (map_ne_zero ι).mpr (secondParameterUnit n).ne_zero
    have hc : outerGeometricCentre n hn z = σ ^ (h n + 1) * α := by
      simp [outerGeometricCentre, outerChartCentre, σ, α]
    have hr : ((outerGeometricScale n : Ωˣ) : Ω) = σ ^ h n := by
      simp [outerGeometricScale, outerChartScale, σ]
    have gen : ∀ σ α : Ω, σ ≠ 0 →
        C σ ^ (h n + 1) * (C α + C σ⁻¹ * (C (σ ^ h n)⁻¹ * (X - C (σ ^ (h n + 1) * α)))) = X := by
      intro σ α hσ
      have key : σ ^ (h n + 1) * (σ⁻¹ * (σ ^ h n)⁻¹) = 1 := by
        rw [pow_succ]; field_simp
      have e1 : C σ ^ (h n + 1) * (C α + C σ⁻¹ * (C (σ ^ h n)⁻¹ * (X - C (σ ^ (h n + 1) * α)))) =
          C (σ ^ (h n + 1) * (σ⁻¹ * (σ ^ h n)⁻¹)) * X +
            C (σ ^ (h n + 1) * α * (1 - σ ^ (h n + 1) * (σ⁻¹ * (σ ^ h n)⁻¹))) := by
        simp only [C_mul, C_sub, C_1, C_pow]; ring
      rw [e1, key, sub_self, mul_zero, C_0, add_zero, C_1, one_mul]
    have h1 : descendedChartMap n (secondParameterUnit n) (algebraMap _ M (selectedOuterCenter n hn z)) X =
        C ((secondParameterUnit n : M) ^ (h n + 1)) *
          (C (algebraMap _ M (selectedOuterCenter n hn z)) + C ((secondParameterUnit n : M)⁻¹) * X) := by
      simp only [descendedChartMap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
    rw [RingHom.comp_apply, RingHom.comp_apply, h1, Polynomial.coe_mapRingHom, Polynomial.map_mul,
      Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, Polynomial.map_C,
      Polynomial.map_X]
    simp only [discInverse, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_add, aeval_C,
      aeval_X, Polynomial.algebraMap_eq]
    rw [hc, hr, map_pow, map_inv₀, C_pow]
    exact gen σ α hσ

variable (z : (SuzukiField n)ˣ)

/-- The error of the component phase, chosen once. -/
theorem componentPhase_exists :
    ∃ (E : W₂ O[X]) (y : W₂ (Polynomial Ω)),
      (∀ i : Fin 2, ∀ j : ℕ, (E.coeff i).coeff j ∈ IsLocalRing.maximalIdeal O) ∧
      W₂.map (Polynomial.mapRingHom ι) (actualDescendedParameterPhase n (secondParameterUnit n ^ D n)) =
        W₂.map (discCoord w (outerGeometricCentre n hn z) (outerGeometricScale n))
          (W₂.map (Polynomial.mapRingHom (componentConstants n hn w extendsValue))
            (originalSuzukiConstantQuadraticPhase n z) + E) + W₂.artinSchreier y := by
  obtain ⟨E, y, hE, hid⟩ := descendedDisc_phase_decomposition n hn z
  have lift : ∀ i : Fin 2, ∃ q : O[X], q.map w.valuationSubring.subtype = (E.coeff i).map ι := by
    intro i
    have hl : (E.coeff i).map ι ∈ Polynomial.lifts w.valuationSubring.subtype := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro j
      rw [Polynomial.coeff_map]
      refine ⟨⟨ι ((E.coeff i).coeff j), ?_⟩, rfl⟩
      change w (ι ((E.coeff i).coeff j)) ≤ 1
      rw [extendsValue]
      exact (hE i j).le
    obtain ⟨q, hq⟩ := hl
    exact ⟨q, by simpa using hq⟩
  choose q hq using lift
  refine ⟨W₂.pair (q 0) (q 1), W₂.map ((discInverse (outerGeometricCentre n hn z)
      (outerGeometricScale n)).comp (Polynomial.mapRingHom ι)) y, ?_, ?_⟩
  · intro i j
    apply maximalIdeal_of_lt_one
    have hj : ((q i).coeff j : Ω) = ι ((E.coeff i).coeff j) := by
      have := congrArg (fun p : (Polynomial Ω) => p.coeff j) (hq i)
      simpa [Polynomial.coeff_map] using this
    have hp : (W₂.pair (q 0) (q 1)).coeff i = q i := by
      fin_cases i <;> rfl
    rw [hp, hj, extendsValue]
    exact hE i j
  · let δ := (discInverse (outerGeometricCentre n hn z) (outerGeometricScale n)).comp
      (Polynomial.mapRingHom ι)
    have h1 := congrArg (W₂.map δ) hid
    rw [W₂.map_comp, discInverse_descended] at h1
    rw [h1, map_add, map_add, W₂.map_artinSchreier, map_add]
    congr 2
    · unfold leafPhase
      rw [W₂.map_comp, W₂.map_comp, discCoord_eq, RingHom.comp_assoc, RingHom.comp_assoc,
        Polynomial.mapRingHom_comp, Polynomial.mapRingHom_comp]
      rfl
    · rw [discCoord_eq, ← W₂.map_comp, ← W₂.map_comp]
      congr 1
      rw [W₂.map_pair]
      apply W₂.ext
      · exact (hq 0).symm
      · exact (hq 1).symm

/-- The component phase `F_z ∈ W₂(O[w])`. -/
def componentError : W₂ O[X] :=
  Classical.choose (componentPhase_exists n hn w extendsValue z)

def componentCoboundary : W₂ (Polynomial Ω) :=
  Classical.choose (Classical.choose_spec (componentPhase_exists n hn w extendsValue z))

def componentPhase : W₂ O[X] :=
  W₂.map (Polynomial.mapRingHom (componentConstants n hn w extendsValue))
    (originalSuzukiConstantQuadraticPhase n z) + componentError n hn w extendsValue z

theorem componentPhase_error (i : Fin 2) (j : ℕ) :
    ((componentError n hn w extendsValue z).coeff i).coeff j ∈ IsLocalRing.maximalIdeal O :=
  (Classical.choose_spec (Classical.choose_spec (componentPhase_exists n hn w extendsValue z))).1 i j

theorem componentPhase_identity :
    W₂.map (Polynomial.mapRingHom ι) (actualDescendedParameterPhase n (secondParameterUnit n ^ D n)) =
      W₂.map (discCoord w (outerGeometricCentre n hn z) (outerGeometricScale n))
        (componentPhase n hn w extendsValue z) +
        W₂.artinSchreier (componentCoboundary n hn w extendsValue z) :=
  (Classical.choose_spec (Classical.choose_spec (componentPhase_exists n hn w extendsValue z))).2

/-- The affine chart ring `O[w] ⊗ Witt(F_z)` of the component model. -/
abbrev componentAffineRing := WittAlgebra (componentPhase n hn w extendsValue z)

local notation "A" => OuterGeometricAlgebra n Ω

/-- `A` as an algebra over the integral polynomials in the disc coordinate. -/
abbrev discAlgebra : Algebra O[X] A :=
  ((algebraMap (Polynomial Ω) A).comp (discCoord w (outerGeometricCentre n hn z) (outerGeometricScale n))).toAlgebra

/-- The generic Witt solution, corrected by the coboundary. -/
def componentSolution : W₂ A :=
  letI : Algebra M[X] (Polynomial Ω) := (Polynomial.mapRingHom ι).toAlgebra
  W₂.map (Algebra.TensorProduct.includeRight : OuterOriginalAlgebra n →ₐ[M[X]] A).toRingHom
      (wittUniversal (actualDescendedParameterPhase n (secondParameterUnit n ^ D n))) -
    W₂.map (algebraMap (Polynomial Ω) A) (componentCoboundary n hn w extendsValue z)

theorem componentSolution_equation :
    letI := discAlgebra n hn w z
    W₂.artinSchreier (componentSolution n hn w extendsValue z) =
      W₂.map (algebraMap O[X] A) (componentPhase n hn w extendsValue z) := by
  letI : Algebra M[X] (Polynomial Ω) := (Polynomial.mapRingHom ι).toAlgebra
  letI := discAlgebra n hn w z
  rw [componentSolution, map_sub, ← W₂.map_artinSchreier, wittUniversal_equation,
    W₂.map_algebraMap, ← W₂.map_artinSchreier, IsScalarTower.algebraMap_eq M[X] (Polynomial Ω) A,
    ← W₂.map_comp]
  change W₂.map (algebraMap (Polynomial Ω) A) (W₂.map (Polynomial.mapRingHom ι) _) - _ = _
  rw [componentPhase_identity, map_add, add_sub_cancel_right, W₂.map_comp]
  rfl

/-- The map from the affine chart of `𝒞_z` to the outer geometric algebra. -/
def componentGeneric :
    letI := discAlgebra n hn w z
    componentAffineRing n hn w extendsValue z →ₐ[O[X]] A :=
  letI := discAlgebra n hn w z
  wittLift _ _ (componentSolution_equation n hn w extendsValue z)

theorem componentGeneric_comp :
    letI := discAlgebra n hn w z
    (componentGeneric n hn w extendsValue z).toRingHom.comp
        (algebraMap O[X] (componentAffineRing n hn w extendsValue z)) =
      (algebraMap (Polynomial Ω) A).comp (discCoord w (outerGeometricCentre n hn z) (outerGeometricScale n)) := by
  letI := discAlgebra n hn w z
  exact (componentGeneric n hn w extendsValue z).comp_algebraMap

variable (dense : Dense {x : WithAbs (valuationRealAbsoluteValue w) |
    IsAlgebraic (OuterChartField n) x.ofAbs})

/-- **Chart lift** on the own disc: `Spec B_z → Spec (O[w] ⊗ Witt F_z)`. -/
theorem componentChartLift_exists :
    ∃ χ : componentAffineRing n hn w extendsValue z →+*
        boundedConstantPullback w (outerGeometricConstants n)
          (outerGeometricSmoothCharts n w extendsValue hn (selectedOuterChartEquiv n hn) dense).constantsUnit
          (OuterSpecialAlgebra n z),
      (Suzuki.ChartImage.suzukiChartModels n hn w extendsValue dense z).generic.comp χ =
        (Suzuki.ChartImage.suzukiChartModels n hn w extendsValue dense z).restrict.comp
          (letI := discAlgebra n hn w z; (componentGeneric n hn w extendsValue z).toRingHom) := by
  letI := discAlgebra n hn w z
  exact discChartLift (originalSuzukiConstantQuadraticPhase n z)
    (outerGeometricGaussReduction n w extendsValue hn (selectedOuterChartEquiv n hn) dense)
    (outerGeometricChartEquiv n w (extendsValue := extendsValue) hn z (selectedOuterChartEquiv n hn z))
    (componentGeneric n hn w extendsValue z).toRingHom
    (componentGeneric_comp n hn w extendsValue z)

end Suzuki.ComponentModel

#print axioms Suzuki.ComponentModel.componentPhase_identity
#print axioms Suzuki.ComponentModel.componentChartLift_exists
