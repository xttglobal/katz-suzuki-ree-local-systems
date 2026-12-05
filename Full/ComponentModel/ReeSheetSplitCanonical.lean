/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.ReeSheetSplitImages
import Full.ComponentModel.ReeChartMapsCompat
import Full.ComponentModel.ReeChartCusp

/-! # The split chart of a canonical chart model with a two-sheet generic ring

A canonical chart model (`g : B → T`, `q : B → D`, `restrict : A → T`), residue constants
`κ`, and a ring isomorphism `P : T ≃ H × H` with `P (x) = (σH x, σH x)` on Gauss scalars
(for a critical Ree chart: the Gaussian package equivalence). Data:

* `eD, dp, dn ∈ D` with `P (g (1 ⊗ eD)) = (1, 0)`, `P (g (1 ⊗ dp)) = (y, 0)`,
  `P (g (1 ⊗ dn)) = (0, y)`;
* `ξ, Y ∈ A` with `P (ξ) = (σH x₁, σH x₂)`, `P (Y) = (y + σH θ', y + σH θ')`;
* the component's generic map `φA : O[Z][W]/(W³ − W − F) → A`, `Z ↦ ρ⁻¹ (ξ − z)`,
  `W ↦ Y − y₀`;
* Gauss-level identities: `ρ⁻¹ (x₁ − z) = Zp` (`‖Zp‖ ≤ 1`), `ρ⁻¹ (x₂ − z) τm = 1`
  (`‖τm‖ < 1`), `‖θ' − y₀‖ < 1`.

`sheetSplitChart`: the split chart `Spec B ⟶ asModel O 3 m F`, with
* `sheetSplitChart_generic`: `Spec g ≫ chart = Spec (restrict ∘ φA) ≫ asAffineChart`;
* `sheetSplitChart_reduce_pos` / `_neg`: the reduction on the `eD` part is the affine chart
  of the closed fibre through `sheetSplitResidue`, on the `1 − eD` part the cusp;
* `sheetSplit_reduce_Z`, `sheetSplit_reduce_W`: the chart ring of the `eD` sheet followed by `q`
  sends `Z ↦ eD · red(Zp)`, `W ↦ dp + eD · red(θ' − y₀)`.
-/
noncomputable section
namespace Katz.ComponentModel
open Polynomial Ladic CategoryTheory CategoryTheory.Limits AlgebraicGeometry Ree.ChartImage
  Katz.GaussChartSpecialization
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

section Canonical
variable {L k : Type} [Field L] [Field k] {v : Valuation L NNReal} {c : k →+* L}
    {unit : ∀ x : k, x ≠ 0 → v (c x) = 1} {a : L} {r : Lˣ}
    {A D : Type} [CommRing A] [Algebra L[X] A] [CommRing D] [Algebra k[X] D]
    [Module.Free k[X] D] [Module.Finite k[X] D] [IsReduced D]
    (red : GaussSectionReduction v c unit) (model : ChartModelEquiv v c a r A D)
    (κ : IsLocalRing.ResidueField v.valuationSubring →+* D)
    (hκ : (canonicalChartModel v c a r A D unit red model).reduce.comp
      (boundedConstant (c := c) (unit := unit) (D := D)) =
        κ.comp (IsLocalRing.residue v.valuationSubring))

set_option hygiene false in
local notation "Bc" => boundedConstantPullback v c unit D
set_option hygiene false in
local notation "Tc" => finitePullback v a r A
set_option hygiene false in
local notation "Gs" => unitGaussCompletion v
set_option hygiene false in
local notation "gg" => (canonicalChartModel v c a r A D unit red model).generic
set_option hygiene false in
local notation "qq" => (canonicalChartModel v c a r A D unit red model).reduce
set_option hygiene false in
local notation "rs" => (canonicalChartModel v c a r A D unit red model).restrict
set_option hygiene false in
local notation "O" => v.valuationSubring
set_option hygiene false in
local notation "ιT" => chartConstant (v := v) (a := a) (r := r) (A := A)
set_option hygiene false in
local notation "cst" x => polynomialUnitGaussEmbedding v (C x)
set_option hygiene false in
local notation "aT" => algebraMap (unitGaussCompletion v) (finitePullback v a r A)
set_option hygiene false in
local notation "RR" => canonicalChartRings red model κ hκ

/-- `D → B`, `d ↦ 1 ⊗ d`. -/
def boundedResidue : D →+* Bc := by
  letI : Algebra k[X] (integralGauss v) := (integralGaussConstants v c unit).toAlgebra
  exact Algebra.TensorProduct.includeRight.toRingHom

theorem reduce_boundedResidue (d : D) :
    qq (boundedResidue (v := v) (c := c) (unit := unit) d) = d := by
  letI : Algebra k[X] (integralGauss v) := (integralGaussConstants v c unit).toAlgebra
  let rd : integralGauss v →ₐ[k[X]] k[X] :=
    { toRingHom := red.reduce, commutes' := fun p => RingHom.congr_fun red.fixesSection p }
  change Algebra.TensorProduct.lid k[X] D (Algebra.TensorProduct.map rd (AlgHom.id k[X] D)
    ((1 : integralGauss v) ⊗ₜ[k[X]] d)) = _
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one, Algebra.TensorProduct.lid_tmul,
    one_smul]

variable {H : Type} [CommRing H] (P : Tc ≃+* H × H) (σH : Gs →+* H)
  (hP : ∀ x : Gs, P (aT x) = (σH x, σH x))
  (eD dp dn : D) (he : IsIdempotentElem eD) (y : H)
  (hPe : P (gg (boundedResidue (v := v) (c := c) (unit := unit) eD)) = (1, 0))
  (hPp : P (gg (boundedResidue (v := v) (c := c) (unit := unit) dp)) = (y, 0))
  (hPn : P (gg (boundedResidue (v := v) (c := c) (unit := unit) dn)) = (0, y))
  (ξ Y : A) (x₁ x₂ θ' : Gs) (hξ : P (rs ξ) = (σH x₁, σH x₂))
  (hY : P (rs Y) = (y + σH θ', y + σH θ'))
  {m : ℕ} {F : O[X]} (hF : F.natDegree ≤ 3 * m) (hF' : F.natDegree < 3 * m) (hF0 : F.coeff 0 = 0)
  (ρ z y₀ : L) (φA : asAffineRing O 3 F →+* A)
  (hφc : φA.comp ((algebraMap O[X] (asAffineRing O 3 F)).comp C) =
    (algebraMap L[X] A).comp (C.comp v.valuationSubring.subtype))
  (hφZ : φA (algebraMap O[X] (asAffineRing O 3 F) X) =
    algebraMap L[X] A (C ρ⁻¹) * (ξ - algebraMap L[X] A (C z)))
  (hφW : φA (primeASGenerator 3 F) = Y - algebraMap L[X] A (C y₀))
  (Zp τm : Gs) (hZp : ‖Zp‖ ≤ 1) (hτm : ‖τm‖ < 1)
  (hx₁ : (cst ρ⁻¹) * (x₁ - cst z) = Zp) (hx₂ : (cst ρ⁻¹) * (x₂ - cst z) * τm = 1)
  (ht : ‖θ' - cst y₀‖ < 1)

/-- The generic `(Z, W)` on `T`. -/
abbrev sheetZ : Tc := rs (φA (algebraMap O[X] (asAffineRing O 3 F) X))
abbrev sheetW : Tc := rs (φA (primeASGenerator 3 F))

include hφc in
theorem sheet_restrict_base :
    ((rs).comp φA).comp (algebraMap O[X] (asAffineRing O 3 F)) =
      Polynomial.eval₂RingHom ιT (sheetZ red model φA) := by
  apply Polynomial.ringHom_ext
  · intro o
    rw [coe_eval₂RingHom, eval₂_C]
    exact RingHom.congr_fun (restrict_generic_constants red model φA hφc) o
  · simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_X]

include hφc in
theorem sheet_relation :
    (sheetW red model φA) ^ 3 - sheetW red model φA =
      F.eval₂ ((RR).g.comp (RR).ι) (sheetZ red model φA) := by
  rw [canonicalChartRings_constants]
  have h := congrArg (fun x => rs (φA x)) (primeASGenerator_equation 3 F)
  simp only [RingHom.map_sub, RingHom.map_pow] at h
  rw [h]
  have := RingHom.congr_fun (sheet_restrict_base red model φA hφc) F
  simpa using this

include hφc in
theorem sheet_affineLift :
    asAffineLift ((RR).g.comp (RR).ι) (sheetZ red model φA) (sheetW red model φA)
        (sheet_relation red model κ hκ φA hφc) = (rs).comp φA := by
  apply asAdjoinRoot_ringHom_ext
  · change (asAffineLift _ _ _ _).comp (algebraMap O[X] _) =
      ((rs).comp φA).comp (algebraMap O[X] (asAffineRing O 3 F))
    rw [asAffineLift_base, sheet_restrict_base red model φA hφc, canonicalChartRings_constants]
  · change asAffineLift _ _ _ _ (primeASGenerator 3 F) = rs (φA (primeASGenerator 3 F))
    rw [asAffineLift_generator]

include hP hξ hφZ hx₁ in
theorem sheet_P_Z :
    P (sheetZ red model φA) = (σH Zp, σH ((cst ρ⁻¹) * (x₂ - cst z))) := by
  change P (rs (φA _)) = _
  rw [hφZ, map_mul, map_sub, restrict_base, restrict_base, coordinate_C', coordinate_C', map_mul,
    map_sub, hP, hP, hξ, ← hx₁]
  ext <;> simp

include hP hY hφW in
theorem sheet_P_W :
    P (sheetW red model φA) = (y + σH (θ' - cst y₀), y + σH (θ' - cst y₀)) := by
  change P (rs (φA _)) = _
  rw [hφW, RingHom.map_sub, restrict_base, coordinate_C', RingEquiv.map_sub, hP, hY]
  ext <;> simp <;> ring

/-- Bounded scalars. -/
abbrev gaussBounded (x : Gs) (hx : ‖x‖ ≤ 1) : integralGauss v := ⟨x, hx⟩

include hP in
theorem sheet_hP (s : integralGauss v) :
    P ((RR).g (reeBoundedScalar (c := c) (unit := unit) (D := D) s)) =
      ((σH.comp (integralGauss v).subtype) s, (σH.comp (integralGauss v).subtype) s) := by
  change P (gg _) = _
  rw [generic_boundedScalar red model]
  exact hP _

/-- **The split data of the sheet.** -/
def sheetSplitData : SplitData RR F :=
  splitData_of_images RR F (reeBoundedScalar (c := c) (unit := unit) (D := D))
    (σH.comp (integralGauss v).subtype) P (sheet_hP red model κ hκ P σH hP)
    (boundedResidue (v := v) (c := c) (unit := unit) eD)
    (boundedResidue (v := v) (c := c) (unit := unit) dp)
    (boundedResidue (v := v) (c := c) (unit := unit) dn)
    (by unfold IsIdempotentElem; rw [← map_mul, he.eq]) y hPe hPp hPn
    (sheetZ red model φA) (sheetW red model φA) (sheet_relation red model κ hκ φA hφc) hF0
    (gaussBounded Zp hZp) (gaussBounded τm hτm.le)
    (gaussBounded (θ' - cst y₀) ht.le) (σH ((cst ρ⁻¹) * (x₂ - cst z)))
    (sheet_P_Z red model P σH hP ξ x₁ x₂ hξ ρ z φA hφZ Zp hx₁)
    (by rw [RingHom.comp_apply, ← map_mul]; exact (congrArg σH hx₂).trans (map_one σH))
    (reduce_boundedScalar_small red model _ hτm)
    (sheet_P_W red model P σH hP y Y θ' hY y₀ φA hφW)

set_option hygiene false in
local notation "SD" => sheetSplitData red model κ hκ P σH hP eD dp dn he y hPe hPp hPn ξ Y x₁ x₂ θ'
  hξ hY hF0 ρ z y₀ φA hφc hφZ hφW Zp τm hZp hτm hx₁ hx₂ ht

theorem sheetSplitData_e : (SD).e = boundedResidue (v := v) (c := c) (unit := unit) eD := rfl

/-- **The split chart of the sheet.** -/
def sheetSplitChart : Spec (CommRingCat.of Bc) ⟶ asModel O 3 m F hF :=
  splitChart hF hF' (sheetSplitData red model κ hκ P σH hP eD dp dn he y hPe hPp hPn ξ Y x₁ x₂ θ'
    hξ hY hF0 ρ z y₀ φA hφc hφZ hφW Zp τm hZp hτm hx₁ hx₂ ht)

/-- **`chart_generic`** for the sheet's split chart. -/
theorem sheetSplitChart_generic :
    Spec.map (CommRingCat.ofHom gg) ≫
        sheetSplitChart red model κ hκ P σH hP eD dp dn he y hPe hPp hPn ξ Y x₁ x₂ θ' hξ hY hF hF'
          hF0 ρ z y₀ φA hφc hφZ hφW Zp τm hZp hτm hx₁ hx₂ ht =
      Spec.map (CommRingCat.ofHom ((rs).comp φA)) ≫ asAffineChart O 3 m F hF := by
  have e := splitChart_generic hF hF' (sheetSplitData red model κ hκ P σH hP eD dp dn he y hPe hPp
    hPn ξ Y x₁ x₂ θ' hξ hY hF0 ρ z y₀ φA hφc hφZ hφW Zp τm hZp hτm hx₁ hx₂ ht)
  rw [← sheet_affineLift red model κ hκ φA hφc]
  exact e

/-- The residue chart of the `eD` sheet. -/
def sheetSplitResidue : asAffineFibreRing F →+* D :=
  (sheetSplitData red model κ hκ P σH hP eD dp dn he y hPe hPp hPn ξ Y x₁ x₂ θ' hξ hY hF0 ρ z y₀
    φA hφc hφZ hφW Zp τm hZp hτm hx₁ hx₂ ht).posData.residue

theorem sheetSplitChart_reduce_pos {S : Type} [CommRing S] (φ : D →+* S) (hφ : IsUnit (φ eD)) :
    Spec.map (CommRingCat.ofHom φ) ≫ Spec.map (CommRingCat.ofHom qq) ≫
        sheetSplitChart red model κ hκ P σH hP eD dp dn he y hPe hPp hPn ξ Y x₁ x₂ θ' hξ hY hF hF'
          hF0 ρ z y₀ φA hφc hφZ hφW Zp τm hZp hτm hx₁ hx₂ ht =
      Spec.map (CommRingCat.ofHom φ) ≫
        (Spec.map (CommRingCat.ofHom (sheetSplitResidue red model κ hκ P σH hP eD dp dn he y hPe
          hPp hPn ξ Y x₁ x₂ θ' hξ hY hF0 ρ z y₀ φA hφc hφZ hφW Zp τm hZp hτm hx₁ hx₂ ht)) ≫
          asAffineFibreChart m F hF) ≫ closedFibreInclusion (asStructure O 3 m F hF) := by
  have h1 : IsUnit (φ ((RR).q (SD).e)) := by
    rw [sheetSplitData_e]
    change IsUnit (φ (qq (boundedResidue (v := v) (c := c) (unit := unit) eD)))
    rw [reduce_boundedResidue red model]
    exact hφ
  exact splitChart_reduce_pos hF hF' (SD) φ h1

theorem sheetSplitChart_reduce_neg {S : Type} [CommRing S] (φ : D →+* S)
    (hφ : IsUnit (φ (1 - eD))) :
    Spec.map (CommRingCat.ofHom φ) ≫ Spec.map (CommRingCat.ofHom qq) ≫
        sheetSplitChart red model κ hκ P σH hP eD dp dn he y hPe hPp hPn ξ Y x₁ x₂ θ' hξ hY hF hF'
          hF0 ρ z y₀ φA hφc hφZ hφW Zp τm hZp hτm hx₁ hx₂ ht =
      Spec.map (CommRingCat.ofHom φ) ≫
        (Spec.map (CommRingCat.ofHom κ) ≫ asCuspFibre m F hF hF') ≫
          closedFibreInclusion (asStructure O 3 m F hF) := by
  have h1 : IsUnit (φ (1 - (RR).q (SD).e)) := by
    rw [sheetSplitData_e]
    change IsUnit (φ (1 - qq (boundedResidue (v := v) (c := c) (unit := unit) eD)))
    rw [reduce_boundedResidue red model]
    exact hφ
  exact splitChart_reduce_neg hF hF' (SD) φ h1

/-! ### The residue chart on the `eD` sheet -/

theorem sheetSplit_chartRing_Z :
    (SD).posData.chartRing (algebraMap O[X] (asAffineRing O 3 F) X) =
      boundedResidue (v := v) (c := c) (unit := unit) eD *
        reeBoundedScalar (c := c) (unit := unit) (D := D) (gaussBounded Zp hZp) := by
  apply (RR).lift_eq
  show _ = asAffineLift ((RR).g.comp (RR).ι) ((RR).g (SD).e * (SD).Z) ((RR).g (SD).e * (SD).W)
    (SD).pos_relation (algebraMap O[X] (asAffineRing O 3 F) X)
  rw [← RingHom.comp_apply (asAffineLift _ _ _ _), asAffineLift_base]
  simp only [coe_eval₂RingHom, eval₂_X]
  exact (split_pos_Z (R := RR) (σB := reeBoundedScalar (c := c) (unit := unit) (D := D))
    (P := P) (hP := sheet_hP red model κ hκ P σH hP) (hPe := hPe)
    (hZ := sheet_P_Z red model P σH hP ξ x₁ x₂ hξ ρ z φA hφZ Zp hx₁)).symm

theorem sheetSplit_chartRing_W :
    (SD).posData.chartRing (primeASGenerator 3 F) =
      boundedResidue (v := v) (c := c) (unit := unit) dp +
        boundedResidue (v := v) (c := c) (unit := unit) eD *
          reeBoundedScalar (c := c) (unit := unit) (D := D) (gaussBounded (θ' - cst y₀) ht.le) := by
  apply (RR).lift_eq
  show _ = asAffineLift ((RR).g.comp (RR).ι) ((RR).g (SD).e * (SD).Z) ((RR).g (SD).e * (SD).W)
    (SD).pos_relation (primeASGenerator 3 F)
  rw [asAffineLift_generator]
  exact (split_pos_W (R := RR) (σB := reeBoundedScalar (c := c) (unit := unit) (D := D))
    (P := P) (hP := sheet_hP red model κ hκ P σH hP) (hPe := hPe) (hPp := hPp)
    (hW := sheet_P_W red model P σH hP y Y θ' hY y₀ φA hφW)).symm

theorem sheetSplit_reduce_Z :
    (RR).q ((SD).posData.chartRing (algebraMap O[X] (asAffineRing O 3 F) X)) =
      eD * algebraMap k[X] D (red.reduce (gaussBounded Zp hZp)) := by
  rw [sheetSplit_chartRing_Z, RingHom.map_mul]
  change qq _ * qq _ = _
  rw [reduce_boundedResidue red model, reduce_boundedScalar red model]

theorem sheetSplit_reduce_W :
    (RR).q ((SD).posData.chartRing (primeASGenerator 3 F)) =
      dp + eD * algebraMap k[X] D (red.reduce (gaussBounded (θ' - cst y₀) ht.le)) := by
  rw [sheetSplit_chartRing_W, RingHom.map_add, RingHom.map_mul]
  change qq _ + qq _ * qq _ = _
  rw [reduce_boundedResidue red model, reduce_boundedResidue red model,
    reduce_boundedScalar red model]

end Canonical

end Katz.ComponentModel

#print axioms Katz.ComponentModel.sheetSplitChart_generic
#print axioms Katz.ComponentModel.sheetSplitChart_reduce_pos
#print axioms Katz.ComponentModel.sheetSplitChart_reduce_neg
