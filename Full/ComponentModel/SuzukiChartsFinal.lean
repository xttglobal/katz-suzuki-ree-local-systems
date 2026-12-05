/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.SuzukiOtherReduceRing
import Full.ComponentModel.SuzukiCusp
import Full.ComponentModel.SuzukiOwnReduceStatement
import Full.SuzukiEndpoint.ChartSide

/-! # `SuzukiChartsReduce` from the own-disc reduction

* `residue_contraction_ne`: for `j ≠ z`, the residue chart `j` followed by the contraction onto
  `z` is the constant map to the point at infinity.
* `suzukiInfinityPt_eq`: that point is `Spec(ev) ≫ jS`, so `ν₀` sends it into the infinity chart
  (`Nu.jS_nu0`), and the closed-fibre iso sends it into the infinity chart of `𝒞_z`.
* `suzukiChart_reduce_ne`: the reduce identity for `j ≠ z` (both ring maps `R∞ → D_j` kill the
  coordinate and agree on constants, `cusp_ext`).
* `suzukiChartsReduce_of_own : SuzukiOwnReduce → SuzukiChartsReduce`. -/
noncomputable section
namespace Suzuki.ComponentModel.Assembly
open Suzuki Polynomial Ladic Katz.GaussChartSpecialization Katz.ComponentModel Katz.FiniteCoefficients
  CategoryTheory CategoryTheory.Limits AlgebraicGeometry Suzuki.ComponentModel Suzuki.ChartImage
  Suzuki.OuterFourier
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

open private Suzuki.outerResidueUnionOpen Suzuki.outerResidueAffineOpen
  Suzuki.outerResidueAffineOpen_over from SuzukiOuterResidueCompactification

section Point
variable (n : ℕ)

local notation "GC" => GeometricConstants

/-- Evaluation at the point at infinity `(z, W) = (0, 0)` on `D(1 + z)`. -/
def infEval : Nu.LBs GC n →+* GC :=
  IsLocalization.Away.lift (1 + Nu.zB GC n)
    (g := (quadraticInfinityPoint (K := GC) n (0 : GC) 0 (by simp)).toRingHom)
    (by
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, map_one, Nu.zB,
        quadraticInfinityPoint_Z, add_zero]
      exact isUnit_one)

theorem infEval_algebraMap (x : Nu.LB GC n) :
    infEval n (algebraMap (Nu.LB GC n) (Nu.LBs GC n) x) =
      quadraticInfinityPoint (K := GC) n (0 : GC) 0 (by simp) x :=
  IsLocalization.Away.lift_eq _ _ x

theorem infEval_zs : infEval n (Nu.zs GC n) = 0 := by
  rw [Nu.zs, infEval_algebraMap, Nu.zB, quadraticInfinityPoint_Z]

theorem infEval_const (κ : GC) : infEval n (algebraMap GC (Nu.LBs GC n) κ) = κ := by
  rw [IsScalarTower.algebraMap_apply GC (Nu.LB GC n) (Nu.LBs GC n), infEval_algebraMap,
    AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]

theorem suzukiInfinityPt_eq :
    suzukiInfinityPt n = Spec.map (CommRingCat.ofHom (infEval n)) ≫ Nu.jS (K := GC) n := by
  rw [Nu.jS, Nu.iotaS, ← Category.assoc, ← spec_ofHom_comp']
  have h : (infEval n).comp (algebraMap (Nu.LB GC n) (Nu.LBs GC n)) =
      (quadraticInfinityPoint (K := GC) n (0 : GC) 0 (by simp)).toRingHom :=
    RingHom.ext (infEval_algebraMap n)
  rw [h]
  rfl

/-- For `j ≠ z` the residue chart `j`, contracted onto `z`, is the point at infinity. -/
theorem residue_contraction_ne [Fintype (SuzukiField n)ˣ] {j z : (SuzukiField n)ˣ} (hne : j ≠ z) :
    algebraicResidueInclusion (outerResidueOpen n) j ≫ suzukiContraction n z =
      Spec.map (CommRingCat.ofHom ((algebraMap GC[X] (OuterResidueAlgebra n j)).comp C)) ≫
        suzukiInfinityPt n := by
  classical
  have h0 : Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun z => OuterResidueAlgebra n z) j)) =
      Sigma.ι (fun z => Spec (CommRingCat.of (OuterResidueAlgebra n z))) j ≫
        sigmaSpec (fun z => CommRingCat.of (OuterResidueAlgebra n z)) :=
    (ι_sigmaSpec (fun z => CommRingCat.of (OuterResidueAlgebra n z)) j).symm
  have h1 : algebraicResidueInclusion (outerResidueOpen n) j =
      Suzuki.outerResidueAffineOpen n j ≫ Sigma.ι (fun _ : (SuzukiField n)ˣ =>
        quadraticGluedCurve (K := GC) n) j := by
    change Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun z => OuterResidueAlgebra n z) j)) ≫
      outerResidueOpen n = _
    rw [h0, outerResidueOpen, Category.assoc, asIso_inv, IsIso.hom_inv_id_assoc, Suzuki.outerResidueUnionOpen,
      Sigma.ι_desc]
  rw [h1, Category.assoc]
  erw [Katz.ChartModel.ι_componentContraction_ne (residueCurves n) GC (residueStr n)
    (fun _ => suzukiInfinityPt n) hne]
  rw [← Category.assoc]
  erw [Suzuki.outerResidueAffineOpen_over]

end Point

variable (n : ℕ) (hn : 1 ≤ n) [Fintype (SuzukiField n)ˣ]
  {Ω : Type} [Field Ω] [CharP Ω 2] [Algebra (OuterChartField n) Ω]
  (w : Valuation Ω NNReal)
  (extendsValue : ∀ x, w (algebraMap (OuterChartField n) Ω x) =
    originalSuzukiSecondRealValuation n x)
  (dense : Dense {x : WithAbs (valuationRealAbsoluteValue w) |
    IsAlgebraic (OuterChartField n) x.ofAbs})

local notation "GC" => GeometricConstants
local notation "𝒪" => w.valuationSubring
local notation "eR" => suzukiResidueEquiv n w extendsValue dense
local notation "heR" => suzukiResidueEquiv_constants n hn w extendsValue dense
local notation "mz" => suzukiChartModels n hn w extendsValue dense

/-- `ν₀` on the localised chart at infinity. -/
theorem jS_suzukiNu0 (z : (SuzukiField n)ˣ) :
    Nu.jS (K := GC) n ≫ suzukiNu0 n hn w extendsValue dense z =
      Spec.map (CommRingCat.ofHom (Nu.beta n (leafConstant_ne_zero n z) (leaf₀ n z) (leaf₀_eq n z)
        (wittCoverG (leaf₀ n z) (leaf₁ n z)) rfl (compM₀ n hn w extendsValue z)
        (one_le_compM₀ n hn w extendsValue z eR heR) (leaf₀_degree n hn w extendsValue z eR heR)
        (compM₁ n hn w extendsValue z) (h_succ_le_compM₁ n hn w extendsValue z eR heR)
        (wittCoverG' (compM₀ n hn w extendsValue z) (compM₁ n hn w extendsValue z) (leaf₀ n z) (leaf₁ n z))
        (leaf_compat n hn w extendsValue z eR heR))) ≫
      asCoverInfinityChart GC 2 (compM₀ n hn w extendsValue z) (leaf₀ n z)
        (leaf₀_degree n hn w extendsValue z eR heR) (compM₁ n hn w extendsValue z)
        (wittCoverG (leaf₀ n z) (leaf₁ n z))
        (wittCoverG' (compM₀ n hn w extendsValue z) (compM₁ n hn w extendsValue z) (leaf₀ n z) (leaf₁ n z))
        (leaf_compat n hn w extendsValue z eR heR) :=
  Nu.jS_nu0 _ _ _ _ _ _ _ _ _ _ _ _ _

/-- **Reduction of the chart `j ≠ z`.** -/
theorem suzukiChart_reduce_ne
    (deck : quadraticGluedCurve (K := GC) n ≅ quadraticGluedCurve (K := GC) n)
    (hfix : suzukiInfinityPt n ≫ deck.hom = suzukiInfinityPt n)
    {j z : (SuzukiField n)ˣ} (hne : j ≠ z) :
    Spec.map (CommRingCat.ofHom (mz j).reduce) ≫ suzukiChart n hn w extendsValue dense z j =
      (algebraicResidueInclusion (outerResidueOpen n) j ≫ suzukiContraction n z ≫
        deck.hom ≫ suzukiNu0 n hn w extendsValue dense z ≫
          (suzukiClosedFibreIso' n hn w extendsValue dense z).hom) ≫
        closedFibreInclusion (suzukiComponentStructure n hn w extendsValue z) := by
  haveI : IsDomain (OuterSpecialAlgebra n j) := Suzuki.SuzukiEndpoint.outerSpecialAlgebra_isDomain n j
  have hm := one_le_compM₀ n hn w extendsValue z eR heR
  have hd₀ : (compF₀ n hn w extendsValue z).natDegree < 2 * compM₀ n hn w extendsValue z := by
    unfold compM₀ at hm ⊢; omega
  have hd₁ : (compF₁ n hn w extendsValue z).natDegree < 2 * compM₁ n hn w extendsValue z := by
    unfold compM₁; omega
  rw [suzukiChart, dif_neg hne, otherChart, ← Category.assoc, ← spec_ofHom_comp']
  simp only [Category.assoc]
  rw [← Category.assoc (algebraicResidueInclusion _ j), residue_contraction_ne n hne]
  simp only [Category.assoc]
  rw [← Category.assoc (suzukiInfinityPt n), hfix, suzukiInfinityPt_eq]
  simp only [Category.assoc]
  rw [← Category.assoc (Nu.jS n), jS_suzukiNu0]
  simp only [Category.assoc]
  rw [suzukiClosedFibreIso_infinityChart]
  simp only [← Category.assoc, ← spec_ofHom_comp']
  congr 1
  congr 1
  congr 1
  refine cusp_ext _ _ ?_ ?_ ?_ hd₀ hd₁
  · apply RingHom.ext
    intro o
    simp only [RingHom.comp_apply]
    rw [otherReduce_const n hn w extendsValue dense hne o]
    rw [coverBBaseChange, AdjoinRoot.algebraMap_eq, rootMap_of, asInfinityBaseChangeTo_algebraMap,
      Polynomial.map_C, ← AdjoinRoot.algebraMap_eq, Nu.beta_of, Nu.beta₁_of, eval₂_C, infEval_const]
  · rw [RingHom.comp_apply]
    exact otherReduce_coordinate n hn w extendsValue dense hne
  · simp only [RingHom.comp_apply]
    rw [coverBBaseChange, AdjoinRoot.algebraMap_eq, rootMap_of, asInfinityBaseChangeTo_coordinate,
      ← AdjoinRoot.algebraMap_eq, Nu.beta_of]
    erw [Nu.beta₁_of]
    rw [eval₂_X, Nu.wS]
    simp [infEval_zs]

/-- **`SuzukiChartsReduce` from the own-disc reduction.** -/
theorem suzukiChartsReduce_of_own (own : SuzukiOwnReduce) : SuzukiChartsReduce := by
  intro n hn _ Ω _ _ _ _ v _ _ extendsValue dense z
  obtain ⟨deck, hfix, hred⟩ := own n hn v extendsValue dense z
  refine ⟨deck, suzukiChart n hn v extendsValue dense z,
    fun j => suzukiChart_generic_affine n hn v extendsValue dense z j, fun j => ?_⟩
  by_cases h : j = z
  · subst h
    rw [suzukiChart, dif_pos rfl, eqToHom_refl, Category.id_comp]
    exact hred
  · exact suzukiChart_reduce_ne n hn v extendsValue dense deck hfix h

end Suzuki.ComponentModel.Assembly

#print axioms Suzuki.ComponentModel.Assembly.suzukiChart_reduce_ne
#print axioms Suzuki.ComponentModel.Assembly.suzukiChartsReduce_of_own
