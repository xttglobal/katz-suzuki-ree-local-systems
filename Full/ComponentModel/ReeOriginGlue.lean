/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.ReeOriginGeneric

/-! # Ree charts: gluing the origin chart maps to `Q ⟶ asModel`

The overlap map `ψ : asOverlapRing → OverlapAlgebra` is `T ↦ σ T`, `W ↦ Y`; it
intertwines the two chart maps of `ReeOriginGeneric` with the overlap maps of
both gluings, so the chart maps descend to `originGeneric : Q ⟶ asModel`.
-/

noncomputable section
namespace Ree.ComponentModel
open Polynomial Ladic CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Katz.ComponentModel Ree.InfinityChart
open scoped TensorProduct LaurentPolynomial
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option quotPrecheck false

section Values
variable {O : Type} [CommRing O] [Nontrivial O] {m : ℕ} {F : O[X]}

theorem asAffineOverlap_base :
    (asAffineOverlap (O := O) (p := 3) (F := F)).comp (algebraMap O[X] (asAffineRing O 3 F)) =
      (algebraMap O[T;T⁻¹] (asOverlapRing O 3 F)).comp (asOpposite O) := by
  letI := (asOpposite O).toAlgebra
  letI : Module O[X] O[T;T⁻¹] := Algebra.toModule
  apply RingHom.ext
  intro q
  change (asAffineTensorEquiv (O := O) (p := 3) (F := F))
      (Algebra.TensorProduct.includeRight (algebraMap O[X] (asAffineRing O 3 F) q)) = _
  rw [AlgHom.commutes]
  change (asAffineTensorEquiv (O := O) (p := 3) (F := F))
      (algebraMap O[T;T⁻¹] (O[T;T⁻¹] ⊗[O[X]] asAffineRing O 3 F) (asOpposite O q)) = _
  exact (asAffineTensorEquiv (O := O) (p := 3) (F := F)).commutes _

theorem asAffineOverlap_generator :
    asAffineOverlap (O := O) (p := 3) (F := F) (primeASGenerator 3 F) =
      primeASGenerator 3 (asOpposite O F) := by
  letI := (asOpposite O).toAlgebra
  letI : Module O[X] O[T;T⁻¹] := Algebra.toModule
  exact primeASTensorForward_generator 3 (B := O[T;T⁻¹]) F

theorem asInfinityOverlap_base (hF : F.natDegree ≤ 3 * m) :
    (asInfinityOverlap hF).comp (algebraMap O[X] (asInfinityRing O 3 m F)) =
      (algebraMap O[T;T⁻¹] (asOverlapRing O 3 F)).comp (asLaurent O) := by
  letI := (asLaurent O).toAlgebra
  letI : Module O[X] O[T;T⁻¹] := Algebra.toModule
  apply RingHom.ext
  intro q
  change (asInfinityTensorEquiv hF)
      (Algebra.TensorProduct.includeRight (algebraMap O[X] (asInfinityRing O 3 m F) q)) = _
  rw [AlgHom.commutes]
  change (asInfinityTensorEquiv hF)
      (algebraMap O[T;T⁻¹] (O[T;T⁻¹] ⊗[O[X]] asInfinityRing O 3 m F) (asLaurent O q)) = _
  exact (asInfinityTensorEquiv hF).commutes _

theorem asInfinityOverlap_root (hF : F.natDegree ≤ 3 * m) :
    asInfinityOverlap hF (AdjoinRoot.root (asInfinityPolynomial O 3 m F)) =
      primeASGenerator 3 (asOpposite O F) *
        algebraMap O[T;T⁻¹] (asOverlapRing O 3 F) (LaurentPolynomial.T m) := by
  letI := (asLaurent O).toAlgebra
  letI : Module O[X] O[T;T⁻¹] := Algebra.toModule
  change (asInfinityTensorEquiv hF) (1 ⊗ₜ[O[X]] AdjoinRoot.root (asInfinityPolynomial O 3 m F)) = _
  rw [asInfinityTensorEquiv, AlgEquiv.trans_apply, InfinityChart.rootBaseChange_root,
    AlgEquiv.trans_apply]
  show (scaledASEquiv 3 (asOpposite O F) (asScale O m)) ((AdjoinRoot.algEquivOfEq O[T;T⁻¹]
      ((asInfinityPolynomial O 3 m F).map (asLaurent O)) _ (asInfinityPolynomial_laurent hF))
      (AdjoinRoot.root ((asInfinityPolynomial O 3 m F).map (asLaurent O)))) = _
  rw [AdjoinRoot.algEquivOfEq_root]
  exact scaledASForward_root 3 (asOpposite O F) (asScale O m)

end Values

section QValues
variable {K : Type} [Field K] [CharP K 3]

theorem affineOverlapMap_generator (n : ℕ) (s : K) :
    affineOverlapMap n s (primeASGenerator 3 (quadraticLocalCubicPhase n s)) =
      primeASGenerator 3 (oppositePhase n s) := by
  letI := (oppositeCoordinate (K := K)).toAlgebra
  letI : Module K[X] K[T;T⁻¹] := Algebra.toModule
  exact primeASTensorForward_generator 3 (B := K[T;T⁻¹]) (quadraticLocalCubicPhase n s)

theorem infinityOverlapMap_root (n : ℕ) (s : K) (hs : s ≠ 0) :
    infinityOverlapMap n s hs (AdjoinRoot.root (equation n s)) =
      algebraMap K[T;T⁻¹] (OverlapAlgebra n s) (LaurentPolynomial.T (scaleExponent n)) *
        primeASGenerator 3 (oppositePhase n s) :=
  tensorOverlapEquiv_root n s hs

end QValues

section OriginGlue
variable {L Γ : Type} [Field L] [CharP L 3] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation L Γ) (n : ℕ) (s : L)

local notation "O" => v.valuationSubring
local notation "σ" => zeroQuadraticChartXScale n s
local notation "M" => scaleExponent n
set_option hygiene false in
local notation "F₀" => originModelPhaseO v n s hs hvs

theorem originModel_hF (hs : s ≠ 0) (hvs : 1 < v s) : (F₀).natDegree ≤ 3 * M :=
  originModelPhase_natDegree_le_three v n s hs hvs

/-- The unit `σ T` of `L[T;T⁻¹]`. -/
def originLaurentUnit (hs : s ≠ 0) : (L[T;T⁻¹])ˣ where
  val := LaurentPolynomial.C (σ) * LaurentPolynomial.T 1
  inv := LaurentPolynomial.C (σ)⁻¹ * LaurentPolynomial.T (-1)
  val_inv := by
    rw [mul_mul_mul_comm, ← map_mul, mul_inv_cancel₀ (originScale_ne_zero n s hs),
      ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, map_one, one_mul]
  inv_val := by
    rw [mul_mul_mul_comm, ← map_mul, inv_mul_cancel₀ (originScale_ne_zero n s hs),
      ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero, map_one, one_mul]

/-- `O[T;T⁻¹] → L[T;T⁻¹]`, `T ↦ σ T`. -/
def originLaurentBase (hs : s ≠ 0) : O[T;T⁻¹] →+* L[T;T⁻¹] :=
  LaurentPolynomial.eval₂ ((LaurentPolynomial.C : L →+* L[T;T⁻¹]).comp v.valuationSubring.subtype)
    (originLaurentUnit n s hs)

theorem originLaurentBase_opposite (hs : s ≠ 0) :
    (originLaurentBase v n s hs).comp (asOpposite O) =
      (oppositeCoordinate (K := L)).comp (originAffineBase v n s) := by
  apply Polynomial.ringHom_ext
  · intro a
    simp [originLaurentBase, asOpposite, oppositeCoordinate, originAffineBase]
  · simp only [RingHom.comp_apply, asOpposite, originLaurentBase, originAffineBase,
      Polynomial.coe_eval₂RingHom, eval₂_X, Polynomial.coe_compRingHom, Polynomial.coe_mapRingHom,
      Polynomial.map_X, X_comp, oppositeCoordinate, eval₂_mul, eval₂_C]
    rw [show (-1 : ℤ) = -((1 : ℕ) : ℤ) by norm_num, LaurentPolynomial.eval₂_T_neg_n, pow_one]
    rfl

theorem originLaurentBase_laurent (hs : s ≠ 0) :
    (originLaurentBase v n s hs).comp (asLaurent O) =
      (laurentCoordinate (K := L)).comp (originInfinityBase v n s) := by
  apply Polynomial.ringHom_ext
  · intro a
    simp [originLaurentBase, asLaurent, laurentCoordinate, originInfinityBase]
  · simp only [RingHom.comp_apply, asLaurent, originLaurentBase, originInfinityBase,
      Polynomial.coe_eval₂RingHom, eval₂_X, Polynomial.coe_compRingHom, Polynomial.coe_mapRingHom,
      Polynomial.map_X, X_comp, laurentCoordinate, eval₂_mul, eval₂_C]
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) by norm_num, LaurentPolynomial.eval₂_T_n, pow_one]
    rfl

theorem originLaurentBase_phase (hs : s ≠ 0) (hvs : 1 < v s) :
    originLaurentBase v n s hs (asOpposite O (F₀)) = oppositePhase n s := by
  have h := RingHom.congr_fun (originLaurentBase_opposite v n s hs) (F₀)
  simp only [RingHom.comp_apply] at h
  rw [h, originAffineBase_phase v n s hs hvs]
  rfl

/-- The overlap map `ψ`. -/
def originOverlapMap (hs : s ≠ 0) (hvs : 1 < v s) :
    asOverlapRing O 3 (F₀) →+* OverlapAlgebra n s :=
  AdjoinRoot.lift ((algebraMap L[T;T⁻¹] (OverlapAlgebra n s)).comp (originLaurentBase v n s hs))
    (primeASGenerator 3 (oppositePhase n s)) (by
      have h := primeASPolynomial_eval₂ 3
        ((algebraMap L[T;T⁻¹] (OverlapAlgebra n s)).comp (originLaurentBase v n s hs))
        (asOpposite O (F₀)) (primeASGenerator 3 (oppositePhase n s))
      rw [h, RingHom.comp_apply, originLaurentBase_phase v n s hs hvs, primeASGenerator_equation,
        sub_self])

theorem originOverlapMap_base (hs : s ≠ 0) (hvs : 1 < v s) :
    (originOverlapMap v n s hs hvs).comp (algebraMap O[T;T⁻¹] (asOverlapRing O 3 (F₀))) =
      (algebraMap L[T;T⁻¹] (OverlapAlgebra n s)).comp (originLaurentBase v n s hs) := by
  apply RingHom.ext
  intro q
  unfold originOverlapMap; simp only [RingHom.comp_apply, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]

theorem originAffineMap_base (hs : s ≠ 0) (hvs : 1 < v s) :
    (originAffineMap v n s hs hvs).comp (algebraMap O[X] (asAffineRing O 3 (F₀))) =
      (algebraMap L[X] (QuadraticLocalCurveAlgebra n s)).comp (originAffineBase v n s) := by
  apply RingHom.ext
  intro q
  unfold originAffineMap; simp only [RingHom.comp_apply, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]

theorem originInfinityMap_base (hs : s ≠ 0) (hvs : 1 < v s) :
    (originInfinityMap v n s hs hvs).comp (algebraMap O[X] (asInfinityRing O 3 M (F₀))) =
      (algebraMap L[X] (CoordinateAlgebra n s)).comp (originInfinityBase v n s) := by
  apply RingHom.ext
  intro q
  unfold originInfinityMap; simp only [RingHom.comp_apply, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]

theorem originOverlap_affine (hs : s ≠ 0) (hvs : 1 < v s) :
    (originOverlapMap v n s hs hvs).comp asAffineOverlap =
      (affineOverlapMap n s).comp (originAffineMap v n s hs hvs) := by
  apply adjoinRoot_ringHom_ext
  · change ((originOverlapMap v n s hs hvs).comp asAffineOverlap).comp
        (algebraMap O[X] (asAffineRing O 3 (F₀))) =
      ((affineOverlapMap n s).comp (originAffineMap v n s hs hvs)).comp
        (algebraMap O[X] (asAffineRing O 3 (F₀)))
    apply RingHom.ext
    intro q
    have a1 := RingHom.congr_fun (asAffineOverlap_base (F := F₀)) q
    have a2 := RingHom.congr_fun (originOverlapMap_base v n s hs hvs) (asOpposite O q)
    have a3 := RingHom.congr_fun (originAffineMap_base v n s hs hvs) q
    have a4 := RingHom.congr_fun (affineOverlapMap_base n s) (originAffineBase v n s q)
    have a5 := RingHom.congr_fun (originLaurentBase_opposite v n s hs) q
    simp only [RingHom.comp_apply] at a1 a2 a3 a4 a5 ⊢
    rw [a1, a2, a3, a4, a5]
  · change originOverlapMap v n s hs hvs (asAffineOverlap (primeASGenerator 3 (F₀))) =
      affineOverlapMap n s (originAffineMap v n s hs hvs (primeASGenerator 3 (F₀)))
    rw [asAffineOverlap_generator]
    have e1 : originAffineMap v n s hs hvs (primeASGenerator 3 (F₀)) =
        primeASGenerator 3 (quadraticLocalCubicPhase n s) := by unfold originAffineMap; exact AdjoinRoot.lift_root _
    have e2 : originOverlapMap v n s hs hvs (primeASGenerator 3 (asOpposite O (F₀))) =
        primeASGenerator 3 (oppositePhase n s) := by unfold originOverlapMap; exact AdjoinRoot.lift_root _
    rw [e1, e2, affineOverlapMap_generator]

theorem originLaurentBase_T (hs : s ≠ 0) :
    originLaurentBase v n s hs (LaurentPolynomial.T M) =
      laurentCoordinate (C ((σ) ^ M)) * LaurentPolynomial.T M := by
  rw [originLaurentBase, LaurentPolynomial.eval₂_T_n]
  simp only [originLaurentUnit, laurentCoordinate, Polynomial.coe_eval₂RingHom, eval₂_C,
    mul_pow, LaurentPolynomial.T_pow, map_pow, mul_one]

theorem originOverlap_infinity (hs : s ≠ 0) (hvs : 1 < v s) :
    (originOverlapMap v n s hs hvs).comp (asInfinityOverlap (originModel_hF v n s hs hvs)) =
      (infinityOverlapMap n s hs).comp (originInfinityMap v n s hs hvs) := by
  apply adjoinRoot_ringHom_ext
  · change ((originOverlapMap v n s hs hvs).comp (asInfinityOverlap _)).comp
        (algebraMap O[X] (asInfinityRing O 3 M (F₀))) =
      ((infinityOverlapMap n s hs).comp (originInfinityMap v n s hs hvs)).comp
        (algebraMap O[X] (asInfinityRing O 3 M (F₀)))
    apply RingHom.ext
    intro q
    have a1 := RingHom.congr_fun (asInfinityOverlap_base (originModel_hF v n s hs hvs)) q
    have a2 := RingHom.congr_fun (originOverlapMap_base v n s hs hvs) (asLaurent O q)
    have a3 := RingHom.congr_fun (originInfinityMap_base v n s hs hvs) q
    have a4 := RingHom.congr_fun (infinityOverlapMap_base n s hs) (originInfinityBase v n s q)
    have a5 := RingHom.congr_fun (originLaurentBase_laurent v n s hs) q
    simp only [RingHom.comp_apply] at a1 a2 a3 a4 a5 ⊢
    rw [a1, a2, a3, a4, a5]
  · change originOverlapMap v n s hs hvs (asInfinityOverlap _ (AdjoinRoot.root _)) =
      infinityOverlapMap n s hs (originInfinityMap v n s hs hvs (AdjoinRoot.root _))
    rw [asInfinityOverlap_root]
    have e1 : originInfinityMap v n s hs hvs (AdjoinRoot.root (asInfinityPolynomial O 3 M (F₀))) =
        algebraMap L[X] (CoordinateAlgebra n s) (C ((σ) ^ M)) * AdjoinRoot.root (equation n s) :=
      by unfold originInfinityMap; exact AdjoinRoot.lift_root _
    have e2 : originOverlapMap v n s hs hvs (primeASGenerator 3 (asOpposite O (F₀))) =
        primeASGenerator 3 (oppositePhase n s) := by unfold originOverlapMap; exact AdjoinRoot.lift_root _
    have e3 := RingHom.congr_fun (originOverlapMap_base v n s hs hvs) (LaurentPolynomial.T M)
    have e4 := RingHom.congr_fun (infinityOverlapMap_base n s hs) (C ((σ) ^ M))
    simp only [RingHom.comp_apply] at e3 e4
    rw [map_mul, e2, e1, map_mul, e3, e4, infinityOverlapMap_root, originLaurentBase_T, map_mul]
    ring

/-- **The generic map of the origin component model** `Q ⟶ asModel O 3 M F₀`. -/
def originGeneric (hs : s ≠ 0) (hvs : 1 < v s) :
    gluedCurve n s hs ⟶ asModel O 3 M (F₀) (originModel_hF v n s hs hvs) :=
  pushout.desc
    (Spec.map (CommRingCat.ofHom (originAffineMap v n s hs hvs)) ≫
      asAffineChart O 3 M (F₀) (originModel_hF v n s hs hvs))
    (Spec.map (CommRingCat.ofHom (originInfinityMap v n s hs hvs)) ≫
      asInfinityChart O 3 M (F₀) (originModel_hF v n s hs hvs)) (by
      have ha : Spec.map (CommRingCat.ofHom (affineOverlapMap n s)) ≫
          Spec.map (CommRingCat.ofHom (originAffineMap v n s hs hvs)) =
          Spec.map (CommRingCat.ofHom (originOverlapMap v n s hs hvs)) ≫
            Spec.map (CommRingCat.ofHom (asAffineOverlap (p := 3) (F := F₀))) := by
        rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
          ← CommRingCat.ofHom_comp, originOverlap_affine]
      have hi : Spec.map (CommRingCat.ofHom (infinityOverlapMap n s hs)) ≫
          Spec.map (CommRingCat.ofHom (originInfinityMap v n s hs hvs)) =
          Spec.map (CommRingCat.ofHom (originOverlapMap v n s hs hvs)) ≫
            Spec.map (CommRingCat.ofHom (asInfinityOverlap (originModel_hF v n s hs hvs))) := by
        rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
          ← CommRingCat.ofHom_comp, originOverlap_infinity]
      have hc := asCharts_agree O 3 M (F₀) (originModel_hF v n s hs hvs)
      simp only [asToAffine, asToInfinity] at hc
      show Spec.map (CommRingCat.ofHom (affineOverlapMap n s)) ≫
          Spec.map (CommRingCat.ofHom (originAffineMap v n s hs hvs)) ≫
            asAffineChart O 3 M (F₀) (originModel_hF v n s hs hvs) =
        Spec.map (CommRingCat.ofHom (infinityOverlapMap n s hs)) ≫
          Spec.map (CommRingCat.ofHom (originInfinityMap v n s hs hvs)) ≫
            asInfinityChart O 3 M (F₀) (originModel_hF v n s hs hvs)
      rw [← Category.assoc, ha, Category.assoc, hc, ← Category.assoc, ← hi, Category.assoc])

theorem originGeneric_affine (hs : s ≠ 0) (hvs : 1 < v s) :
    affineInclusion n s hs ≫ originGeneric v n s hs hvs =
      Spec.map (CommRingCat.ofHom (originAffineMap v n s hs hvs)) ≫
        asAffineChart O 3 M (F₀) (originModel_hF v n s hs hvs) :=
  pushout.inl_desc _ _ _

theorem originGeneric_infinity (hs : s ≠ 0) (hvs : 1 < v s) :
    infinityInclusion n s hs ≫ originGeneric v n s hs hvs =
      Spec.map (CommRingCat.ofHom (originInfinityMap v n s hs hvs)) ≫
        asInfinityChart O 3 M (F₀) (originModel_hF v n s hs hvs) :=
  pushout.inr_desc _ _ _

end OriginGlue

#print axioms originGeneric

end Ree.ComponentModel
