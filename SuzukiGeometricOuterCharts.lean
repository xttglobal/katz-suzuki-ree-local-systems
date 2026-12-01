/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGaussChartApplication
import SuzukiGaussScalarExtension
import SuzukiGaussReductionAction

/-! Extend the Suzuki gauges to the completed geometric field. The
scalar extension uses the same isomorphism as the completed model before
extension. -/
noncomputable section
namespace Suzuki
open Polynomial Ladic
open Katz.GaussChartSpecialization
open scoped TensorProduct

variable (n : ℕ) {Ω : Type} [Field Ω] [Algebra (OuterChartField n) Ω]

def outerGeometricConstants : GeometricConstants →+* Ω :=
  (algebraMap (OuterChartField n) Ω).comp (originalSuzukiSecondConstantEmbedding n)

def outerGeometricCentre (hn : 1 ≤ n) (z : (SuzukiField n)ˣ) : Ω :=
  algebraMap (OuterChartField n) Ω (outerChartCentre n hn z)

def outerGeometricScale : Ωˣ :=
  Units.map (algebraMap (OuterChartField n) Ω).toMonoidHom (outerChartScale n)

abbrev OuterGeometricAlgebra (Ω : Type) [Field Ω] [Algebra (OuterChartField n) Ω] :=
  letI : Algebra (OuterChartField n)[X] (Polynomial Ω) :=
    (Polynomial.mapRingHom (algebraMap (OuterChartField n) Ω)).toAlgebra
  (Polynomial Ω) ⊗[(OuterChartField n)[X]] OuterOriginalAlgebra n

variable (w : Valuation Ω NNReal)
    (extendsValue : ∀ x, w (algebraMap (OuterChartField n) Ω x) =
      originalSuzukiSecondRealValuation n x)

abbrev outerGaussScalarMap : originalSuzukiBoundedChartRing n →+* unitGaussCompletion w :=
  gaussCoefficientMap (originalSuzukiSecondRealValuation n) w
    (algebraMap (OuterChartField n) Ω) extendsValue

theorem outerGeometricCoordinate_baseChange (hn : 1 ≤ n) (z : (SuzukiField n)ˣ) :
    (coordinate w (outerGeometricCentre n hn z) (outerGeometricScale n)).comp
        (Polynomial.mapRingHom (algebraMap (OuterChartField n) Ω)) =
      (outerGaussScalarMap n w extendsValue).comp
        (coordinate (originalSuzukiSecondRealValuation n) (outerChartCentre n hn z) (outerChartScale n)) := by
  apply Polynomial.ringHom_ext
  · intro a
    simp [coordinate, gaussCoefficientMap_embedding, Polynomial.algebraMap_eq]
  · simp [coordinate, gaussCoefficientMap_embedding, outerGeometricCentre, outerGeometricScale]

theorem outerGeometricConstants_baseChange :
    (polynomialUnitGaussEmbedding w).comp (Polynomial.mapRingHom (outerGeometricConstants n)) =
      (outerGaussScalarMap n w extendsValue).comp (originalSuzukiConstantChartEmbedding n) := by
  apply RingHom.ext
  intro p
  simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, originalSuzukiConstantChartEmbedding,
    originalSuzukiBoundedChartEmbedding, gaussCoefficientMap_embedding, Polynomial.map_map,
    outerGeometricConstants]

include extendsValue in
set_option maxHeartbeats 1500000 in
/-- The geometric chart comparison is the scalar extension of an explicit
chosen comparison over the common field `M`. -/
def outerGeometricChartEquiv
    (hn : 1 ≤ n) (z : (SuzukiField n)ˣ)
    (chosen : ChartModelEquiv (originalSuzukiSecondRealValuation n)
      (originalSuzukiSecondConstantEmbedding n) (outerChartCentre n hn z) (outerChartScale n)
      (OuterOriginalAlgebra n) (OuterSpecialAlgebra n z)) :
    ChartModelEquiv w (outerGeometricConstants n)
      (outerGeometricCentre n hn z) (outerGeometricScale n)
      (OuterGeometricAlgebra n Ω) (OuterSpecialAlgebra n z) := by
  let B := (OuterChartField n)[X]
  let J := Polynomial Ω
  let D := GeometricConstants[X]
  let Q := originalSuzukiBoundedChartRing n
  let S := unitGaussCompletion w
  let A := OuterOriginalAlgebra n
  let C := OuterSpecialAlgebra n z
  letI aBJ : Algebra B J := (Polynomial.mapRingHom (algebraMap (OuterChartField n) Ω)).toAlgebra
  letI aBQ : Algebra B Q := (coordinate (originalSuzukiSecondRealValuation n)
    (outerChartCentre n hn z) (outerChartScale n)).toAlgebra
  letI aDQ : Algebra D Q := (originalSuzukiConstantChartEmbedding n).toAlgebra
  letI aJS : Algebra J S := (coordinate w (outerGeometricCentre n hn z) (outerGeometricScale n)).toAlgebra
  letI aQS : Algebra Q S := (outerGaussScalarMap n w extendsValue).toAlgebra
  letI aBS : Algebra B S := ((algebraMap J S).comp (algebraMap B J)).toAlgebra
  letI aDS : Algebra D S :=
    ((polynomialUnitGaussEmbedding w).comp (Polynomial.mapRingHom (outerGeometricConstants n))).toAlgebra
  letI : SMul B J := aBJ.toSMul
  letI : SMul B Q := aBQ.toSMul
  letI : SMul D Q := aDQ.toSMul
  letI : SMul J S := aJS.toSMul
  letI : SMul Q S := aQS.toSMul
  letI : SMul B S := aBS.toSMul
  letI : SMul D S := aDS.toSMul
  letI tBJS : @IsScalarTower B J S aBJ.toSMul aJS.toSMul aBS.toSMul := IsScalarTower.of_algebraMap_eq' rfl
  letI tBQS : @IsScalarTower B Q S aBQ.toSMul aQS.toSMul aBS.toSMul :=
    IsScalarTower.of_algebraMap_eq' (outerGeometricCoordinate_baseChange n w extendsValue hn z)
  letI tDQS : @IsScalarTower D Q S aDQ.toSMul aQS.toSMul aDS.toSMul :=
    IsScalarTower.of_algebraMap_eq' (outerGeometricConstants_baseChange n w extendsValue)
  exact (Algebra.TensorProduct.cancelBaseChange B J S S A).trans (extendTensorChart (B := B) (D := D) (R := Q) (S := S) chosen)

variable (σ : Ω ≃+* Ω) (preserves : ∀ x, w (σ x) = w x)
    (fixes : ∀ x, σ (algebraMap (OuterChartField n) Ω x) =
      algebraMap (OuterChartField n) Ω x)

private def outerGeometricPolynomialAut :
    letI : Algebra (OuterChartField n)[X] (Polynomial Ω) :=
      (Polynomial.mapRingHom (algebraMap (OuterChartField n) Ω)).toAlgebra
    Polynomial Ω ≃ₐ[(OuterChartField n)[X]] Polynomial Ω := by
  letI : Algebra (OuterChartField n)[X] (Polynomial Ω) :=
    (Polynomial.mapRingHom (algebraMap (OuterChartField n) Ω)).toAlgebra
  refine { Polynomial.mapEquiv σ with commutes' := fun p => ?_ }
  change (p.map (algebraMap (OuterChartField n) Ω)).map σ.toRingHom = _
  rw [Polynomial.map_map, show σ.toRingHom.comp (algebraMap (OuterChartField n) Ω) =
    algebraMap (OuterChartField n) Ω from RingHom.ext fixes]
  rfl

/-- A geometric field automorphism fixing the splitting field acts on the
coefficient factor of the generic cover. -/
def outerGeometricAmbientAut : OuterGeometricAlgebra n Ω ≃+* OuterGeometricAlgebra n Ω :=
  letI : Algebra (OuterChartField n)[X] (Polynomial Ω) :=
    (Polynomial.mapRingHom (algebraMap (OuterChartField n) Ω)).toAlgebra
  (tensorCoefficientAut (A := OuterOriginalAlgebra n)
    (outerGeometricPolynomialAut n σ fixes)).toRingEquiv

include fixes in
private theorem outerGeometricCoordinate_aut (hn : 1 ≤ n) (z : (SuzukiField n)ˣ) :
    (gaussCoefficientAut w σ preserves).toRingHom.comp
      (coordinate w (outerGeometricCentre n hn z) (outerGeometricScale n)) =
    (coordinate w (outerGeometricCentre n hn z) (outerGeometricScale n)).comp
      (Polynomial.mapEquiv σ).toRingHom := by
  apply Polynomial.ringHom_ext
  · intro x
    simp [coordinate, gaussCoefficientAut_embedding, Polynomial.algebraMap_eq]
  · have hc : σ (outerGeometricCentre n hn z) = outerGeometricCentre n hn z := fixes _
    have hr : σ (outerGeometricScale n (Ω := Ω) : Ω) = (outerGeometricScale n (Ω := Ω) : Ω) := by
      exact fixes (outerChartScale n : OuterChartField n)
    simp [coordinate, gaussCoefficientAut_embedding, hc, hr]

include extendsValue in
set_option maxHeartbeats 1600000 in
/-- The same coefficient action on the ambient affine cover and on each
constant chart is compatible with the geometric gauge. -/
theorem outerGeometricChartAut
    (hn : 1 ≤ n) (z : (SuzukiField n)ˣ)
    (chosen : ChartModelEquiv (originalSuzukiSecondRealValuation n)
      (originalSuzukiSecondConstantEmbedding n) (outerChartCentre n hn z) (outerChartScale n)
      (OuterOriginalAlgebra n) (OuterSpecialAlgebra n z)) :
    let c := outerGeometricCentre n hn z
    let r := outerGeometricScale n (Ω := Ω)
    let A := OuterGeometricAlgebra n Ω
    let S := unitGaussCompletion w
    let j := outerGeometricChartEquiv n w (extendsValue := extendsValue) hn z chosen
    letI : Algebra (Polynomial Ω) S := (coordinate w c r).toAlgebra
    letI : Algebra GeometricConstants[X] S :=
      ((polynomialUnitGaussEmbedding w).comp (Polynomial.mapRingHom (outerGeometricConstants n))).toAlgebra
    ∃ g : finitePullback w c r A ≃+* finitePullback w c r A,
      (∀ x : A, g ((1 : S) ⊗ₜ[Polynomial Ω] x) =
        (1 : S) ⊗ₜ[Polynomial Ω] (outerGeometricAmbientAut n σ fixes x)) ∧
      ∀ x, j (g x) = tensorCoefficientAut
        (gaussCoefficientAutOverSection w σ preserves (outerGeometricConstants n)
          (fun _ => fixes _)) (j x) := by
  let B := (OuterChartField n)[X]
  let J := Polynomial Ω
  let D := GeometricConstants[X]
  let Q := originalSuzukiBoundedChartRing n
  let S := unitGaussCompletion w
  let A := OuterOriginalAlgebra n
  letI aBJ : Algebra B J := (Polynomial.mapRingHom (algebraMap (OuterChartField n) Ω)).toAlgebra
  letI aBQ : Algebra B Q := (coordinate (originalSuzukiSecondRealValuation n)
    (outerChartCentre n hn z) (outerChartScale n)).toAlgebra
  letI aDQ : Algebra D Q := (originalSuzukiConstantChartEmbedding n).toAlgebra
  letI aJS : Algebra J S :=
    (coordinate w (outerGeometricCentre n hn z) (outerGeometricScale n)).toAlgebra
  letI aQS : Algebra Q S := (outerGaussScalarMap n w extendsValue).toAlgebra
  letI aBS : Algebra B S := ((algebraMap J S).comp (algebraMap B J)).toAlgebra
  letI aDS : Algebra D S :=
    ((polynomialUnitGaussEmbedding w).comp (Polynomial.mapRingHom (outerGeometricConstants n))).toAlgebra
  letI : SMul B J := aBJ.toSMul
  letI : SMul B Q := aBQ.toSMul
  letI : SMul D Q := aDQ.toSMul
  letI : SMul J S := aJS.toSMul
  letI : SMul Q S := aQS.toSMul
  letI : SMul B S := aBS.toSMul
  letI : SMul D S := aDS.toSMul
  letI tBJS : @IsScalarTower B J S aBJ.toSMul aJS.toSMul aBS.toSMul := IsScalarTower.of_algebraMap_eq' rfl
  letI tBQS : @IsScalarTower B Q S aBQ.toSMul aQS.toSMul aBS.toSMul :=
    IsScalarTower.of_algebraMap_eq' (outerGeometricCoordinate_baseChange n w extendsValue hn z)
  letI tDQS : @IsScalarTower D Q S aDQ.toSMul aQS.toSMul aDS.toSMul :=
    IsScalarTower.of_algebraMap_eq' (outerGeometricConstants_baseChange n w extendsValue)
  let τ : S ≃ₐ[Q] S := { gaussCoefficientAut w σ preserves with
    commutes' := gaussCoefficientAut_fixes (originalSuzukiSecondRealValuation n) w
      (algebraMap (OuterChartField n) Ω) extendsValue σ preserves fixes }
  let σJ := outerGeometricPolynomialAut n σ fixes
  let C := Algebra.TensorProduct.cancelBaseChange B J S S A
  let g := C.toRingEquiv.trans ((tensorCoefficientAut (τ.restrictScalars B)).toRingEquiv.trans
    C.symm.toRingEquiv)
  refine ⟨g, ?_, ?_⟩
  · intro x
    apply C.injective
    change C (C.symm (tensorCoefficientAut (τ.restrictScalars B) (C ((1 : S) ⊗ₜ[J] x)))) =
      C ((1 : S) ⊗ₜ[J] (tensorCoefficientAut σJ x))
    rw [AlgEquiv.apply_symm_apply, cancelBaseChange_restrict, cancelBaseChange_restrict]
    apply tensorCoefficientAut_natural
    apply AlgHom.ext
    intro p
    exact RingHom.congr_fun (outerGeometricCoordinate_aut n w σ preserves fixes hn z) p
  · intro x
    let Y := OuterSpecialAlgebra n z
    let e := @extendTensorChart B D Q S A Y _ _ _ _ _ _
      aBQ aDQ aBS aDS aQS tBQS tDQS _ _ chosen
    let τD := gaussCoefficientAutOverSection w σ preserves (outerGeometricConstants n) (fun _ => fixes _)
    change e (C (C.symm (tensorCoefficientAut (τ.restrictScalars B) (C x)))) =
      tensorCoefficientAut τD (e (C x))
    rw [AlgEquiv.apply_symm_apply]
    exact @extendTensorChart_coefficientAut B D Q S A Y _ _ _ _ _ _
      aBQ aDQ aBS aDS aQS tBQS tDQS _ _ chosen τ (C x)

def selectedOuterChartEquiv [Fintype (SuzukiField n)ˣ] (hn : 1 ≤ n) (z : (SuzukiField n)ˣ) :
    ChartModelEquiv (originalSuzukiSecondRealValuation n) (originalSuzukiSecondConstantEmbedding n)
      (outerChartCentre n hn z) (outerChartScale n)
      (OuterOriginalAlgebra n) (OuterSpecialAlgebra n z) :=
  Classical.choice ((selectedOuterSmoothCharts n hn).model z)

section Canonical

variable [Fintype (SuzukiField n)ˣ]
    (hn : 1 ≤ n)
    (chosen : ∀ z : (SuzukiField n)ˣ, ChartModelEquiv (originalSuzukiSecondRealValuation n)
      (originalSuzukiSecondConstantEmbedding n) (outerChartCentre n hn z) (outerChartScale n)
      (OuterOriginalAlgebra n) (OuterSpecialAlgebra n z))

include extendsValue hn in
theorem outerGeometricConstants_unit (x : GeometricConstants) (hx : x ≠ 0) :
    w (outerGeometricConstants n x) = 1 :=
  (extendsValue _).trans ((selectedOuterSmoothCharts n hn).constantsUnit x hx)

include extendsValue chosen in
set_option maxHeartbeats 1300000 in
theorem outerGeometricSmoothCharts
    (dense : Dense {x : WithAbs (valuationRealAbsoluteValue w) |
      IsAlgebraic (OuterChartField n) x.ofAbs}) :
    SmoothConstantCharts w (outerGeometricConstants n)
      (outerGeometricCentre n hn) (fun _ => outerGeometricScale n)
      (OuterGeometricAlgebra n Ω) (OuterSpecialAlgebra n) := by
  let v := originalSuzukiSecondRealValuation n
  letI : v.HasExtension w := ⟨fun x y => by
    change v x ≤ v y ↔ w (algebraMap (OuterChartField n) Ω x) ≤
      w (algebraMap (OuterChartField n) Ω y)
    rw [extendsValue, extendsValue]⟩
  letI : Algebra (OuterChartField n)[X] (Polynomial Ω) :=
    (Polynomial.mapRingHom (algebraMap (OuterChartField n) Ω)).toAlgebra
  let h := selectedOuterSmoothCharts n hn
  refine ⟨outerGeometricConstants_unit n w extendsValue hn, selectedOuterGeometricResidue n w dense,
    inferInstance, h.residueFree, h.residueFinite, h.residueSmooth,
    fun z => ⟨outerGeometricChartEquiv n w (extendsValue := extendsValue) hn z (chosen z)⟩, ?_⟩
  intro i j hij
  change w (algebraMap (OuterChartField n) Ω (outerChartScale n : OuterChartField n)) <
    w (algebraMap (OuterChartField n) Ω (outerChartCentre n hn i) -
      algebraMap (OuterChartField n) Ω (outerChartCentre n hn j))
  rw [← map_sub, extendsValue, extendsValue]
  exact h.separated i j hij

def outerGeometricGaussReduction
    (dense : Dense {x : WithAbs (valuationRealAbsoluteValue w) |
      IsAlgebraic (OuterChartField n) x.ofAbs}) :
    GaussSectionReduction w (outerGeometricConstants n)
      (outerGeometricSmoothCharts n w extendsValue hn chosen dense).constantsUnit :=
  let chart := outerGeometricSmoothCharts n w extendsValue hn chosen dense
  gaussSectionReductionOfResidue w (outerGeometricConstants n) chart.constantsUnit
    (Classical.choose chart.residueId) (Classical.choose_spec chart.residueId)

include σ preserves fixes in
set_option maxHeartbeats 1400000 in
/-- The constant-model transition for inertia over the common field. Its
ambient action is the scalar action, and its action on the product of the
residue algebras is the identity. -/
def outerGeometricInertiaTransition
    (dense : Dense {x : WithAbs (valuationRealAbsoluteValue w) |
      IsAlgebraic (OuterChartField n) x.ofAbs}) :
    ChartModelTransition (fun i => canonicalChartModel w (outerGeometricConstants n)
      (outerGeometricCentre n hn i) (outerGeometricScale n)
      (OuterGeometricAlgebra n Ω) (OuterSpecialAlgebra n i)
      (outerGeometricSmoothCharts n w extendsValue hn chosen dense).constantsUnit
      (outerGeometricGaussReduction n w extendsValue hn chosen dense)
      (outerGeometricChartEquiv n w (extendsValue := extendsValue) hn i (chosen i))) := by
  let E (i : (SuzukiField n)ˣ) := outerGeometricChartEquiv n w (extendsValue := extendsValue) hn i (chosen i)
  let τ (i : (SuzukiField n)ˣ) :=
    Classical.choose (outerGeometricChartAut n w (extendsValue := extendsValue) σ preserves fixes hn i (chosen i))
  have ht (i : (SuzukiField n)ˣ) :=
    Classical.choose_spec (outerGeometricChartAut n w (extendsValue := extendsValue) σ preserves fixes hn i (chosen i))
  refine constantModelTransition w σ preserves (outerGeometricConstants n) _
    (fun _ => fixes _) (outerGeometricGaussReduction n w extendsValue hn chosen dense)
    E (outerGeometricAmbientAut n σ fixes) τ ?_ (fun i => (ht i).2)
  intro i x
  exact (ht i).1 x

theorem outerGeometricInertiaTransition_residual
    (dense : Dense {x : WithAbs (valuationRealAbsoluteValue w) |
      IsAlgebraic (OuterChartField n) x.ofAbs}) :
    (outerGeometricInertiaTransition n w extendsValue (σ := σ) (preserves := preserves) (fixes := fixes) hn chosen dense).residual =
      RingEquiv.refl _ := rfl

theorem outerGeometricInertiaTransition_ambient
    (dense : Dense {x : WithAbs (valuationRealAbsoluteValue w) |
      IsAlgebraic (OuterChartField n) x.ofAbs}) :
    (outerGeometricInertiaTransition n w extendsValue (σ := σ) (preserves := preserves) (fixes := fixes) hn chosen dense).ambient =
      outerGeometricAmbientAut n σ fixes := rfl

end Canonical

end Suzuki
