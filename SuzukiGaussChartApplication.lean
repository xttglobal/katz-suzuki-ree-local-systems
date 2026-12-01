/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartSpecialization
import SuzukiGeometricResidue
import SuzukiOuterDiscComparison
import Suzuki.SecondIntegralWittPolynomial
import Suzuki.WittCover
import Suzuki.QuadraticWittGeometric

/-! Apply the algebraic chart hypotheses for specialization to the
nonzero stationary discs of the descended Suzuki cover. -/
noncomputable section
namespace Suzuki
open AlgebraicGeometry CategoryTheory Polynomial Ladic
open Katz.GaussChartSpecialization
open scoped TensorProduct

abbrev OuterChartField (n : ℕ) := SecondExtension GeometricConstants n

def outerChartCentre (n : ℕ) (hn : 1 ≤ n) (z : (SuzukiField n)ˣ) : OuterChartField n :=
  (secondParameterUnit n : OuterChartField n) ^ (h n + 1) *
    algebraMap _ (OuterChartField n) (selectedOuterCenter n hn z)

def outerChartScale (n : ℕ) : (OuterChartField n)ˣ := secondParameterUnit n ^ h n

abbrev OuterOriginalAlgebra (n : ℕ) :=
  WittAlgebra (actualDescendedParameterPhase n (secondParameterUnit n ^ D n))

abbrev OuterSpecialAlgebra (n : ℕ) (z : (SuzukiField n)ˣ) :=
  WittAlgebra (originalSuzukiConstantQuadraticPhase n z)

private theorem outerChartCoordinate (n : ℕ) (hn : 1 ≤ n) (z : (SuzukiField n)ˣ) :
    coordinate (originalSuzukiSecondRealValuation n) (outerChartCentre n hn z) (outerChartScale n) =
      (originalSuzukiBoundedChartEmbedding n).comp
        (descendedChartMap n (secondParameterUnit n)
          (algebraMap _ (OuterChartField n) (selectedOuterCenter n hn z))) := by
  unfold coordinate descendedChartMap
  apply congrArg (fun p : (OuterChartField n)[X] =>
    (originalSuzukiBoundedChartEmbedding n).comp ((aeval p).toRingHom))
  let s := secondParameterUnit n
  let a := algebraMap _ (OuterChartField n) (selectedOuterCenter n hn z)
  change C ((s : OuterChartField n) ^ (h n + 1) * a) +
      C ((s : OuterChartField n) ^ h n) * X =
    C ((s : OuterChartField n) ^ (h n + 1)) * (C a + C ((s : OuterChartField n)⁻¹) * X)
  have hs : (s : OuterChartField n) ^ (h n + 1) * (s : OuterChartField n)⁻¹ =
      (s : OuterChartField n) ^ h n := by
    rw [pow_succ, mul_assoc, mul_inv_cancel₀ s.ne_zero, mul_one]
  rw [mul_add, ← C_mul, ← mul_assoc, ← C_mul, hs]

private theorem outerChartConstantModel (n : ℕ) (hn : 1 ≤ n) (z : (SuzukiField n)ˣ) :
    HasConstantModel (originalSuzukiSecondRealValuation n) (originalSuzukiSecondConstantEmbedding n)
      (outerChartCentre n hn z) (outerChartScale n) (OuterOriginalAlgebra n) (OuterSpecialAlgebra n z) := by
  let M := OuterChartField n
  let R := originalSuzukiBoundedChartRing n
  let compare (ι : M[X] →+* R) : Prop :=
    letI : Algebra M[X] R := ι.toAlgebra
    Nonempty ((R ⊗[M[X]] OuterOriginalAlgebra n) ≃ₐ[R]
      (R ⊗[GeometricConstants[X]] OuterSpecialAlgebra n z))
  have h := congrArg compare (outerChartCoordinate n hn z)
  exact h.mpr (selectedOuterDisc_constantPullback n hn z)

private theorem outerChartConstantUnit (n : ℕ) (c : GeometricConstants) (hc : c ≠ 0) :
    originalSuzukiSecondRealValuation n (originalSuzukiSecondConstantEmbedding n c) = 1 := by
  let v := secondValuation GeometricConstants n
  let c' := secondConstantIntegralMap GeometricConstants n c
  have hu : IsUnit c' := (isUnit_iff_ne_zero.mpr hc).map (secondConstantIntegralMap GeometricConstants n)
  have hv : v (originalSuzukiSecondConstantEmbedding n c) = 1 :=
    ((secondValuationRing GeometricConstants n).valuation_eq_one_iff c').mp hu
  exact (Valuation.IsEquiv.eq_one_iff_eq_one (discreteRealValuation_isEquiv v)).mp hv

private theorem outerChartResidueId (n : ℕ) :
    let O := (originalSuzukiSecondRealValuation n).valuationSubring
    ∃ e : GeometricConstants ≃+* IsLocalRing.ResidueField O,
      ∀ x, ∃ hx : originalSuzukiSecondConstantEmbedding n x ∈ O,
        IsLocalRing.residue O ⟨originalSuzukiSecondConstantEmbedding n x, hx⟩ = e x := by
  dsimp only
  have he : (originalSuzukiSecondRealValuation n).valuationSubring =
      secondValuationRing GeometricConstants n :=
    (discreteRealValuation_subring (secondValuation GeometricConstants n)).trans
      (secondValuation_valuationSubring_eq GeometricConstants n)
  rw [he]
  refine ⟨secondResidueEquiv GeometricConstants n (geometricFiniteEmbedding n), fun x => ?_⟩
  exact ⟨(secondConstantIntegralMap GeometricConstants n x).property, rfl⟩

/-- The geometric chart field has the original residue field. Its algebraic
subfield is dense, as for the completed algebraic closure of the chart field. -/
theorem selectedOuterGeometricResidue (n : ℕ)
    {Ω : Type} [Field Ω] [Algebra (OuterChartField n) Ω]
    (vΩ : Valuation Ω NNReal) [(originalSuzukiSecondRealValuation n).HasExtension vΩ]
    (dense : Dense {x : WithAbs (valuationRealAbsoluteValue vΩ) |
      IsAlgebraic (OuterChartField n) x.ofAbs}) :
    ∃ e : GeometricConstants ≃+* IsLocalRing.ResidueField vΩ.valuationSubring,
      ∀ x, ∃ hx : algebraMap (OuterChartField n) Ω (originalSuzukiSecondConstantEmbedding n x)
          ∈ vΩ.valuationSubring,
        IsLocalRing.residue vΩ.valuationSubring
          ⟨algebraMap (OuterChartField n) Ω (originalSuzukiSecondConstantEmbedding n x), hx⟩ = e x := by
  let v := originalSuzukiSecondRealValuation n
  obtain ⟨e, he⟩ := outerChartResidueId n
  letI : IsAlgClosed (IsLocalRing.ResidueField v.valuationSubring) :=
    IsAlgClosed.of_ringEquiv GeometricConstants _ e
  refine ⟨e.trans (residueEquivOfDenseAlgebraic v vΩ dense), fun x => ?_⟩
  obtain ⟨hx, hr⟩ := he x
  let x₀ : v.valuationSubring := ⟨originalSuzukiSecondConstantEmbedding n x, hx⟩
  refine ⟨Valuation.HasExtension.algebraMap_mem_valuationSubring v vΩ x₀, ?_⟩
  change IsLocalRing.residue vΩ.valuationSubring (algebraMap _ _ x₀) =
    residueEquivOfDenseAlgebraic v vΩ dense (e x)
  rw [← hr]
  exact (residueEquivOfDenseAlgebraic_residue v vΩ dense x₀).symm

private theorem outerChartSeparated (n : ℕ) (hn : 1 ≤ n)
    (z w : (SuzukiField n)ˣ) (hne : z ≠ w) :
    originalSuzukiSecondRealValuation n (outerChartScale n : OuterChartField n) <
      originalSuzukiSecondRealValuation n (outerChartCentre n hn z - outerChartCentre n hn w) := by
  let M := OuterChartField n
  let v := secondValuation GeometricConstants n
  let F := FirstExtension GeometricConstants n
  let s : M := algebraMap F M (algebraMap (LaurentSeries GeometricConstants) F
    (localS GeometricConstants))
  let a := algebraMap _ M (selectedOuterCenter n hn z)
  let b := algebraMap _ M (selectedOuterCenter n hn w)
  have hs : (secondParameterUnit n : M) = s := by
    change secondS GeometricConstants n = s
    exact IsScalarTower.algebraMap_apply (LaurentSeries GeometricConstants) F M _
  have hes : 1 < v (s * (a - b)) := by
    by_contra! hle
    have hz : a ∈ selectedOuterDisc n hn v z := by
      change v (s * (a-a)) ≤ 1
      simp
    have hw : a ∈ selectedOuterDisc n hn v w := hle
    exact (Set.disjoint_left.mp (selectedOuterDiscs_disjoint n hn v hne)) hz hw
  apply (Valuation.isEquiv_iff_val_lt_val.mp (discreteRealValuation_isEquiv v)).mp
  change v ((secondParameterUnit n : M) ^ h n) <
    v ((secondParameterUnit n : M) ^ (h n + 1) * a -
      (secondParameterUnit n : M) ^ (h n + 1) * b)
  rw [hs, ← mul_sub, pow_succ, mul_assoc, map_mul]
  have hp : 0 < v (s ^ h n) :=
    v.pos_iff.mpr (pow_ne_zero _ (hs ▸ (secondParameterUnit n).ne_zero))
  simpa only [mul_one] using mul_lt_mul_of_pos_left hes hp

theorem selectedOuterSmoothCharts (n : ℕ) (hn : 1 ≤ n) [Fintype (SuzukiField n)ˣ] :
    SmoothConstantCharts (originalSuzukiSecondRealValuation n) (originalSuzukiSecondConstantEmbedding n)
      (outerChartCentre n hn) (fun _ => outerChartScale n)
      (OuterOriginalAlgebra n) (OuterSpecialAlgebra n) := by
  refine ⟨outerChartConstantUnit n, outerChartResidueId n, inferInstance,
    fun _ => inferInstance, fun _ => inferInstance, ?_,
    outerChartConstantModel n hn, outerChartSeparated n hn⟩
  intro z
  exact quadratic_model_smooth n (geometricFiniteEmbedding n z ^ (e n - 1))

/-- The geometric parameter obtained by scalar extension of the
descended point on the parameter line. -/
def outerChartGeometricParameter (n : ℕ) (Ω : Type) [Field Ω]
    [Algebra (OuterChartField n) Ω] : Ωˣ :=
  Units.map (algebraMap (OuterChartField n) Ω).toMonoidHom (secondParameterUnit n ^ D n)

/-- The geometric generic affine cover is the scalar extension of the
same polynomial algebra used to certify the charts. -/
theorem selectedOuterCover_geometricBaseChange (n : ℕ) (Ω : Type) [Field Ω] [CharP Ω 2]
    [Algebra (OuterChartField n) Ω] :
    letI : Algebra (OuterChartField n)[X] (Polynomial Ω) :=
      (Polynomial.mapRingHom (algebraMap (OuterChartField n) Ω)).toAlgebra
    Nonempty (((Polynomial Ω) ⊗[(OuterChartField n)[X]] OuterOriginalAlgebra n) ≃ₐ[(Polynomial Ω)]
      WittAlgebra (actualDescendedParameterPhase n (outerChartGeometricParameter n Ω))) := by
  let M := OuterChartField n
  let φ := Polynomial.mapRingHom (algebraMap M Ω)
  letI : Algebra M[X] (Polynomial Ω) := φ.toAlgebra
  let t := secondParameterUnit n ^ D n
  have he : W₂.map φ (actualDescendedParameterPhase n t) =
      actualDescendedParameterPhase n (outerChartGeometricParameter n Ω) := by
    change W₂.map φ (actualDescendedParameterPhase n t) =
      actualDescendedParameterPhase n (Units.map (algebraMap M Ω).toMonoidHom t)
    simp only [actualDescendedParameterPhase, map_add, W₂.map_pair,
      map_Q, Polynomial.coe_mapRingHom, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      Polynomial.map_pow, map_zero, Units.coe_map_inv, φ]
    rfl
  let E := wittBaseChangeEquiv (B := (Polynomial Ω)) (actualDescendedParameterPhase n t)
  change Nonempty (((Polynomial Ω) ⊗[M[X]] OuterOriginalAlgebra n) ≃ₐ[(Polynomial Ω)] _)
  rw [← he]
  exact ⟨E⟩

set_option maxHeartbeats 1000000 in
/-- Apply the general chart comparison using the Suzuki affine cover and
its geometric scalar extension. The immersions and the specialization map
are those of the general formal comparison. -/
theorem selectedOuterSpecialization_injective (n : ℕ) (hn : 1 ≤ n)
    [Fintype (SuzukiField n)ˣ] [(originalSuzukiSecondRealValuation n).IsNontrivial]
    {Ω : Type} [Field Ω] [CharP Ω 2] [IsAlgClosed Ω] [Algebra (OuterChartField n) Ω]
    (vΩ : Valuation Ω NNReal) [(originalSuzukiSecondRealValuation n).HasExtension vΩ]
    [CompleteSpace (WithAbs (valuationRealAbsoluteValue vΩ))]
    (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : GeometricConstants)]
    (E : Type) [NormedField E] [NormedAlgebra ℚ_[ℓ] E] [FiniteDimensional ℚ_[ℓ] E]
    {P : Scheme}
    (j : Spec (.of (WittAlgebra (actualDescendedParameterPhase n
      (outerChartGeometricParameter n Ω)))) ⟶ P) [IsOpenImmersion j]
    (p : P ⟶ Spec (.of Ω)) [IsProper p]
    {P₀ : Scheme} (j₀ : Spec (.of (∀ i, OuterSpecialAlgebra n i)) ⟶ P₀)
    [IsOpenImmersion j₀] (p₀ : P₀ ⟶ Spec (.of GeometricConstants)) [IsProper p₀] [Smooth p₀]
    (specialize : CompactHOne E j₀ →ₗ[E] CompactHOne E j)
    (published : SmoothChartHOneStatement
      (v := originalSuzukiSecondRealValuation n) (constants := originalSuzukiSecondConstantEmbedding n)
      (centres := outerChartCentre n hn) (scales := fun _ => outerChartScale n)
      (A := OuterOriginalAlgebra n) (A₀ := OuterSpecialAlgebra n) vΩ ℓ E j p j₀ p₀ specialize)
    (denseAlgebraic : Dense {x : WithAbs (valuationRealAbsoluteValue vΩ) |
      IsAlgebraic (OuterChartField n) x.ofAbs})
    (hOver : j ≫ p = Spec.map (CommRingCat.ofHom
      ((algebraMap (Polynomial Ω) (WittAlgebra (actualDescendedParameterPhase n
        (outerChartGeometricParameter n Ω)))).comp Polynomial.C)))
    (hOver₀ : j₀ ≫ p₀ = Spec.map (CommRingCat.ofHom (RingHom.pi fun i =>
      (algebraMap GeometricConstants[X] (OuterSpecialAlgebra n i)).comp Polynomial.C)))
    (dense : DenseRange j₀) (V : Submodule E (CompactHOne E j₀))
    (hproper : Function.Injective (fun x : V => compactToProperHOne E j₀ x.val)) :
    Function.Injective (fun x : V => specialize x.val) :=
  published (selectedOuterCover_geometricBaseChange n Ω) (selectedOuterSmoothCharts n hn)
    (selectedOuterGeometricResidue n vΩ denseAlgebraic) hOver hOver₀ dense V hproper

end Suzuki
