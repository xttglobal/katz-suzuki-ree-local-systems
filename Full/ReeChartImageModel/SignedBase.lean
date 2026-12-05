/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ReeChartImageModel.ContractingModel
import Full.Mathlib.FiniteHenselian
import GaussChartFlatness

/-! # The intended base: the valuation ring of `L₁`

The BLOCKED `SignedContractingModelExists` leaves the Henselian base open. This
file fixes the intended one and its structure maps, and shows that a model over
it suffices:

* `signedValuationRing_henselian`: `O_{L₁} = v₁.valuationSubring` is a
  Henselian local ring (`LaurentComp.henselian_of_complete`, since `L₁` is
  complete);
* `boundedBase`: the coefficient map `O_L → B = O_L⟨Z⟩ ⊗_{k[Z]} D` of a bounded
  constant chart ring;
* `SignedContractingModelOverO`: a contracting model over `O_{L₁}` whose maps
  from `Q` and from the bounded chart rings lie over the canonical maps
  `Q → Spec L₁ → Spec O_{L₁}` and `Spec B_i → Spec O_{L₁}`;
* `signedContractingModelExists_of_overO`: such a model gives
  `SignedContractingModelExists`.
-/
noncomputable section
namespace Katz.GaussChartSpecialization
open Ladic Polynomial
open scoped TensorProduct
variable {L k : Type} [Field L] [Field k]

/-- The coefficient map from the valuation ring into a bounded constant chart
ring `O⟨Z⟩ ⊗_{k[Z]} D`. -/
def boundedBase (v : Valuation L NNReal) (constants : k →+* L)
    (constantsUnit : ∀ x : k, x ≠ 0 → v (constants x) = 1)
    (A₀ : Type) [CommRing A₀] [Algebra k[X] A₀] :
    v.valuationSubring →+* boundedConstantPullback v constants constantsUnit A₀ := by
  letI : Algebra k[X] (integralGauss v) := (integralGaussConstants v constants constantsUnit).toAlgebra
  exact (Algebra.TensorProduct.includeLeftRingHom).comp (integralGaussCoefficient v)

end Katz.GaussChartSpecialization

namespace Ree.ChartImageModel
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Katz.GaussChartSpecialization
  Ree.ChartImage
set_option autoImplicit false

variable {I A : Type} [CommRing A] {T B D : I → Type}
  [(i : I) → CommRing (T i)] [(i : I) → CommRing (B i)] [(i : I) → CommRing (D i)]
  {m : ∀ i, ChartModelAlgebras A (T i) (B i) (D i)}
  {P₀ Q : Scheme.{0}} {j₀ : Spec (CommRingCat.of (∀ i, D i)) ⟶ P₀}
  {j₁ : Spec (CommRingCat.of A) ⟶ Q}
  {G : Type} {E : G → Scheme.{0}} {κ : ∀ k, P₀ ⟶ E k}

theorem nonempty_contractingChartModel {Base : Type} [CommRing Base] [HenselianLocalRing Base]
    {q : Q ⟶ Spec (CommRingCat.of Base)} {b : ∀ i, Spec (CommRingCat.of (B i)) ⟶ Spec (CommRingCat.of Base)}
    (piece : ChartModelPiece m j₁ Base q b) (c : ∀ k, closedFibre piece.structureMap ⟶ E k)
    (hc : ∀ i k, piece.residueChart i ≫ c k = algebraicResidueInclusion j₀ i ≫ κ k) :
    Nonempty (ContractingChartModel m j₀ j₁ E κ) :=
  ⟨⟨Base, q, b, piece, c, hc⟩⟩

end Ree.ChartImageModel

namespace Ree.RationalEquationField
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Ladic Katz Katz.FiniteCoefficients
  Katz.GaussChartSpecialization Ree.LaurentTower Ree.ChartImageModel Ree.ChartImage
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000
variable {n : ℕ} (hn : 1 ≤ n) (std : LaurentCompletionTheory)
local notation "k₀" => LaurentTower.Constants n
local notation "L₁" => (reeSignedCompletion hn std).L
local notation "v₁" => (reeSignedCompletion hn std).v
local notation "O₁" => (reeSignedCompletion hn std).v.valuationSubring
local notation "sv" => signedChartCompleteUnit hn (reeSignedCompletion hn std).embed
local notation "m" => signedCompletedChartModels hn std
local notation "j₀" => reeResidueOpen n k₀
local notation "j₁" => originalGeometryFibreOpen n (sv : L₁) (sv).ne_zero

/-- The valuation ring of the complete field `L₁` is Henselian. -/
instance signedValuationRing_henselian : HenselianLocalRing O₁ := by
  haveI : CompleteSpace (CompletedAlgClosure.Base v₁) := (reeSignedCompletion hn std).complete
  exact LaurentComp.henselian_of_complete v₁

/-- The canonical map `Q → Spec L₁ → Spec O_{L₁}`. -/
def signedGenericBase :
    InfinityChart.gluedCurve n (sv : L₁) (sv).ne_zero ⟶ Spec (CommRingCat.of O₁) :=
  InfinityChart.gluedStructure n (sv : L₁) (sv).ne_zero ≫
    Spec.map (CommRingCat.ofHom (reeSignedCompletion hn std).v.valuationSubring.toSubring.subtype)

/-- The canonical maps `Spec B_i → Spec O_{L₁}` of the bounded chart rings. -/
def signedBoundedBase (i : ChartLabels n) :
    Spec (CommRingCat.of (boundedConstantPullback v₁ (signedCompletedConstants hn std)
      (signedCompletedConstants_unit hn std) (ReeChartResidue n k₀ i))) ⟶
      Spec (CommRingCat.of O₁) :=
  Spec.map (CommRingCat.ofHom (boundedBase v₁ (signedCompletedConstants hn std)
    (signedCompletedConstants_unit hn std) (ReeChartResidue n k₀ i)))

/-- A contracting model over `O_{L₁}` with the canonical structure maps. -/
structure SignedContractingModelOverO : Type 1 where
  piece : ChartModelPiece m j₁ O₁ (signedGenericBase hn std) (signedBoundedBase hn std)
  contraction : ∀ k : ReeGaussianLabels n,
    closedFibre piece.structureMap ⟶ GaussianProper.curve (K := k₀)
  contraction_spec : ∀ i k, piece.residueChart i ≫ contraction k =
    algebraicResidueInclusion j₀ i ≫ reeComponentContraction n k

/-- A model over `O_{L₁}` is a contracting model. -/
theorem signedContractingModelExists_of_overO
    (M : Nonempty (SignedContractingModelOverO hn std)) :
    SignedContractingModelExists hn std := by
  obtain ⟨M⟩ := M
  unfold SignedContractingModelExists
  exact nonempty_contractingChartModel M.piece M.contraction M.contraction_spec

/-- **The Ree simultaneous chart restriction from a contracting model over
`O_{L₁}`** (BLOCKED input `model`; standard inputs Stacks 0A5G and Gabber 09ZI). -/
theorem signedAlgebraicChartImage_of_modelOverO (ℓ : ℕ) [Fact ℓ.Prime]
    (properBaseChange : ProperHenselianFiniteHOne ℓ)
    (gabber : AffineHenselianFiniteHOne ℓ)
    (model : Nonempty (SignedContractingModelOverO hn std)) :
    SignedAlgebraicChartImage hn std ℓ :=
  signedAlgebraicChartImage_of_contractingModel hn std ℓ properBaseChange gabber
    (signedContractingModelExists_of_overO hn std model)

end Ree.RationalEquationField

#print axioms Ree.ChartImageModel.properChartModel_of_pieces
#print axioms Ree.ChartImageModel.properChartModel_of_vertexPieces
#print axioms Ree.RationalEquationField.signedProperChartModelExists_of_contracting
#print axioms Ree.RationalEquationField.signedAlgebraicChartImage_of_contractingModel
#print axioms Ree.RationalEquationField.signedAlgebraicChartImage_of_modelOverO
#print axioms Ree.RationalEquationField.signedValuationRing_henselian
#print axioms Ree.RationalEquationField.signedContractingModelExists_of_overO
