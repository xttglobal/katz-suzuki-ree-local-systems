/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ReeChartImageModel.Pieces
import Full.ReeChartImage.ProperModel
import Full.ChartModel.ReeContraction

/-! # The Ree proper chart model, reduced to pure geometry

`SignedProperChartModelExists` (`Full/ReeChartImage/ProperModel.lean`, BLOCKED
there) asks for a `ProperChartModel`, whose `extend` field is cohomological.
With `Ree.LaurentTower.reeResidue_extend_of_contractions`
(`Full/ChartModel/ReeContraction.lean`, proved) the `extend` field follows from
contraction morphisms of the closed fibre. This leaves the purely geometric statement
`SignedContractingModelExists` below (BLOCKED; the final route does not use it): a proper
scheme over a Henselian local ring with

* a map from the generic Ree curve `Q = InfinityChart.gluedCurve`,
* maps from the bounded chart rings `Spec B_i`, agreeing with `Q` on the
  generic charts `Spec C_i`, whose reductions `Spec D_i` land in the closed
  fibre (packaged as a `ChartModelPiece`, `Pieces.lean`),
* for each Gaussian component `k` of `P₀`, a morphism `c k` from the closed
  fibre to the proper residue curve `E_k = GaussianProper.curve` that is the
  inclusion on the residue chart(s) of `E_k` and collapses the residue charts of
  the other components to the point at infinity of `E_k`.

No cohomology enters `SignedContractingModelExists`.
-/
noncomputable section
namespace Ree.ChartImageModel
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Ladic Katz.FiniteCoefficients
  Katz.GaussChartSpecialization Ree.ChartImage
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {I A : Type} [CommRing A] {T B D : I → Type}
  [(i : I) → CommRing (T i)] [(i : I) → CommRing (B i)] [(i : I) → CommRing (D i)]
  (m : ∀ i, ChartModelAlgebras A (T i) (B i) (D i))
  {P₀ Q : Scheme.{0}} (j₀ : Spec (CommRingCat.of (∀ i, D i)) ⟶ P₀)
  (j₁ : Spec (CommRingCat.of A) ⟶ Q)
  {G : Type} (E : G → Scheme.{0}) (κ : ∀ k, P₀ ⟶ E k)

/-- A proper model over a Henselian local ring compatible with the charts
(a `ChartModelPiece`), with morphisms `c k` from its closed fibre to given
schemes `E k` such that `c k` restricted to each residue chart is the given
`κ k : P₀ ⟶ E k` restricted to that chart. -/
structure ContractingChartModel : Type 1 where
  Base : Type
  [baseRing : CommRing Base]
  [baseHenselian : HenselianLocalRing Base]
  q : Q ⟶ Spec (CommRingCat.of Base)
  b : ∀ i, Spec (CommRingCat.of (B i)) ⟶ Spec (CommRingCat.of Base)
  piece : ChartModelPiece m j₁ Base q b
  contraction : ∀ k, closedFibre piece.structureMap ⟶ E k
  contraction_spec : ∀ i k, piece.residueChart i ≫ contraction k =
    algebraicResidueInclusion j₀ i ≫ κ k

variable {m j₀ j₁ E κ}

/-- A contracting model is a proper chart model as soon as contractions carry
the residue restrictions of classes of `P₀` (the shape of
`reeResidue_extend_of_contractions`). -/
theorem ContractingChartModel.nonempty_properChartModel (ℓ : ℕ) [Fact ℓ.Prime]
    (M : ContractingChartModel m j₀ j₁ E κ)
    (ext : ∀ {X₀ : Scheme.{0}} (ρ : ∀ i, Spec (CommRingCat.of (D i)) ⟶ X₀)
      (c : ∀ k, X₀ ⟶ E k)
      (_ : ∀ i k, ρ i ≫ c k = algebraicResidueInclusion j₀ i ≫ κ k)
      (r : ℕ) (x : ellAdicFiniteHOne P₀ ℓ r),
      ∃ u : ellAdicFiniteHOne X₀ ℓ r, ∀ i,
        ellAdicFiniteCohomologyPullback (ρ i) ℓ r 1 u =
          ellAdicFiniteCohomologyPullback (algebraicResidueInclusion j₀ i) ℓ r 1 x) :
    Nonempty (ProperChartModel m j₀ j₁ ℓ) := by
  letI := M.baseRing
  letI := M.baseHenselian
  exact ⟨{
    Base := M.Base
    total := M.piece.total
    structureMap := M.piece.structureMap
    proper := M.piece.proper
    generic := M.piece.generic
    chart := M.piece.chart
    chart_generic := M.piece.chart_generic
    residueChart := M.piece.residueChart
    residueChart_comm := M.piece.residueChart_comm
    extend := fun r x => ext M.piece.residueChart M.contraction M.contraction_spec r x }⟩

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
variable {n : ℕ} (hn : 1 ≤ n) (std : LaurentCompletionTheory) (ℓ : ℕ) [Fact ℓ.Prime]
local notation "k₀" => LaurentTower.Constants n
local notation "L₁" => (reeSignedCompletion hn std).L
local notation "sv" => signedChartCompleteUnit hn (reeSignedCompletion hn std).embed
local notation "m" => signedCompletedChartModels hn std
local notation "j₀" => reeResidueOpen n k₀
local notation "j₁" => originalGeometryFibreOpen n (sv : L₁) (sv).ne_zero

/-- A proper model of the generic Ree curve compatible with the signed charts,
with contractions of its closed fibre onto the proper residue curves
(`reeComponentContraction`: identity on `E_k`, the other components to `∞_k`). -/
abbrev SignedContractingModel : Type 1 :=
  ContractingChartModel m j₀ j₁ (fun _ : ReeGaussianLabels n => GaussianProper.curve (K := k₀))
    (reeComponentContraction n)

/-- **BLOCKED** (paper-specific geometry; not formalised, not a published theorem).

There is a `SignedContractingModel`: a proper scheme `𝒬` over a Henselian local
ring (intended: the valuation ring `O_{L₁}`, Henselian by
`LaurentComp.henselian_of_complete`), with `Q → 𝒬`, chart maps
`Spec B_i → 𝒬` compatible with the generic charts, residue charts
`Spec D_i → 𝒬₀`, and contractions `𝒬₀ → E_k` for every Gaussian component `k`
(identity on `E_k`, the rest of `𝒬₀` to the point at infinity of `E_k`).

Why it is true: take for `𝒬` the stable model of `Q` over `O_{L₁}`. The affinoid
charts have good reduction `D_i`, so the smooth proper residue curves `E_k`
are components of `𝒬₀` (Baker–Payne–Rabinoff, arXiv:1404.0279, Thm 4.6, Rem.
4.17–4.18), meeting the rest of `𝒬₀` only at their points at infinity. The genus
count `g(Q) = Σ g(E_k)` makes the other components rational and the dual graph a
tree, so `𝒬₀ ∖ E_k` has closure meeting `E_k` in the single node `∞_k`, and the
contraction is the identity on `E_k` and constant `∞_k` on that closure (on a
node chart `F[x,y]/(xy)` it is `F[x] → F[x,y]/(xy)`).

Not formalised: the construction of `𝒬` (affine charts over `O_{L₁}` for the
components and the nodes, their gluing, properness), the chart maps (the
coordinate functions of the chart of `E_k` are power-bounded on `C_i`, hence
lie in `B_i`, which is integrally closed in `C_i`), and the contraction maps
defined chart by chart. The final route (`reeMainTheorem`) does not use this proposition:
it uses one explicit proper model per Gaussian component (`Full/ComponentModel/`). -/
def SignedContractingModelExists : Prop :=
  Nonempty (SignedContractingModel hn std)

/-- The proper chart model from a contracting model; `extend` comes from the
contractions (`reeResidue_extend_of_contractions`). -/
theorem signedProperChartModelExists_of_contracting
    (model : SignedContractingModelExists hn std) :
    SignedProperChartModelExists hn std ℓ := by
  obtain ⟨M⟩ := model
  unfold SignedProperChartModelExists
  exact M.nonempty_properChartModel ℓ fun ρ c hc r x =>
    reeResidue_extend_of_contractions n ℓ ρ c hc r x

/-- **The Ree simultaneous chart restriction from a contracting model.** -/
theorem signedAlgebraicChartImage_of_contractingModel
    (properBaseChange : ProperHenselianFiniteHOne ℓ)
    (gabber : AffineHenselianFiniteHOne ℓ)
    (model : SignedContractingModelExists hn std) :
    SignedAlgebraicChartImage hn std ℓ :=
  signedAlgebraicChartImage_of_properModel hn std ℓ properBaseChange gabber
    (signedProperChartModelExists_of_contracting hn std ℓ model)

end Ree.RationalEquationField

#print axioms Ree.ChartImageModel.properChartModel_of_pieces
#print axioms Ree.ChartImageModel.properChartModel_of_vertexPieces
#print axioms Ree.RationalEquationField.signedProperChartModelExists_of_contracting
#print axioms Ree.RationalEquationField.signedAlgebraicChartImage_of_contractingModel
