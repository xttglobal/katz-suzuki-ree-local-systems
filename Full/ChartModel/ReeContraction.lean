/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ChartModel.ContractionExtension
import ReeResidueCompactification
import AlgebraicChartReductionAction

/-! # The `extend` field for the Ree residue curves, from contractions

Specialisation of `Katz.ChartModel.extend_of_contractions` to the Ree proper
residue curve `P₀ = reeResidueProper n k₀ = ∐ₖ GaussianProper.curve`, with the
structure map of each component and the explicit `k₀`-point at infinity
`(u, w) = (0, 0)` of the infinity chart `w² = u − u³` (`gaussianInfinityPoint`),
where the node of the stable fibre sits. (`gaussianBasePoint`, the affine point
`(0, 0)`, is provided for other configurations.)

A model builder supplies a closed fibre `X₀`, residue charts
`ρ i : Spec D₀ i ⟶ X₀` and, for every Gaussian component `k`, a contraction
`c k : X₀ ⟶ GaussianProper.curve` with
`ρ i ≫ c k = algebraicResidueInclusion j₀ i ≫ reeComponentContraction n k`.
The theorem returns the `extend` field of `ProperChartModel` verbatim.

Geometric note for the builder: `reeComponentContraction` sends the other
components to `gaussianInfinityPoint`, so `c k` must collapse the complement of
the component `E k` to the point at infinity of `E k`, which is where `E k`
meets the rest of the stable fibre (the residue disc complement is connected).
For another configuration use `Katz.ChartModel.extend_of_contractions` with a
different family of points. -/
noncomputable section
namespace Ree.LaurentTower
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Ladic Katz.FiniteCoefficients
  Katz.GaussChartSpecialization Polynomial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] [CharP K 3]

/-- The point `(X, W) = (0, 0)` of the affine chart `W² = X³ − X`. -/
def gaussianBasePointRing : GaussianProper.AffineAlgebra K →+* K :=
  AdjoinRoot.lift (Polynomial.evalRingHom (0 : K)) 0 (by
    rw [Ladic.quadraticKummerPolynomial, eval₂_sub, eval₂_X_pow, eval₂_C]
    simp)

/-- The `K`-point `(0, 0)` of the proper Gaussian curve. -/
def gaussianBasePoint : Spec (CommRingCat.of K) ⟶ GaussianProper.curve (K := K) :=
  Spec.map (CommRingCat.ofHom gaussianBasePointRing) ≫ GaussianProper.affineInclusion

/-- The point `(u, w) = (0, 0)` of the infinity chart `w² = u − u³`. -/
def gaussianInfinityPointRing : GaussianProper.InfinityAlgebra K →+* K :=
  AdjoinRoot.lift (Polynomial.evalRingHom (0 : K)) 0 (by
    rw [Ladic.quadraticKummerPolynomial, eval₂_sub, eval₂_X_pow, eval₂_C]
    simp)

/-- The `K`-point at infinity of the proper Gaussian curve (the unique point
outside the affine chart `W² = X³ − X`). -/
def gaussianInfinityPoint : Spec (CommRingCat.of K) ⟶ GaussianProper.curve (K := K) :=
  Spec.map (CommRingCat.ofHom gaussianInfinityPointRing) ≫ GaussianProper.infinityInclusion

variable (n : ℕ)
local notation "k₀" => LaurentTower.Constants n
local notation "D₀" => ReeChartResidue n k₀
local notation "j₀" => reeResidueOpen n k₀

open scoped Classical in
/-- Identity on the component `k` of `P₀`, the point at infinity on all others. -/
def reeComponentContraction (k : ReeGaussianLabels n) :
    reeResidueProper n k₀ ⟶ GaussianProper.curve (K := k₀) :=
  Katz.ChartModel.componentContraction (reeResidueComponents n k₀) k₀
    (fun _ => GaussianProper.structureMap) (fun _ => gaussianInfinityPoint) k

open scoped Classical in
/-- **The Ree `extend` field from contractions.** -/
theorem reeResidue_extend_of_contractions (ℓ : ℕ) [Fact ℓ.Prime] {X₀ : Scheme.{0}}
    (ρ : ∀ i : ChartLabels n, Spec (CommRingCat.of (D₀ i)) ⟶ X₀)
    (c : ∀ k : ReeGaussianLabels n, X₀ ⟶ GaussianProper.curve (K := k₀))
    (hc : ∀ i k, ρ i ≫ c k = algebraicResidueInclusion j₀ i ≫ reeComponentContraction n k)
    (r : ℕ) (x : ellAdicFiniteHOne (reeResidueProper n k₀) ℓ r) :
    ∃ u : ellAdicFiniteHOne X₀ ℓ r, ∀ i,
      ellAdicFiniteCohomologyPullback (ρ i) ℓ r 1 u =
        ellAdicFiniteCohomologyPullback (algebraicResidueInclusion j₀ i) ℓ r 1 x :=
  Katz.ChartModel.extend_of_contractions (reeResidueComponents n k₀) k₀
    (fun _ => GaussianProper.structureMap) (fun _ => gaussianInfinityPoint) ℓ r ρ
    (fun i => algebraicResidueInclusion j₀ i) c hc x

end Ree.LaurentTower

#print axioms Ree.LaurentTower.reeResidue_extend_of_contractions
