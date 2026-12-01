/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeAlgebraicChartMaps
import ReeChartEtaleTorsorAction

/-! In the mixed analytic fibre product of Huber, Proposition 3.8, a finite
torsor over the affine open has chart algebra given by relative tensor product.
We identify the corresponding pullback with that same finite cover, including
the action. The final specialization uses the Fourier curve's original affine
open and its signed chart homomorphisms. -/
noncomputable section
namespace Katz.FiniteCoefficients
open CategoryTheory AlgebraicGeometry Ladic Katz.GaussChartSpecialization
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
variable {I R : Type} [CommRing R] {C : I → Type} [∀ i, CommRing (C i)] {P : Scheme.{0}}
variable (j : Spec (CommRingCat.of R) ⟶ P) (f : ∀ i, R →+* C i) (ℓ r : ℕ) [Fact ℓ.Prime]
variable (torsors : FiniteCyclicAffineTorsorRealization ℓ r)
local notation "U" => fun i => Spec (CommRingCat.of (C i))
local notation "g" => fun i => Spec.map (CommRingCat.ofHom (f i)) ≫ j

theorem affineRestrictionOnCyclicTorsors (y : ellAdicFiniteHOne P ℓ r) (i : I) :
    torsors.cover (C i) (schemeChartRestriction g ℓ r y i) =
      finiteActionClassMap (finiteEtaleAlong (f i))
        (torsors.cover R (ellAdicFiniteCohomologyPullback j ℓ r 1 y)) := by
  change torsors.cover (C i) (ellAdicFiniteCohomologyPullback
    (Spec.map (CommRingCat.ofHom (f i)) ≫ j) ℓ r 1 y) = _
  rw [ellAdicFiniteHOnePullback_comp]
  exact torsors.pullback (f i) _

theorem affineComparisonOfRelativeTorsors
    {V Z : Type*} [AddCommGroup V] [AddCommGroup Z]
    (hansen : schemeChartLevel U ℓ r ≃+ V)
    (huber : ellAdicFiniteHOne P ℓ r ≃+ Z) (restrict : Z →+ V)
    (relative : ∀ b i, torsors.cover (C i) (hansen.symm (restrict b) i) =
      finiteActionClassMap (finiteEtaleAlong (f i))
        (torsors.cover R (ellAdicFiniteCohomologyPullback j ℓ r 1 (huber.symm b)))) :
    ∀ y, restrict (huber y) = hansen (schemeChartRestriction g ℓ r y) := by
  intro y
  apply hansen.symm.injective
  rw [AddEquiv.symm_apply_apply]
  funext i
  apply torsors.cover_injective
  rw [relative,AddEquiv.symm_apply_apply]
  exact (affineRestrictionOnCyclicTorsors j f ℓ r torsors y i).symm

end Katz.FiniteCoefficients

namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic Katz Katz.FiniteCoefficients
open Katz.GaussChartSpecialization Ree.LaurentTower
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 60000
set_option maxRecDepth 5000

/-- Retain the ring instance fixed by the chart model. -/
abbrev chartGenericRing {R S B D : Type} [CommRing R] [CommRing S] [CommRing B] [CommRing D]
    (_ : ChartModelAlgebras R S B D) : CommRingCat := CommRingCat.of S

variable {n : ℕ} (hn : 1 ≤ n) (valued : LaurentCompletionTheory)
local notation "sv" => signedChartCompleteUnit hn (reeSignedCompletion hn valued).embed
local notation "L₁" => (reeSignedCompletion hn valued).L
local notation "j" => originalGeometryFibreOpen n (sv : L₁) (sv).ne_zero
local notation "m" => signedCompletedChartModels hn valued

def signedGenericTorsorRing (i : ChartLabels n) : CommRingCat :=
  @chartGenericRing _ _ _ _ _ _ _ _ (m i)

def signedTorsorRestrictionRingHom (i : ChartLabels n) :
    OriginalLocalFourierProductAlgebra n (sv : L₁) →+* signedGenericTorsorRing hn valued i :=
  (m i).restrict

/-- The signed generic chart map factors through the original affine Fourier
curve using precisely the ring map used by relative analytification. -/
theorem signedTorsorRestrictionRingHom_spec (i : ChartLabels n) :
    Spec.map (CommRingCat.ofHom (signedTorsorRestrictionRingHom hn valued i)) ≫ j =
      signedAlgebraicGenericMap hn valued i := rfl

end Ree.RationalEquationField
