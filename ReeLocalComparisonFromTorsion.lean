/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeKatzLocalMonodromy
import ProperFiniteSpecialization
import ReePrymRamificationBetti

/-! A finite-coefficient geometric input for the original affine Ree
image, its signed arithmetic realization and all its Prym consequences.
This route computes the one-pole rank from ramification, the integral
Betti–genus theorem, and the one-point complement. -/
noncomputable section
namespace Ree.RationalEquationField
open AlgebraicGeometry CategoryTheory Ladic Katz Katz.FiniteCoefficients Katz.GaussChartSpecialization
open Ree.LaurentTower Ree.DefiningField.PrymModel
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000
variable {n : ℕ} (hn : 1 ≤ n) (std : LaurentCompletionTheory) (ℓ : ℕ) [Fact ℓ.Prime]
local notation "L₁" => (reeSignedCompletion hn std).L
local notation "k₀" => LaurentTower.Constants n
local notation "sv" => signedChartCompleteUnit hn (reeSignedCompletion hn std).embed
local notation "P₀" => reeResidueProper n k₀
local notation "P₁" => InfinityChart.gluedCurve n (sv : L₁) (sv).ne_zero
local notation "j₀" => reeResidueOpen n k₀
local notation "j₁" => originalGeometryFibreOpen n (sv : L₁) (sv).ne_zero
local notation "E₀" => primeCoefficientField 3 ℓ

theorem signedProperRationalOfFinite (s : FiniteSpecialization ℓ P₀ P₁)
    (injective : ∀ r, Function.Injective (s.level r))
    (natural : ∀ (t : ChartModelTransition (signedCompletedChartModels hn std))
      (a : CompactPairAut j₀) (b : CompactPairAut j₁),
      a.affine.hom = Spec.map (CommRingCat.ofHom t.residual.toRingHom) →
      b.affine.hom = Spec.map (CommRingCat.ofHom t.ambient.toRingHom) →
      ∀ r x, s.level r (ellAdicFiniteCohomologyPullback a.proper.hom ℓ r 1 x) =
        ellAdicFiniteCohomologyPullback b.proper.hom ℓ r 1 (s.level r x)) :
    SignedProperRationalSpecialization hn std ℓ :=
  ⟨s.rational,s.rational_injective injective,fun t a b ha hb => s.rational_natural a.proper b.proper (natural t a b ha hb)⟩

def reeLocalComparisonFromProper (sp : SignedProperRationalSpecialization hn std ℓ)
    (models : SmoothProperCurveModelUniqueness) (hilbert : TotallyRamifiedDifferentFormula)
    (hurwitz : OneBranchRiemannHurwitz) (betti : IntegralCurveBettiGenus ℓ)
    (cover : Katz.CoverCharacter.ProperSupportFibreTheorem E₀ ℓ) :
    ReeLocalComparisonAt hn std ℓ :=
  ⟨Or.inr sp,onePoleArtinSchreierCompactHOne ℓ E₀ models hilbert hurwitz betti,cover⟩
end Ree.RationalEquationField
