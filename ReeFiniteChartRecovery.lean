/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeOrdinaryRestrictionRecovery
import FiniteChartImageRecovery

/-! This criterion transfers the restriction square at each finite
coefficient level to the two Ree proper curves. The degreewise
extensions need not have been chosen compatibly or equivariantly.
Finiteness and equality of the proper Betti numbers recover a unique
equivariant map on ordinary rational cohomology. -/
noncomputable section
namespace Katz.FiniteCoefficients
open CategoryTheory Ladic AlgebraicGeometry
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
universe u
variable (ℓ : ℕ) [Fact ℓ.Prime] {P : Scheme.{0}} (T : ℕ → Type u)
    [∀ r, AddCommGroup (T r)] [∀ r, Module (ZMod (ℓ^r)) (T r)]
local instance levelPadic (r : ℕ) : Module ℤ_[ℓ] (T r) := Module.compHom _ (PadicInt.toZModPow r)
def chartProductAction (w : ∀ r, T r →+ T r) : ((r : ℕ) → T r) →ₗ[ℤ_[ℓ]] ((r : ℕ) → T r) where
  toFun z r := w r (z r)
  map_add' x y := funext fun r => (w r).map_add _ _
  map_smul' a x := funext fun r => ZMod.map_smul (w r) (PadicInt.toZModPow r a) (x r)

theorem ordinaryChartRational_action (f : ∀ r, ellAdicFiniteHOne P ℓ r →+ T r)
    (a : P ≅ P) (w : ∀ r, T r →+ T r)
    (nat : ∀ r x, f r (ellAdicFiniteCohomologyPullback a.hom ℓ r 1 x) = w r (f r x)) :
    (ordinaryChartRational ℓ T f).comp (rationalProperAction ℓ a) =
      ((chartProductAction ℓ T w).baseChange ℚ_[ℓ]).comp (ordinaryChartRational ℓ T f) := by
  have eq : (ordinaryChartIntegral ℓ T f).comp (ellAdicCohomologyPullbackLinearMap a.hom ℓ 1) =
      (chartProductAction ℓ T w).comp (ordinaryChartIntegral ℓ T f) := by
    ext x r
    change f r (ellAdicHOneReduction P ℓ r (ellAdicIntegralPullbackLinearMap a.hom ℓ x)) =
      w r (f r (ellAdicHOneReduction P ℓ r x))
    rw [ellAdicIntegralPullbackLinearMap_apply,ellAdicHOneReduction_pullback]
    exact nat r _
  simpa only [ordinaryChartRational,rationalProperAction,LinearMap.baseChange_comp] using congrArg (LinearMap.baseChange ℚ_[ℓ]) eq
end Katz.FiniteCoefficients

namespace Ree.RationalEquationField
open AlgebraicGeometry CategoryTheory Ladic Katz Katz.GaussChartSpecialization Katz.FiniteCoefficients Ree.LaurentTower
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 150000
universe u
variable {n : ℕ} (hn : 1 ≤ n) (std : LaurentCompletionTheory) (ℓ : ℕ) [Fact ℓ.Prime]
local notation "L₁" => (reeSignedCompletion hn std).L
local notation "k₀" => LaurentTower.Constants n
local notation "sv" => signedChartCompleteUnit hn (reeSignedCompletion hn std).embed
local notation "P₀" => reeResidueProper n k₀
local notation "P₁" => InfinityChart.gluedCurve n (sv : L₁) (sv).ne_zero
local notation "j₀" => reeResidueOpen n k₀
local notation "j₁" => originalGeometryFibreOpen n (sv : L₁) (sv).ne_zero

theorem signedProperOfFiniteCharts [NeZero (ℓ : k₀)] [NeZero (ℓ : L₁)]
    (rank : OnePoleArtinSchreierCompactHOne ℓ ℚ_[ℓ]) [∀ r, Finite (ellAdicFiniteHOne P₁ ℓ r)]
    (T : ℕ → Type u) [∀ r, AddCommGroup (T r)] [∀ r, Module (ZMod (ℓ^r)) (T r)]
    (f : ∀ r, ellAdicFiniteHOne P₀ ℓ r →+ T r) (g : ∀ r, ellAdicFiniteHOne P₁ ℓ r →+ T r)
    (next : ∀ r, T (r+1) → T r)
    (nf : ∀ r x, next r (f (r+1) x) = f r (ellAdicFiniteHOneTransition P₀ ℓ r x))
    (ng : ∀ r y, next r (g (r+1) y) = g r (ellAdicFiniteHOneTransition P₁ ℓ r y))
    (inj : ∀ r, Function.Injective (f r)) (im : ∀ r x, ∃ y, g r y = f r x)
    (natural : ∀ (t : ChartModelTransition (signedCompletedChartModels hn std))
      (a : CompactPairAut j₀) (b : CompactPairAut j₁),
      a.affine.hom = Spec.map (CommRingCat.ofHom t.residual.toRingHom) →
      b.affine.hom = Spec.map (CommRingCat.ofHom t.ambient.toRingHom) →
      ∃ w : ∀ r, T r →+ T r,
        (∀ r x, f r (ellAdicFiniteCohomologyPullback a.proper.hom ℓ r 1 x) = w r (f r x)) ∧
        (∀ r y, g r (ellAdicFiniteCohomologyPullback b.proper.hom ℓ r 1 y) = w r (g r y))) :
    SignedProperRationalSpecialization hn std ℓ := by
  apply signedProperRationalOfOrdinary hn std ℓ rank (ordinaryChartRational ℓ T f) (ordinaryChartRational ℓ T g)
    (ordinaryChartRational_injective ℓ T f inj) (ordinaryChartRational_image ℓ T f g next nf ng im)
  intro t a b ha hb
  obtain ⟨w,u,v⟩ := natural t a b ha hb
  exact ⟨_,ordinaryChartRational_action ℓ T f a.proper w u,ordinaryChartRational_action ℓ T g b.proper w v⟩

end Ree.RationalEquationField
