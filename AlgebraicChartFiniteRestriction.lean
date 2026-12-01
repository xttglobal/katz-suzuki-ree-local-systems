/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeCohomologyFinitePullbackLaws
import ProperFiniteSpecialization
import Ladic.EllAdicFiniteTowerCompatibility

/-! Restriction to ordinary scheme charts, with the pro-étale finite
coefficients throughout. A permutation of charts acts by the pullbacks
along their scheme morphisms. -/
noncomputable section
namespace Katz.FiniteCoefficients
open CategoryTheory AlgebraicGeometry Ladic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4500
set_option maxHeartbeats 400000
variable {I : Type} (U : I → Scheme.{0}) (ℓ : ℕ) [Fact ℓ.Prime]
abbrev schemeChartLevel (r : ℕ) := ∀ i, ellAdicFiniteHOne (U i) ℓ r

def schemeChartStep (r : ℕ) (x : schemeChartLevel U ℓ (r+1)) : schemeChartLevel U ℓ r :=
  fun i => ellAdicFiniteHOneTransition (U i) ℓ r (x i)

variable {U} {P : Scheme.{0}} (g : ∀ i, U i ⟶ P)
def schemeChartRestriction (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ) :
    ellAdicFiniteHOne P ℓ r →+ schemeChartLevel U ℓ r :=
  AddMonoidHom.pi fun i => ellAdicFiniteCohomologyPullback (g i) ℓ r 1

theorem schemeChartRestriction_step (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ) (x : ellAdicFiniteHOne P ℓ (r+1)) :
    schemeChartStep U ℓ r (schemeChartRestriction g ℓ (r+1) x) =
      schemeChartRestriction g ℓ r (ellAdicFiniteHOneTransition P ℓ r x) := by
  funext i
  change ellAdicFiniteHOneTransition (U i) ℓ r (ellAdicFiniteCohomologyPullback (g i) ℓ (r+1) 1 x) =
    ellAdicFiniteCohomologyPullback (g i) ℓ r 1 (ellAdicFiniteHOneTransition P ℓ r x)
  rw [ellAdicFiniteHOneTransition_eq,ellAdicFiniteHOneTransition_eq]
  exact ellAdicFiniteCohomologyPullback_transition (g i) ℓ r 1 x

variable (σ : Equiv.Perm I) (e : ∀ i, U i ⟶ U (σ i))
def schemeChartAction (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ) :
    schemeChartLevel U ℓ r →+ schemeChartLevel U ℓ r :=
  AddMonoidHom.pi fun i => (ellAdicFiniteCohomologyPullback (e i) ℓ r 1).comp (Pi.evalAddMonoidHom _ (σ i))

variable {A B C : Scheme.{0}}
theorem schemeHOne_pullback_square (g₀ : A ⟶ P) (g₁ : B ⟶ P) (α : A ⟶ B) (β : P ⟶ P)
    (eq : g₀ ≫ β = α ≫ g₁) (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ) (x : ellAdicFiniteHOne P ℓ r) :
    ellAdicFiniteCohomologyPullback g₀ ℓ r 1 (ellAdicFiniteCohomologyPullback β ℓ r 1 x) =
      ellAdicFiniteCohomologyPullback α ℓ r 1 (ellAdicFiniteCohomologyPullback g₁ ℓ r 1 x) := by
  rw [← ellAdicFiniteHOnePullback_comp,← ellAdicFiniteHOnePullback_comp,eq]

/-- Two maps of integral charts give the same pullback when they agree
on a closed fibre which detects finite H¹ of the integral chart. -/
theorem schemeHOne_of_detecting_fibre (p q : A ⟶ B) (s : C ⟶ A)
    (eq : s ≫ p = s ≫ q) (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ)
    (detect : Function.Injective (ellAdicFiniteCohomologyPullback s ℓ r 1))
    (x : ellAdicFiniteHOne B ℓ r) :
    ellAdicFiniteCohomologyPullback p ℓ r 1 x = ellAdicFiniteCohomologyPullback q ℓ r 1 x := by
  apply detect
  rw [← ellAdicFiniteHOnePullback_comp,← ellAdicFiniteHOnePullback_comp,eq]

end Katz.FiniteCoefficients
