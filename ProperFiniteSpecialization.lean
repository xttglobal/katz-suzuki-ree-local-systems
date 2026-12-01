/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CompactProperRationalSpecialization
import Ladic.EllAdicHOneFiniteLimitInterface
import Ladic.EllAdicHOneReductionPullback
import Mathlib.RingTheory.Flat.Localization

/-! Passage from finite coefficient H¹ to ordinary rational H¹. The
coefficient system, its transition morphisms, the scalar action and
pullback by scheme automorphisms are the native ones. -/
noncomputable section
namespace Katz.FiniteCoefficients
open AlgebraicGeometry CategoryTheory Ladic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable (ℓ : ℕ) [Fact ℓ.Prime] {P Q : Scheme.{0}}

/-- A natural system of maps for ℤ/ℓʳ need only be additive at each
level. Linearity over ℤℓ follows after passage to the limit. -/
structure FiniteSpecialization (P Q : Scheme.{0}) where
  level (r : ℕ) : ellAdicFiniteHOne P ℓ r →+ ellAdicFiniteHOne Q ℓ r
  transition (r : ℕ) (x) : ellAdicFiniteHOneTransition Q ℓ r (level (r+1) x) =
    level r (ellAdicFiniteHOneTransition P ℓ r x)

namespace FiniteSpecialization
variable {ℓ} (s : FiniteSpecialization ℓ P Q)

private def limitMap : ellAdicFiniteHOneLimit P ℓ →+ ellAdicFiniteHOneLimit Q ℓ where
  toFun x := ⟨fun r => s.level r (x.val r),
    fun r => (s.transition r _).trans (congrArg (s.level r) (x.property r))⟩
  map_zero' := Subtype.ext (funext fun r => (s.level r).map_zero)
  map_add' x y := Subtype.ext (funext fun r => (s.level r).map_add (x.val r) (y.val r))

private def integralAdd : P.EllAdicCohomology ℓ 1 →+ Q.EllAdicCohomology ℓ 1 :=
  (ellAdicHOneFiniteLimitEquiv Q ℓ).symm.toAddMonoidHom.comp
    (s.limitMap.comp (ellAdicHOneFiniteLimitEquiv P ℓ).toAddMonoidHom)

private theorem reduction_integralAdd (x) (r) :
    ellAdicHOneReduction Q ℓ r (s.integralAdd x) = s.level r (ellAdicHOneReduction P ℓ r x) := by
  rw [← ellAdicHOneFiniteLimitEquiv_coordinate, ← ellAdicHOneFiniteLimitEquiv_coordinate]
  change ((ellAdicHOneFiniteLimitEquiv Q ℓ) ((ellAdicHOneFiniteLimitEquiv Q ℓ).symm _)).val r = _
  rw [AddEquiv.apply_symm_apply]
  rfl

private theorem integral_ext {X : Scheme.{0}} {x y : X.EllAdicCohomology ℓ 1}
    (h : ∀ r, ellAdicHOneReduction X ℓ r x = ellAdicHOneReduction X ℓ r y) : x = y :=
  (ellAdicHOneFiniteLimitEquiv X ℓ).injective (Subtype.ext (funext fun r => by
    simpa only [ellAdicHOneFiniteLimitEquiv_coordinate] using h r))

def integral : P.EllAdicCohomology ℓ 1 →ₗ[ℤ_[ℓ]] Q.EllAdicCohomology ℓ 1 where
  __ := s.integralAdd
  map_smul' a x := by
    apply integral_ext
    intro r
    change ellAdicHOneReduction Q ℓ r (s.integralAdd (a • x)) = ellAdicHOneReduction Q ℓ r (a • s.integralAdd x)
    rw [s.reduction_integralAdd,ellAdicHOneReduction_smul,ellAdicHOneReduction_smul,s.reduction_integralAdd]
    exact ZMod.map_smul (s.level r) _ _

theorem integral_injective (h : ∀ r, Function.Injective (s.level r)) : Function.Injective s.integral := by
  intro x y eq
  apply integral_ext
  intro r
  apply h r
  rw [← s.reduction_integralAdd, ← s.reduction_integralAdd]
  change s.integralAdd x = s.integralAdd y at eq
  exact congrArg (ellAdicHOneReduction Q ℓ r) eq

def rational : ProperRationalHOne ℓ P →ₗ[ℚ_[ℓ]] ProperRationalHOne ℓ Q := s.integral.baseChange ℚ_[ℓ]

theorem rational_injective (h : ∀ r, Function.Injective (s.level r)) : Function.Injective s.rational := by
  letI : Module.Flat ℤ_[ℓ] ℚ_[ℓ] := IsLocalization.flat _ (nonZeroDivisors ℤ_[ℓ])
  exact Module.Flat.lTensor_preserves_injective_linearMap (M := ℚ_[ℓ]) _ (s.integral_injective h)

theorem rational_natural (a : P ≅ P) (b : Q ≅ Q)
    (h : ∀ r x, s.level r (ellAdicFiniteCohomologyPullback a.hom ℓ r 1 x) =
      ellAdicFiniteCohomologyPullback b.hom ℓ r 1 (s.level r x)) :
    s.rational.comp (rationalProperAction ℓ a) = (rationalProperAction ℓ b).comp s.rational := by
  have eq : s.integral.comp (ellAdicCohomologyPullbackLinearMap a.hom ℓ 1) =
      (ellAdicCohomologyPullbackLinearMap b.hom ℓ 1).comp s.integral := by
    ext x
    apply integral_ext
    intro r
    change ellAdicHOneReduction Q ℓ r (s.integralAdd (ellAdicIntegralPullbackLinearMap a.hom ℓ x)) =
      ellAdicHOneReduction Q ℓ r (ellAdicIntegralPullbackLinearMap b.hom ℓ (s.integralAdd x))
    rw [s.reduction_integralAdd,ellAdicIntegralPullbackLinearMap_apply,ellAdicIntegralPullbackLinearMap_apply,
      ellAdicHOneReduction_pullback,ellAdicHOneReduction_pullback,s.reduction_integralAdd]
    exact h r _
  simpa only [rational,rationalProperAction,LinearMap.baseChange_comp] using congrArg (LinearMap.baseChange ℚ_[ℓ]) eq

end FiniteSpecialization
end Katz.FiniteCoefficients
