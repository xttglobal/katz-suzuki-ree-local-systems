/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReePrymCompactPoints

/-! The extremal count on the normalized proper models and the resulting
Frobenius powers and valuation identities for the Prym Weil roots. -/
noncomputable section
namespace Ree.DefiningField.PrymModel
open Module Polynomial
set_option quotPrecheck false
set_option autoImplicit false
set_option Elab.async false
variable {k : Type} [Field k] [CharP k 3] [Fintype k] [DecidableEq k]
  [Algebra (ZMod 3) k] [FiniteDimensional (ZMod 3) k]
variable (n m : ℕ) (φ : AddChar (ZMod 3) ℂ) (hp : φ ≠ 0) (t : k)
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  (ρ : ReeMatrixGroup n →* End ℂ V) (σ : ReeMatrixGroup n →* End ℂ W)
  (g h : ReeMatrixGroup n) (rv : finrank ℂ V = D n) (rw' : finrank ℂ W = D n)
local notation "M" => Monoid.exponent (ReeMatrixGroup n)
variable (degree : finrank (ZMod 3) k = ((2*n+1)*m)*(4*Monoid.exponent (ReeMatrixGroup n)))
  (trace₁ : extensionTrace n φ t = LinearMap.trace ℂ V ((ρ g)^(4*Monoid.exponent (ReeMatrixGroup n))))
  (trace₂ : extensionTrace n (-φ) t = LinearMap.trace ℂ W ((σ h)^(4*Monoid.exponent (ReeMatrixGroup n))))

include hp rv rw' degree trace₁ trace₂ in
theorem compact_extremal_count :
    (Nat.card (compactPoints k ((prymPhase n t).comp (X^2))) : ℂ) - Nat.card (compactPoints k (prymPhase n t)) = -2 * (D n : ℂ) * (q n : ℂ) ^ (2*m*M) := by
  exact (projective_point_difference k n φ hp t).trans
    ((prym_affine_point_difference n φ hp t).symm.trans
      (prym_point_count_after_extension n m φ hp t ρ σ g h rv rw' degree trace₁ trace₂))

include hp rv rw' degree trace₁ trace₂ in
theorem compact_prym_slopes {E Γ : Type*} [Field E] [LinearOrderedCommGroupWithZero Γ]
    (ι : E →+* ℂ) (v : Valuation E Γ) (α : Fin (2*D n) → E)
    (weil : ∀ i, ‖(ι (α i))^(4*M)‖ = (q n : ℝ)^(2*m*M))
    (prymTrace : (Nat.card (compactPoints k ((prymPhase n t).comp (X^2))) : ℂ) - Nat.card (compactPoints k (prymPhase n t)) = -∑ i, (ι (α i))^(4*M)) :
    ∀ i, (α i)^(4*M) = (q n : E)^(2*m*M) ∧ v (α i)^2 = v (q n : E)^m := by
  have count := compact_extremal_count n m φ hp t ρ σ g h rv rw' degree trace₁ trace₂
  have powers := prym_weil_powers ι n m M α weil (by linear_combination prymTrace - count)
  have pos : 0 < M := Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite
  exact fun i => ⟨powers i, prym_valuation_slope_half v n m M pos (α i) (powers i)⟩

end Ree.DefiningField.PrymModel
