/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReePrymArithmeticPointCount
import ReePrymRelativePoints

/-! Point counts of the proper Artin–Schreier curves over finite fields
and the resulting Prym Frobenius powers. The extension used to compute
the count can be taken over any finite field of definition. -/
noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic Katz Representation Module Polynomial
open Suzuki.GrossMonodromy Ree.DefiningField Ree.DefiningField.PrymModel
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {n : ℕ} (hn : 1 ≤ n) (ℓ : ℕ) [Fact ℓ.Prime]
local notation "T" => primeCoefficientField 3 ℓ
local notation "Ω" => LaurentTower.Constants n
local notation "Fq" => FieldOf n
local notation "M" => Monoid.exponent (ReeMatrixGroup n)
local notation "Route" => finiteEtaleGeometricFiber (markedPointOne n) ≅ finiteEtaleGeometricFiber (reeOriginalKummerPoint hn)

/-- The coefficient sum on the enlarged field, for all parameters
defined over its degree-m subfield. -/
def PrymCoefficientFormula (n ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  ∀ {K : Type} [Field K] [CharP K 3] [Fintype K] [DecidableEq K] [Algebra (ZMod 3) K]
    [Algebra (FieldOf n) K] (m : ℕ), Fintype.card K = q n^(m*(4*Monoid.exponent (ReeMatrixGroup n))) →
    ∀ t : K, t^(q n^m) = t → -definingCoefficientSum ℓ n t =
      (D n : primeCoefficientField 3 ℓ) * (q n : primeCoefficientField 3 ℓ)^(2*m*Monoid.exponent (ReeMatrixGroup n))

theorem prymCoefficientFormula [NeZero (ℓ : LaurentTower.Constants n)] (std : PointedLisseFunctoriality ℓ T) (hℓ : ℓ ≠ 3)
    (valued : LaurentCompletionTheory) (cohom : ReeLocalComparisonAt hn valued ℓ) (tame : FiniteTamePowerFilling)
    (subgroup : PointedPowerCoverSubgroup) (frobInv : AffinePowerFundamentalInvariance)
    (openSurj : AffineOpenFundamentalSurjectivity) (fourier : Katz.PolynomialFourier.PolynomialFourierRankTrace)
    (ward : WardDegreeDCharacterTable) (rigidity : Katz.PolynomialFourier.QuadraticPolynomialPhysicalRigidity)
    (mark : Route) (paths : ConnectedGeometricPointPaths) (sequence : AffineGeometricFundamentalExactness) :
    PrymCoefficientFormula n ℓ := by
  intro K _ _ _ _ _ _ m card t rational
  letI : Module.Finite Fq K := Module.Finite.of_finite
  let i : K →ₐ[Fq] Ω := IsAlgClosed.lift
  letI := i.toRingHom.toAlgebra
  letI : IsScalarTower Fq K Ω := IsScalarTower.of_algebraMap_eq fun a => (i.commutes a).symm
  letI : Algebra.IsAlgebraic K Ω := Algebra.IsAlgebraic.tower_top (K := Fq) K
  exact prymCoefficientTrace_fromArithmetic hn ℓ std hℓ valued cohom tame subgroup frobInv openSurj
    fourier ward rigidity mark paths sequence m card t rational

section Consequence
variable {k : Type} [Field k] [CharP k 3] [Fintype k] [Algebra (FieldOf n) k]
    (formula : PrymCoefficientFormula n ℓ) (m : ℕ) (card : Fintype.card k = q n^m)
local instance exponentMultiple : NeZero (4 * Monoid.exponent (ReeMatrixGroup n)) :=
  ⟨mul_ne_zero (by decide) Monoid.exponent_ne_zero_of_finite⟩
local notation "K" => FiniteField.Extension k 3 (4*M)
local instance : Fintype K := Fintype.ofFinite _
local instance : DecidableEq K := Classical.decEq _
local instance : CharP K 3 := inferInstanceAs (CharP (GaloisField 3 _) 3)
local notation "ι" => algebraMap k K

include formula card in
private theorem enlargedParameter_trace (t : k) :
    -definingCoefficientSum ℓ n (ι t) = (D n : T) * (q n : T)^(2*m*M) := by
  letI : Algebra Fq K := ((algebraMap k K).comp (algebraMap Fq k)).toAlgebra
  apply formula m
  · rw [Fintype.card_eq_nat_card,FiniteField.natCard_extension,Nat.card_eq_fintype_card,card,← pow_mul]
  · rw [← map_pow,← card,FiniteField.pow_card]

include ℓ formula card in
theorem prym_projective_point_count (t : k) :
    (Nat.card (relativeCompactPoints k K ((prymPhase n t).comp (X^2))) : ℂ) -
      Nat.card (relativeCompactPoints k K (prymPhase n t)) = -2*(D n : ℂ)*(q n : ℂ)^(2*m*M) := by
  rw [(relativePrymPair_counts k K n t).1,(relativePrymPair_counts k K n t).2]
  let z : ℤ := (D n : ℤ)*(q n : ℤ)^(2*m*M)
  have trace := enlargedParameter_trace ℓ formula m card t
  have h := compact_difference_of_integralTrace ℓ n (ι t) z (by simpa [z] using trace)
  simpa [z,mul_assoc] using h

include ℓ formula card in
theorem prym_frobenius_powers_and_slopes (t : k) {E Γ : Type*} [Field E] [LinearOrderedCommGroupWithZero Γ]
    (j : E →+* ℂ) (v : Valuation E Γ) (α : Fin (2*D n) → E)
    (weil : ∀ i, ‖(j (α i))^(4*M)‖ = (q n : ℝ)^(2*m*M))
    (prymTrace : (Nat.card (relativeCompactPoints k K ((prymPhase n t).comp (X^2))) : ℂ) -
      Nat.card (relativeCompactPoints k K (prymPhase n t)) = -∑ i, (j (α i))^(4*M)) :
    ∀ i, (α i)^(4*M) = (q n : E)^(2*m*M) ∧ v (α i)^2 = v (q n : E)^m := by
  rw [(relativePrymPair_counts k K n t).1,(relativePrymPair_counts k K n t).2] at prymTrace
  exact compact_slopes_of_singleTrace ℓ n m (ι t) (enlargedParameter_trace ℓ formula m card t) j v α weil prymTrace

end Consequence
end Ree.RationalEquationField
