/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReePrymWeilCharacterTraces
import ReeExtensionFrobeniusPower

/-! At every finite extension the relative projective count is the
negative of the trace of the two unnormalized Katz Frobenius operators.
The second summand is the constant sign twist of the first. -/
noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic Katz Representation Module Polynomial
open MarkedWeil Suzuki.GrossMonodromy Ree.DefiningField Ree.DefiningField.PrymModel Katz.PolynomialFourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {n : ℕ} (hn : 1 ≤ n) (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : LaurentTower.Constants n)]
local notation "T" => primeCoefficientField 3 ℓ
local notation "E" => AlgebraicClosure (primeCoefficientField 3 ℓ)
local notation "Fq" => FieldOf n
local notation "Ω" => LaurentTower.Constants n
local notation "W" => Fin (D n) → E
local notation "y" => reeOriginalFourierPoint (reeOriginalKummerPoint hn) ≫ reeAffineDefiningFieldProjection n
variable (std : PointedLisseFunctoriality ℓ (primeCoefficientField 3 ℓ)) (fourier : PolynomialFourierRankTrace) (hℓ : ℓ ≠ 3)
variable (ell : IsUnit (ℓ : Polynomial (FieldOf n))) (rank : IsLisseOfRank (reeDefiningFieldFourierSheaf (n := n) ℓ) (D n))

section Extension
variable {K : Type} [Field K] [CharP K 3] [Fintype K] [DecidableEq K] [Algebra (ZMod 3) K]
  [Algebra (FieldOf n) K] [Algebra.IsSeparable (FieldOf n) K] [Algebra K (LaurentTower.Constants n)]
  [IsScalarTower (FieldOf n) K (LaurentTower.Constants n)] [Algebra.IsAlgebraic K (LaurentTower.Constants n)]

include fourier hℓ in
theorem closedFourier_power_trace (m s : ℕ) (card : Fintype.card K = q n^(m*s)) (t : K) (b : Ω)
    (image : algebraMap K Ω t = b) (fixed : b^(q n^m) = b)
    (r : finiteEtaleGeometricFiber (geometricFourierParameter b) ≅ finiteEtaleGeometricFiber y) :
    let F := definingFieldFourierAction hn ℓ std ell rank (closedParameterFrobenius hn m b fixed r)
    LinearMap.trace E W (F^s) = algebraMap T E (-definingCoefficientSum ℓ n t) := by
  subst b
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic K Ω
  have power (z : Ω) : σ z = z^Fintype.card K := rfl
  let r' := pointFiberIso (extensionFourierParameter_eq t) ≪≫ r
  have e := extensionFourierFrobenius_power hn m s card σ power t fixed r
  have raw := extensionFourierFrobenius_trace ℓ hn std fourier hℓ σ power t r' ell rank
  let a := definingFieldRealizedPointed hn ℓ std ell rank
  change LinearMap.trace E W ((definingFieldFourierAction hn ℓ std ell rank _)^s) = _
  rw [← map_pow,← e]
  change LinearMap.trace E W (scalarExtension E a.basis a.action _) = _
  exact (scalarExtension_trace a.basis a.action _).trans (congrArg (algebraMap T E) raw)

end Extension
variable {k : Type} [Field k] [CharP k 3] [Fintype k] [Algebra (FieldOf n) k]
  [Algebra k (LaurentTower.Constants n)] [IsScalarTower (FieldOf n) k (LaurentTower.Constants n)]

include fourier hℓ in
theorem prymProjectiveCounts_fourierPowers (m : ℕ) (card : Fintype.card k = q n^m) (t : k) (b : Ω)
    (image : algebraMap k Ω t = b) (fixed : b^(q n^m) = b)
    (r : finiteEtaleGeometricFiber (geometricFourierParameter b) ≅ finiteEtaleGeometricFiber y)
    (s : ℕ) [NeZero s] :
    let K := FiniteField.Extension k 3 s
    let f := prymPhase n t
    let F := definingFieldFourierAction hn ℓ std ell rank (closedParameterFrobenius hn m b fixed r)
    (Nat.card (relativeCompactPoints k K f) : E) - Nat.card (relativeCompactPoints k K (f.comp (X^2))) =
      LinearMap.trace E W (F^s) + ((-1 : E)^m)^s * LinearMap.trace E W (F^s) := by
  classical
  let K := FiniteField.Extension k 3 s
  letI : Fintype K := Fintype.ofFinite _
  letI : DecidableEq K := Classical.decEq _
  letI : CharP K 3 := inferInstanceAs (CharP (GaloisField 3 _) 3)
  letI : Algebra Fq K := ((algebraMap k K).comp (algebraMap Fq k)).toAlgebra
  let incl : K →ₐ[k] Ω := IsAlgClosed.lift
  letI : Algebra K Ω := incl.toRingHom.toAlgebra
  letI : IsScalarTower k K Ω := IsScalarTower.of_algebraMap_eq fun z => (incl.commutes z).symm
  letI : IsScalarTower Fq K Ω := IsScalarTower.of_algebraMap_eq fun z => by
    rw [IsScalarTower.algebraMap_apply Fq k Ω]
    exact (incl.commutes _).symm
  letI : Algebra.IsAlgebraic K Ω := Algebra.IsAlgebraic.tower_top (K := Fq) K
  let a := algebraMap k K t
  have extCard : Fintype.card K = q n^(m*s) := by
    rw [Fintype.card_eq_nat_card,FiniteField.natCard_extension,Nat.card_eq_fintype_card,card,← pow_mul]
  have im : algebraMap K Ω a = b := (incl.commutes t).trans image
  have tr := closedFourier_power_trace hn ℓ std fourier hℓ ell rank m s extCard a b im fixed r
  have cnt := congrArg (algebraMap T E) (coefficient_extension_point_difference ℓ n m card s t)
  simp only [map_sub,map_mul,map_add,map_natCast,map_pow,map_neg,map_one] at cnt
  simp only [map_neg] at tr
  try dsimp only
  try dsimp only at tr
  rw [tr]
  linear_combination -cnt

end Ree.RationalEquationField
