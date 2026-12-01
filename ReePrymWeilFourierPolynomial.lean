/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReePrymWeilFourierPowers
import ReePrymWeilTracePolynomial
import ReePrymWeilGeometry

/-! The local factor of the geometric Prym equals the characteristic
polynomial of the two unnormalized Fourier summands on the same
closed point. The equality includes algebraic multiplicities. -/
noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic Katz Representation Module Polynomial
open MarkedWeil Suzuki.GrossMonodromy Ree.DefiningField Ree.DefiningField.PrymModel Katz.PolynomialFourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {n : ℕ} (hn : 1 ≤ n) (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : LaurentTower.Constants n)]
local notation "T" => primeCoefficientField 3 ℓ
local notation "E" => AlgebraicClosure (primeCoefficientField 3 ℓ)
local notation "Fq" => FieldOf n
local notation "Ω" => LaurentTower.Constants n
local notation "M" => Monoid.exponent (ReeMatrixGroup n)
local notation "W" => Fin (D n) → E
local notation "y" => reeOriginalFourierPoint (reeOriginalKummerPoint hn) ≫ reeAffineDefiningFieldProjection n
variable (std : PointedLisseFunctoriality ℓ (primeCoefficientField 3 ℓ)) (fourier : PolynomialFourierRankTrace) (hℓ : ℓ ≠ 3)
variable (ell : IsUnit (ℓ : Polynomial (FieldOf n))) (rank : IsLisseOfRank (reeDefiningFieldFourierSheaf (n := n) ℓ) (D n))
variable {k : Type} [Field k] [CharP k 3] [Fintype k] [Algebra (FieldOf n) k]
  [Algebra k (LaurentTower.Constants n)] [IsScalarTower (FieldOf n) k (LaurentTower.Constants n)]
variable (j : WeilField →+* AlgebraicClosure (primeCoefficientField 3 ℓ))

include hℓ fourier in
theorem prymFourierPolynomial_of_scalar (weil : WeilRationalCurveTheorem) (factor : JacobianPullbackFactor)
    (m : ℕ) (card : Fintype.card k = q n^m) (t : k) (b : Ω)
    (image : algebraMap k Ω t = b) (fixed : b^(q n^m) = b)
    (r : finiteEtaleGeometricFiber (geometricFourierParameter b) ≅ finiteEtaleGeometricFiber y)
    (scalar : let F := definingFieldFourierAction hn ℓ std ell rank (closedParameterFrobenius hn m b fixed r)
      F^(4*M) = ((q n : E)^(2*m*M)) • (1 : End E W)) :
    let F := definingFieldFourierAction hn ℓ std ell rank (closedParameterFrobenius hn m b fixed r)
    (prymFrobeniusPolynomial n t).map j = (F.prodMap (((-1 : E)^m) • F)).charpoly := by
  classical
  let F := definingFieldFourierAction hn ℓ std ell rank (closedParameterFrobenius hn m b fixed r)
  let f := prymPhase n t
  let p := cubicStructure f
  let p' := cubicStructure (f.comp (X^2))
  have degree : f.natDegree = D n := prymPhase_degree n t
  have mod3 := D_mod_three n
  have pos : 0 < f.natDegree := by omega
  have prime : ¬3∣f.natDegree := by omega
  have dd : (f.comp (X^2)).natDegree = 2*D n := by rw [natDegree_comp,natDegree_X_pow,degree,Nat.mul_comm]
  have pos' : 0 < (f.comp (X^2)).natDegree := by omega
  have prime' : ¬3∣(f.comp (X^2)).natDegree := by omega
  let S := relativeWeilRoots p p'
  have moments : realizesPowerSums (relativeWeilMoment p p') S :=
    (relativeWeilRoots_of_factor p p' (cubicCurveWeilRoots weil f pos prime).1
      (cubicCurveWeilRoots weil _ pos' prime').1 (cubicDoubleWeilFactor factor f pos prime pos' prime')).2
  have nz : 0 ∉ S.map j := by
    rintro hz
    obtain ⟨x,hx,e⟩ := Multiset.mem_map.mp hz
    exact moments.1 ((j.injective (e.trans j.map_zero.symm)) ▸ hx)
  have qnz : (q n : E) ≠ 0 := Nat.cast_ne_zero.mpr (by dsimp [q]; positivity)
  have hd : 4*M ≠ 0 := mul_ne_zero (by decide) Monoid.exponent_ne_zero_of_finite
  have poly := tracePolynomial_twistedPair F ((-1:E)^m) (by simp) hd (pow_ne_zero _ qnz) scalar
    (S.map j) nz (by
      intro a
      rw [map_rootPowerSum,moments.2]
      change j ((extensionPointCount p (a+1) : WeilField) - extensionPointCount p' (a+1)) = _
      rw [map_sub,map_natCast,map_natCast]
      exact prymProjectiveCounts_fourierPowers hn ℓ std fourier hℓ ell rank m card t b image fixed r (a+1))
  change Polynomial.map j ((S.map fun x => X-C x).prod) = _
  rw [Polynomial.map_multiset_prod,Multiset.map_map]
  simpa only [Multiset.map_map,Function.comp_def,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C] using poly

end Ree.RationalEquationField
