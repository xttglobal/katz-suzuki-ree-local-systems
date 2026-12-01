/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReePrymWeilFourierPolynomial
import ReePrymWeilIsogeny

/-! The arithmetic Katz comparison supplies the scalar-power condition
for the local Fourier factors at every closed point. -/
noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic Katz Representation Module Polynomial
open MarkedWeil Suzuki.GrossMonodromy Ree.DefiningField Ree.DefiningField.PrymModel Katz.PolynomialFourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
variable {n : ℕ} (hn : 1 ≤ n) (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : LaurentTower.Constants n)]
local notation "T" => primeCoefficientField 3 ℓ
local notation "E" => AlgebraicClosure (primeCoefficientField 3 ℓ)
local notation "Fq" => FieldOf n
local notation "Ω" => LaurentTower.Constants n
local notation "M" => Monoid.exponent (ReeMatrixGroup n)
local notation "W" => Fin (D n) → E
local notation "y" => reeOriginalFourierPoint (reeOriginalKummerPoint hn) ≫ reeAffineDefiningFieldProjection n
local notation "degMap" => finiteEtaleBaseChangeFundamentalGroupMap (reeAffineStructureMap n) y
local notation "Route" => finiteEtaleGeometricFiber (markedPointOne n) ≅ finiteEtaleGeometricFiber (reeOriginalKummerPoint hn)
variable (std : PointedLisseFunctoriality ℓ (primeCoefficientField 3 ℓ)) (hℓ : ℓ ≠ 3)
  (valued : LaurentCompletionTheory) (cohom : ReeLocalComparisonAt hn valued ℓ) (tame : FiniteTamePowerFilling)
  (subgroup : PointedPowerCoverSubgroup) (frobInv : AffinePowerFundamentalInvariance)
  (openSurj : AffineOpenFundamentalSurjectivity) (fourier : PolynomialFourierRankTrace)
  (ward : WardDegreeDCharacterTable) (rigidity : QuadraticPolynomialPhysicalRigidity)
  (mark : finiteEtaleGeometricFiber (markedPointOne n) ≅ finiteEtaleGeometricFiber (reeOriginalKummerPoint hn))
  (paths : ConnectedGeometricPointPaths) (sequence : AffineGeometricFundamentalExactness)
local notation "unitℓ" => fourierDefiningEllUnit (n := n) ℓ hℓ
local notation "rankℓ" => (katzPolynomialFourier_rank_trace (n := n) ℓ fourier hℓ).1

include valued cohom tame subgroup frobInv openSurj fourier ward rigidity mark paths sequence in
theorem closedFourier_scalar_power (m : ℕ) (b : Ω) (fixed : b^(q n^m) = b)
    (r : finiteEtaleGeometricFiber (geometricFourierParameter b) ≅ finiteEtaleGeometricFiber y) :
    let F := definingFieldFourierAction hn ℓ std unitℓ rankℓ (closedParameterFrobenius hn m b fixed r)
    F^(4*M) = ((q n : E)^(2*m*M)) • (1 : End E W) := by
  let χ := (definingWeilCharacter ℓ n hℓ).comp ((fourierDefiningFieldDegree hn mark).toMulEquiv.toMonoidHom.comp degMap)
  let g := closedParameterFrobenius hn m b fixed r
  have deg : χ g = definingNormalizationUnit ℓ n^m := by
    change definingWeilCharacter ℓ n hℓ (fourierDefiningFieldDegree hn mark (degMap g)) = _
    rw [closedParameterFrobenius_degree,map_pow,definingWeilCharacter_frobenius]
  obtain ⟨B,_,_,_,_,⟨eq⟩⟩ := katzReeDefiningFieldArithmetic hn ℓ std hℓ valued cohom tame subgroup
    frobInv openSurj fourier ward rigidity mark paths sequence
  exact (map_pow (definingFieldFourierAction hn ℓ std unitℓ rankℓ) g _).symm.trans
    (untwisted_closedFrobenius_scalar ℓ hn unitℓ rankℓ std χ B eq g m deg)

include valued cohom tame subgroup frobInv openSurj fourier ward rigidity mark paths sequence in
theorem katzReePrym_fourierPolynomial (weil : WeilRationalCurveTheorem) (norm : CurvePicardNormTheorem)
    (comp : PicardTateWeilComparison) (j : WeilField →+* E)
    {k : Type} [Field k] [CharP k 3] [Fintype k] [Algebra (FieldOf n) k]
    [Algebra k (LaurentTower.Constants n)] [IsScalarTower (FieldOf n) k (LaurentTower.Constants n)]
    (m : ℕ) (card : Fintype.card k = q n^m) (t : k)
    (r : finiteEtaleGeometricFiber (geometricFourierParameter (algebraMap k Ω t)) ≅ finiteEtaleGeometricFiber y) :
    let b := algebraMap k Ω t
    let fixed : b^(q n^m) = b := by rw [← map_pow,← card,FiniteField.pow_card]
    let F := definingFieldFourierAction hn ℓ std unitℓ rankℓ (closedParameterFrobenius hn m b fixed r)
    (prymFrobeniusPolynomial n t).map j = (F.prodMap (((-1 : E)^m) • F)).charpoly := by
  let b := algebraMap k Ω t
  have fixed : b^(q n^m) = b := by dsimp [b]; rw [← map_pow,← card,FiniteField.pow_card]
  exact prymFourierPolynomial_of_scalar hn ℓ std fourier hℓ unitℓ rankℓ j weil
    (jacobianPullbackFactor_of_norm norm comp) m card t b rfl fixed r
    (closedFourier_scalar_power hn ℓ std hℓ valued cohom tame subgroup frobInv openSurj fourier ward rigidity
      mark paths sequence m b fixed r)

end Ree.RationalEquationField
