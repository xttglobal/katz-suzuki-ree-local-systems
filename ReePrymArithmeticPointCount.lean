/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReePrymArithmeticScalar
import ReeExtensionFrobeniusPower
import Mathlib.FieldTheory.Finite.Extension

/-! The extremal point-count formula on the two proper curves is deduced
from the normalized Ree arithmetic comparison. Both nontrivial cubic
characters are included, with no Prym trace supplied as input. -/
noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic Katz Representation Module Polynomial
open MarkedWeil
open Suzuki.GrossMonodromy Ree.DefiningField Ree.DefiningField.PrymModel
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
variable {n : ℕ} (hn : 1 ≤ n) (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : LaurentTower.Constants n)]
local notation "T" => primeCoefficientField 3 ℓ
local notation "Ω" => LaurentTower.Constants n
local notation "Fq" => FieldOf n
local notation "M" => Monoid.exponent (ReeMatrixGroup n)
local notation "y" => reeOriginalFourierPoint (reeOriginalKummerPoint hn) ≫ reeAffineDefiningFieldProjection n
local notation "degMap" => finiteEtaleBaseChangeFundamentalGroupMap (reeAffineStructureMap n) y
local notation "Route" => finiteEtaleGeometricFiber (markedPointOne n) ≅ finiteEtaleGeometricFiber (reeOriginalKummerPoint hn)
local instance (m : ℕ) : Fintype (FieldOf m) := Fintype.ofFinite _
local instance (m : ℕ) : DecidableEq (FieldOf m) := Classical.decEq _

theorem prymCoefficientTrace_fromArithmetic (std : PointedLisseFunctoriality ℓ T) (hℓ : ℓ ≠ 3)
    (valued : LaurentCompletionTheory) (cohom : ReeLocalComparisonAt hn valued ℓ) (tame : FiniteTamePowerFilling)
    (subgroup : PointedPowerCoverSubgroup) (frobInv : AffinePowerFundamentalInvariance)
    (openSurj : AffineOpenFundamentalSurjectivity) (fourier : Katz.PolynomialFourier.PolynomialFourierRankTrace)
    (ward : WardDegreeDCharacterTable) (rigidity : Katz.PolynomialFourier.QuadraticPolynomialPhysicalRigidity)
    (mark : Route) (paths : ConnectedGeometricPointPaths) (sequence : AffineGeometricFundamentalExactness)
    {K : Type} [Field K] [CharP K 3] [Fintype K] [DecidableEq K] [Algebra (ZMod 3) K]
    [Algebra Fq K] [Algebra.IsSeparable Fq K] [Algebra K Ω] [IsScalarTower Fq K Ω] [Algebra.IsAlgebraic K Ω]
    (m : ℕ) (card : Fintype.card K = q n^(m*(4*M))) (t : K) (rational : t^(q n^m) = t) :
    -definingCoefficientSum ℓ n t = (D n : T) * (q n : T)^(2*m*M) := by
  letI : ConnectedSpace (Spec (.of Fq[X])) := inferInstanceAs (ConnectedSpace (PrimeSpectrum Fq[X]))
  let b := algebraMap K Ω t
  have hb : b^(q n^m) = b := by rw [← map_pow,rational]
  let r := (paths (geometricFourierParameter b) y).some
  let χ := (definingWeilCharacter ℓ n hℓ).comp ((fourierDefiningFieldDegree hn mark).toMulEquiv.toMonoidHom.comp degMap)
  let ell := fourierDefiningEllUnit (n := n) ℓ hℓ
  let rank := (katzPolynomialFourier_rank_trace (n := n) ℓ fourier hℓ).1
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic K Ω
  have power (z : Ω) : σ z = z^Fintype.card K := rfl
  let g := closedParameterFrobenius hn m b hb r
  have deg : χ g = definingNormalizationUnit ℓ n^m := by
    change definingWeilCharacter ℓ n hℓ (fourierDefiningFieldDegree hn mark (degMap g)) = _
    rw [closedParameterFrobenius_degree,map_pow,definingWeilCharacter_frobenius]
  obtain ⟨B,_,_,_,_,⟨eq⟩⟩ := katzReeDefiningFieldArithmetic hn ℓ std hℓ valued cohom tame subgroup
    frobInv openSurj fourier ward rigidity mark paths sequence
  have normalized := untwisted_closedFrobenius_trace ℓ hn ell rank std χ B eq g m deg
  let route := pointFiberIso (extensionFourierParameter_eq t) ≪≫ r
  have raw := extensionFourierFrobenius_trace ℓ hn std fourier hℓ σ power t route ell rank
  have lift := extensionFourierFrobenius_power hn m (4*M) card σ power t hb r
  exact raw.symm.trans ((congrArg (fun h => LinearMap.trace T _ ((definingFieldRealizedPointed hn ℓ std ell rank).action h)) lift).trans normalized)

end Ree.RationalEquationField
