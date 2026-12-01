/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeOriginalRigiditySource
import ReeKatzMarkedArithmeticEndpoint
import ReeFourierCoefficientNormalization
import ReeRationalStalkTrace
import FiniteFieldGeometricDegree
import ReeArithmeticBaseChangeSquare
import ReeFourierConstantBaseChange
import ReePolynomialFourierTheorems
import Mathlib.NumberTheory.LegendreSymbol.Complex

/-! Defining-field comparison for the normalized Fourier stalk. The unnormalized trace
formula, the finite-field Galois group and the coefficient character give the
normalized arithmetic representation. -/
noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic Katz Representation Module Polynomial
open Suzuki.GrossMonodromy Ree.DefiningField
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {n : ℕ} (hn : 1 ≤ n) (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : LaurentTower.Constants n)]
variable (std : PointedLisseFunctoriality ℓ (primeCoefficientField 3 ℓ))
local notation "T" => primeCoefficientField 3 ℓ
local notation "Ebar" => AlgebraicClosure T
local notation "W" => Fin (D n) → Ebar
local notation "x₀" => reeOriginalKummerPoint hn
local notation "xA" => reeOriginalFourierPoint x₀
local notation "proj" => reeAffineDefiningFieldProjection n
local notation "ιG" => finiteEtaleBaseChangeFundamentalGroupMap proj xA
local notation "Γq" => FiniteEtaleFundamentalGroup (xA ≫ proj)
local notation "degMap" => finiteEtaleBaseChangeFundamentalGroupMap (reeAffineStructureMap n) (xA ≫ proj)
local notation "Gq" => FiniteEtaleFundamentalGroup ((xA ≫ proj) ≫ reeAffineStructureMap n)
local notation "rep" => matrixRepresentation (matrixDegreeDRep (E := Ebar) n)
local notation "Route" => finiteEtaleGeometricFiber (markedPointOne n) ≅ finiteEtaleGeometricFiber x₀
local instance (n : ℕ) : DecidableEq (FieldOf n) := Classical.decEq _
local instance (n : ℕ) : Fintype (FieldOf n) := Fintype.ofFinite _
local instance : TopologicalSpace Γq := fiberFunctorAutomorphismTopology (finiteEtaleGeometricFiber (xA ≫ proj))
local instance : TopologicalSpace Gq :=
  fiberFunctorAutomorphismTopology (finiteEtaleGeometricFiber ((xA ≫ proj) ≫ reeAffineStructureMap n))
local instance : TopologicalSpace (ReeMatrixGroup n) := ⊥
local instance : DiscreteTopology (ReeMatrixGroup n) := ⟨rfl⟩

theorem fourierDefiningEllUnit (hℓ : ℓ ≠ 3) : IsUnit (ℓ : Polynomial (FieldOf n)) := by
  letI := reeGoodCoefficientPrime ℓ (FieldOf n) hℓ
  rw [← map_natCast (C : FieldOf n →+* Polynomial (FieldOf n))]
  exact ((isUnit_iff_ne_zero).mpr (NeZero.ne (ℓ : FieldOf n))).map C

include std in
theorem fourierGeometricLisse (lisseQ : IsLisseOfRank (reeDefiningFieldFourierSheaf (n := n) ℓ) (D n)) :
    IsLisseOfRank (reeKatzAffineSheaf (n := n) ℓ) (D n) :=
  isLisseOfRank_of_iso (fourierCohomology_separableConstants (K := FieldOf n)
    (Ω := LaurentTower.Constants n) ℓ n 1) (std.pullLisse proj _ _ lisseQ)

def fourierDefiningFieldDegree (r : Route) : Gq ≃ₜ* unramifiedDegreeGroup :=
  (markedConstantGalois hn r).symm.trans
    (Katz.FiniteFieldDegree.geometricDegree (FieldOf n) (LaurentTower.Constants n))

theorem fourierDefiningFieldDegree_mark (r : Route) :
    fourierDefiningFieldDegree hn r (degMap (markedArithmeticFrobenius hn r)) = degreeFrobenius := by
  rw [markedArithmeticFrobenius_constant]
  change Katz.FiniteFieldDegree.geometricDegree _ _ ((markedConstantGalois hn r).symm
    (markedConstantGalois hn r ((definingKrullFrobenius n)⁻¹))) = _
  rw [ContinuousMulEquiv.symm_apply_apply]
  have frob : definingKrullFrobenius n =
      FiniteField.frobeniusAlgEquivOfAlgebraic (FieldOf n) (LaurentTower.Constants n) := by
    ext a
    change a ^ q n = a ^ Fintype.card (FieldOf n)
    rw [← Nat.card_eq_fintype_card, reeField_card]
  rw [frob]
  exact Katz.FiniteFieldDegree.geometricDegree_frobenius _ _

open scoped Ladic in
theorem katzReeDefiningFieldArithmetic (hℓ : ℓ ≠ 3) (valued : LaurentCompletionTheory)
    (cohom : ReeLocalComparisonAt hn valued ℓ) (tame : FiniteTamePowerFilling)
    (subgroup : PointedPowerCoverSubgroup) (frobInv : AffinePowerFundamentalInvariance)
    (openSurj : AffineOpenFundamentalSurjectivity)
    (fourier : Katz.PolynomialFourier.PolynomialFourierRankTrace)
    (ward : WardDegreeDCharacterTable)
    (rigidity : Katz.PolynomialFourier.QuadraticPolynomialPhysicalRigidity)
    (r : Route) (paths : ConnectedGeometricPointPaths) (sequence : AffineGeometricFundamentalExactness)
    :
    let χ := (definingWeilCharacter ℓ n hℓ).comp ((fourierDefiningFieldDegree hn r).toMulEquiv.toMonoidHom.comp degMap)
    let lisseQ := (katzPolynomialFourier_rank_trace (n := n) ℓ fourier hℓ).1
    ∃ B : Γq →* ReeMatrixGroup n, Continuous B ∧ Function.Surjective B ∧
      (B.comp ιG).comp (reeOriginalFourierFundamentalMap x₀) =
        (reeFreeGeometricMonodromy n).comp (reeMarkedKummerFundamentalMap hn x₀ (reeMarkedKummer_point_exists hn).choose_spec) ∧
      B (markedArithmeticFrobenius hn r) = markedArithmeticDeck hn r ∧
      Nonempty (Representation.Equiv (normalizedDefiningFieldAction hn ℓ std
        (fourierDefiningEllUnit (n := n) ℓ hℓ) lisseQ χ) ((rep).comp B)) := by
  classical
  have lisseQ := (katzPolynomialFourier_rank_trace (n := n) ℓ fourier hℓ).1
  have raw := (katzPolynomialFourier_rank_trace (n := n) ℓ fourier hℓ).2
  have ell := fourierDefiningEllUnit (n := n) ℓ hℓ
  have lisse := fourierGeometricLisse ℓ std lisseQ
  have rigid := reeKatzAffineOnePunctureRigidity_of_source hn ℓ std lisse hℓ rigidity frobInv openSurj
  letI : ConnectedSpace (Spec (.of (Polynomial (FieldOf n)))) :=
    inferInstanceAs (ConnectedSpace (PrimeSpectrum (Polynomial (FieldOf n))))
  let routes : FourierRationalPaths hn := fun t => (paths (rationalFourierPoint t) (xA ≫ proj)).some
  have exactness := fourierDefiningFieldExact sequence xA
  let base := fourierCohomology_separableConstants (K := FieldOf n) (Ω := LaurentTower.Constants n) ℓ n 1
  let φ := AddChar.FiniteField.primitiveChar_to_Complex (ZMod 3)
  have hp : φ ≠ 0 := by
    intro h
    have prim := AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive (ZMod 3)
    exact (prim (a := 1) one_ne_zero) (by change AddChar.mulShift φ 1 = 1; rw [h]; rfl)
  let F := markedArithmeticFrobenius hn r
  let degree := fourierDefiningFieldDegree hn r
  have atF := fourierDefiningFieldDegree_mark hn r
  let frob := rationalFourierFrobenius hn routes
  have comm (a b : Gq) : a*b = b*a := degree.injective (by rw [map_mul, map_mul, unramifiedDegree_comm])
  have rational (t) := rationalFourierFrobenius_degree hn r routes comm t
  let d := degree.toMulEquiv.toMonoidHom.comp degMap
  let χ := (definingWeilCharacter ℓ n hℓ).comp d
  have hc : Continuous (fun g => (χ g : T)) :=
    (definingWeilCharacter_continuous ℓ n hℓ).comp (degree.continuous.comp (fourierStructureMap_continuous hn))
  have hk (g) : χ (ιG g) = 1 := by
    have h : ιG g ∈ (degMap).ker := by rw [← exactness]; exact ⟨g,rfl⟩
    change definingWeilCharacter ℓ n hℓ (degree (degMap (ιG g))) = 1
    rw [MonoidHom.mem_ker.mp h, map_one, map_one]
  have rationalDegree (t : FieldOf n) : χ (frob t) = definingNormalizationUnit ℓ n := by
    change definingWeilCharacter ℓ n hℓ (degree (degMap (frob t))) = _
    rw [show degMap (frob t) = degMap F from rational t]
    rw [show degree (degMap F) = degreeFrobenius from atF, definingWeilCharacter_frobenius]
  have cyclic : Dense (Subgroup.zpowers (degMap F) : Set Gq) := by
    have dense := degree.symm.surjective.denseRange.dense_image degree.symm.continuous degreeFrobenius_dense
    apply dense.mono
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
    apply Subgroup.mem_zpowers_iff.mpr
    refine ⟨m, ?_⟩
    rw [map_zpow, ← show degree (degMap F) = degreeFrobenius from atF, degree.symm_apply_apply]
  exact katzReeMarkedArithmetic hn ℓ std lisse hℓ valued cohom tame subgroup frobInv openSurj
    rigid ell lisseQ base χ hc hk r exactness (fourierStructureMap_closed hn) cyclic φ hp frob rational
    (normalizedFourierTrace_of_raw hn ℓ std ell lisseQ χ frob rationalDegree
      (fun t => (rationalFourierStalk_trace ℓ hn std ell lisseQ routes t).trans (raw t)) φ hp)
    (ward_matrixDegreeD hn ward Ebar)

end Ree.RationalEquationField
