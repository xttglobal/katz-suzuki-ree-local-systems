/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiKummerScalarComparison
import SuzukiPointedKummerStalks

/-! Pointed comparison of the Fourier sheaves on the Suzuki Kummer
cover. A single lisse realization determines the actions on both sides,
including the two different marked affine points. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open AlgebraicGeometry CategoryTheory Ladic Katz Polynomial Module Representation
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 160000
set_option autoImplicit false

local notation "K₀" => GeometricConstants
local instance : IsNoetherianRing (LaurentPolynomial K₀) :=
  IsLocalization.isNoetherianRing (Submonoid.powers (X : K₀[X])) (LaurentPolynomial K₀) inferInstance
local instance : IsIntegrallyClosed (LaurentPolynomial K₀) :=
  isIntegrallyClosed_of_isLocalization (LaurentPolynomial K₀) (Submonoid.powers (X : K₀[X]))
    (by rintro f ⟨m,rfl⟩; exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ X_ne_zero))

variable (n : ℕ) (C : GeometricValuedClosure (grossBaseValue n))
    (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : K₀)]
local notation "T" => fourthCoefficientField ℓ
local notation "incl" => affineInclusion K₀
local notation "ambient" => CoverInclusion.V (DescendedFibre.family (k := K₀) n) ℓ
local notation "openSheaf" => (largeCoefficientPullback T incl).obj ambient

variable (std : PointedLisseFunctoriality ℓ (fourthCoefficientField ℓ))
    (lisseD : IsLisseOfRank ((largeCoefficientPullback (fourthCoefficientField ℓ) (affineInclusion GeometricConstants)).obj
      (CoverInclusion.V (DescendedFibre.family (k := GeometricConstants) n) ℓ)) (D n))
    (coherence : PointSectionPullbackCoherence (fourthCoefficientField ℓ))

variable (K : ClosureKummerMark n C)
    (lisseA : IsLisseOfRank (katzOriginalAirySheaf (k := K₀) n ℓ) (D n))
    (subgroup : ConnectedRegularCoverSubgroup) (invariance : FrobeniusFactorEtaleInvariance)
local notation "x" => K.point.val
local notation "ξ" => closureWildPoint n C
local notation "y" => closureKummerAffinePoint n C K
local notation "diagram" => closureKummerRigidityDiagram n C K subgroup
local notation "orig" => katzOriginalAffinePowerStalks n ℓ std lisseA y
local notation "desc" => realizedDescendedAction n C ℓ std lisseD coherence
local notation "rankD" => descendedAmbientRank n C ℓ std lisseD

variable [fd : ∀ κ, FiniteDimensional (fourthCoefficientField ℓ) (descendedChartModule n C ℓ κ)]

theorem realizedKummerStalkFunctoriality (κ : K₀ˣ) :
    closureOriginalStalkFunctoriality n C K ℓ desc rankD subgroup invariance orig κ :=
  closureStalkFunctoriality_of_native n C K ℓ desc rankD subgroup invariance orig κ
    (realizedKummerNative n C ℓ std lisseD coherence K lisseA subgroup invariance κ)

end Suzuki.GrossMonodromy
