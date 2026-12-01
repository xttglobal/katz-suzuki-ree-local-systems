/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiDescendedPointedAction
import SuzukiPointedAffineStalks
import SuzukiKatzAffineKummerImage
import PointedLisseTwoMaps
import PointedScalarExtension

/-! Pointed comparison of the Fourier sheaves on the Suzuki Kummer
cover. A single lisse realization determines the actions on both sides,
including the two different marked affine points. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open AlgebraicGeometry CategoryTheory Ladic Katz Polynomial Module Representation
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 170000
set_option synthInstance.maxHeartbeats 4000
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

local notation "pMap" => (kummerCover K₀ n).hom
local notation "fMap" => grossToDescendedSchemeMap n
local notation "jMap" => inverseKummerAffineInclusion K₀
local notation "gMap" => affineKummerOriginalMap K₀ n
local notation "route" => eqToIso (congrArg finiteEtaleGeometricFiber K.point.property)

def pointedKummerSheafIso (κ γ : K₀ˣ) (iso : NormalizedKummerFourierIsoAt K₀ n ℓ κ γ) :
    (largeCoefficientPullback T (pMap ≫ fMap κ)).obj openSheaf ≅
    (largeCoefficientPullback T (jMap ≫ gMap γ)).obj (katzOriginalAirySheaf (k := K₀) n ℓ) :=
  ((largeCoefficientPullbackCompIso T (pMap ≫ fMap κ) incl).app ambient) ≪≫ (by
    simpa only [NormalizedKummerFourierIsoAt, katzOriginalAirySheaf, kummerCover,
      inverseKummerAffineInclusion, grossToDescendedSchemeMap, Category.assoc] using! iso)

theorem realizedKummerRaw (κ γ : K₀ˣ) (iso : NormalizedKummerFourierIsoAt K₀ n ℓ κ γ) :
    Nonempty (Representation.Equiv
      ((descendedOpenPointed n C ℓ std lisseD κ).action.comp
        ((grossToDescendedFundamentalGroup (Ω := C.Ω) n κ).comp (diagram).cover))
      (((katzOriginalPointed n ℓ std lisseA (y ≫ gMap γ)).action.comp
        (closureAffinePowerEquiv n C K invariance γ).toMonoidHom).comp (diagram).fill)) := by
  have u : IsUnit (ℓ : K₀[X]) := by
    rw [← map_natCast (Polynomial.C : K₀ →+* K₀[X])]
    exact ((isUnit_iff_ne_zero).mpr (NeZero.ne (ℓ : K₀))).map Polynomial.C
  have h := std.twoPullbacksWithPath (Q := LaurentPolynomial K₀) (R := LaurentPolynomial K₀)
    (S := K₀[X]) pMap (fMap κ) jMap (gMap γ) x ξ route openSheaf
    (katzOriginalAirySheaf (k := K₀) n ℓ) (D n) (ellLaurent ℓ) u lisseD lisseA
    (pointedKummerSheafIso n ℓ κ γ iso)
  exact h

end Suzuki.GrossMonodromy
