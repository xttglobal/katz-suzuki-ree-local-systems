/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiKatzAffineKummerImage
import SuzukiPointedOpenAction
import SuzukiPointedAffineStalks
import PointedLissePullback

/-! Pointed comparison of the Fourier sheaves on the Suzuki Kummer
cover. A single lisse realization determines the actions on both sides,
including the two different marked affine points. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open AlgebraicGeometry CategoryTheory Ladic Katz Polynomial Module Representation
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 410000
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

theorem ellLaurent : IsUnit (ℓ : LaurentPolynomial K₀) := by
  rw [← map_natCast (LaurentPolynomial.C : K₀ →+* LaurentPolynomial K₀)]
  exact ((isUnit_iff_ne_zero).mpr (NeZero.ne (ℓ : K₀))).map LaurentPolynomial.C

variable (std : PointedLisseFunctoriality ℓ (fourthCoefficientField ℓ))
    (lisseD : IsLisseOfRank ((largeCoefficientPullback (fourthCoefficientField ℓ) (affineInclusion GeometricConstants)).obj
      (CoverInclusion.V (DescendedFibre.family (k := GeometricConstants) n) ℓ)) (D n))
    (coherence : PointSectionPullbackCoherence (fourthCoefficientField ℓ))

def descendedOpenPointed (κ : K₀ˣ) := std.realization (scaledTorusPoint (Ω := C.Ω) n κ)
  openSheaf (D n) (ellLaurent ℓ) lisseD

def realizedDescendedAction (κ : K₀ˣ) : closedDescendedAction n C κ ℓ :=
  ambientPointedAction coherence incl _ _ (closurePoint_over n C κ) ambient (D n)
    (descendedOpenPointed n C ℓ std lisseD κ)

def descendedAmbientBasis (κ : K₀ˣ) : Basis (Fin (D n)) T (descendedChartModule n C ℓ κ) :=
  (descendedOpenPointed n C ℓ std lisseD κ).basis.map
    (pointPullbackIso incl _ _ (closurePoint_over n C κ) ambient).toLinearEquiv

include std lisseD in
theorem descendedAmbientRank (κ : K₀ˣ) : finrank T (descendedChartModule n C ℓ κ) = D n := by
  simpa only [Fintype.card_fin] using finrank_eq_card_basis (descendedAmbientBasis n C ℓ std lisseD κ)

def descendedRealizationEquiv (κ : K₀ˣ) :
    Representation.Equiv (realizedDescendedAction n C ℓ std lisseD coherence κ).action
      (descendedOpenPointed n C ℓ std lisseD κ).action :=
  (ambientPointedEquivalence coherence incl _ _ (closurePoint_over n C κ)
    ambient (D n) (descendedOpenPointed n C ℓ std lisseD κ)).symm

end Suzuki.GrossMonodromy
