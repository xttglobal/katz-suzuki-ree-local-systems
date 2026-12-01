/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiPointedKummerRaw
import SuzukiPointedAffineStalks
import SuzukiKatzAffineKummerImage
import PointedLissePullback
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

private theorem restrictPointedEquiv {E G H J V W : Type*} [Field E] [Group G] [Group H] [Group J]
    [AddCommGroup V] [Module E V] [AddCommGroup W] [Module E W]
    (a : Representation E G V) (b : Representation E G W) (e : Representation.Equiv a b)
    (u : J →* G) (p : H →* J) (source : Representation E J V) (hs : source = a.comp u) :
    Nonempty (Representation.Equiv (source.comp p) (b.comp (u.comp p))) := by
  subst source
  exact ⟨Representation.Equiv.mk e.toLinearEquiv fun g => e.toIntertwiningMap.isIntertwining' (u (p g))⟩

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

private theorem originalPointedAction_eq (γ : K₀ˣ) :
    ((orig).atPoint γ).action = (katzOriginalPointed n ℓ std lisseA (y ≫ affineKummerOriginalMap K₀ n γ)).action := rfl

private theorem ambientRestrictionEquiv (κ : K₀ˣ) :
    Nonempty (Representation.Equiv
      (((closedNormalizedAction n C κ ℓ (desc κ)).action).comp (diagram).cover)
      ((descendedOpenPointed n C ℓ std lisseD κ).action.comp
        ((grossToDescendedFundamentalGroup (Ω := C.Ω) n κ).comp (diagram).cover))) := by
  exact restrictPointedEquiv (desc κ).action (descendedOpenPointed n C ℓ std lisseD κ).action
    (descendedRealizationEquiv n C ℓ std lisseD coherence κ)
    (grossToDescendedFundamentalGroup (Ω := C.Ω) n κ) (diagram).cover
    (closedNormalizedAction n C κ ℓ (desc κ)).action (closedNormalizedAction_eq n C κ ℓ (desc κ))

/-- The sheaf isomorphism along the Kummer source induces the
intertwiner of the two actions at finite coefficient field. -/
theorem realizedKummerNative (κ γ : K₀ˣ) (iso : NormalizedKummerFourierIsoAt K₀ n ℓ κ γ) :
    Nonempty (Representation.Equiv
      (((closedNormalizedAction n C κ ℓ (desc κ)).action).comp (diagram).cover)
      ((((orig).atPoint γ).action.comp (closureAffinePowerEquiv n C K invariance γ).toMonoidHom).comp (diagram).fill)) := by
  rw [originalPointedAction_eq n C ℓ std K lisseA γ]
  obtain ⟨left⟩ := ambientRestrictionEquiv n C ℓ std lisseD coherence K subgroup κ
  obtain ⟨right⟩ := realizedKummerRaw n C ℓ std lisseD K lisseA subgroup invariance κ γ iso
  exact ⟨left.trans right⟩

end Suzuki.GrossMonodromy
