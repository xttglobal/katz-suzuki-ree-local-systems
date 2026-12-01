/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiOriginalAffinePowerStalks
import SuzukiLissePointAction

/-! Simultaneous pointed realization of the original Suzuki Airy sheaf,
at the affine points used by the Kummer comparison. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open CategoryTheory AlgebraicGeometry Ladic Katz Polynomial
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option synthInstance.maxHeartbeats 3500

variable {k Ω : Type} [Field k] [CharP k 2] [Field Ω] [IsAlgClosed Ω]
    (n ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : k)]
abbrev katzOriginalAirySheaf := CoverInclusion.V (actualAiryFamilyPhase (K := k) n) ℓ

private theorem ellPolynomialUnit : IsUnit (ℓ : k[X]) := by
  rw [← map_natCast (C : k →+* k[X])]
  exact ((isUnit_iff_ne_zero).mpr (NeZero.ne (ℓ : k))).map C

variable (std : PointedLisseFunctoriality ℓ (fourthCoefficientField ℓ))
    (lisse : IsLisseOfRank (katzOriginalAirySheaf (k := k) n ℓ) (D n))

def katzOriginalPointed (x : Spec (.of Ω) ⟶ Spec (.of k[X])) :
    ContinuousPointedLisseAction (fourthCoefficientField ℓ) x (katzOriginalAirySheaf n ℓ) (D n) :=
  std.realization (R := k[X]) x (katzOriginalAirySheaf (k := k) n ℓ) (D n) (ellPolynomialUnit (k := k) ℓ) lisse

def katzOriginalPointAction (x : Spec (.of Ω) ⟶ Spec (.of k[X])) : OriginalAffineAiryAction n ℓ x :=
  identityLisseAction x (katzOriginalAirySheaf n ℓ) (D n) (katzOriginalPointed n ℓ std lisse x)

/-- The actions and rank witnesses at all the marked affine points
are consequences of the single lisse sheaf of rank D. -/
def katzOriginalAffinePowerStalks (x : Spec (.of Ω) ⟶ Spec (.of k[X])) :
    OriginalAffinePowerStalks n ℓ x where
  atPoint γ := katzOriginalPointAction n ℓ std lisse (x ≫ affineKummerOriginalMap k n γ)
  rankAt γ := by
    let p := katzOriginalPointed n ℓ std lisse (x ≫ affineKummerOriginalMap k n γ)
    simpa only [Fintype.card_fin] using Module.finrank_eq_card_basis p.basis

end Suzuki.GrossMonodromy
