/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossMonodromyKummerFourier
import SuzukiGrossMonodromyPhysicalRigidity

/-! Apply the relative Fourier comparison to the usual one-puncture
physical rigidity of the original Airy sheaf. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open Representation

variable {E : Type} [Field E] {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
variable {Γ ΓA I0 IInf C : Type*} [Group Γ] [Group ΓA] [Group I0] [Group IInf] [Group C]
variable {V VA : Type} [AddCommGroup V] [Module E V] [FiniteDimensional E V] [AddCommGroup VA] [Module E VA]

/-- The input `onStalks` is ordinary lisse monodromy applied to an
isomorphism on the Kummer source. Here `qA` is the homomorphism induced
by filling the tame point, and `rA γ` is the lisse realization of the
original Fourier sheaf along `affineKummerOriginalMap k n γ`. The
physical rigidity is Katz's on the original affine line, carried along
the scaling and radicial equivalence of that line. -/
theorem suzukiAiryPhysicalRigidity
    (n ℓ : ℕ) [Fact ℓ.Prime] (κ : kˣ)
    (iZero : I0 →* Γ) (iInf : IInf →* Γ) (d : Γ →* C) (qA : d.ker →* ΓA)
    (r : Representation E Γ V) (gross : Γ →* G n)
    (rA : kˣ → Representation E ΓA VA)
    (changeBase : WittCompactBaseChange ℓ) (scale : WittCompactScaleInvariance ℓ)
    (onStalks : ∀ γ, NormalizedKummerFourierIsoAt k n ℓ κ γ →
      Nonempty (Representation.Equiv (r.comp d.ker.subtype) ((rA γ).comp qA)))
    (fills : ExtendsFiniteMonodromy d iZero qA (gross.comp d.ker.subtype))
    (unramified : ∀ a : (d.comp iZero).ker, gross (iZero a.val) = 1)
    (rigid : ∀ (γ : kˣ) (gA : ΓA →* G n), gA.comp qA = gross.comp d.ker.subtype →
      AffinePhysicallyRigid d iInf qA (rA γ) gA) :
    AiryPhysicalRigidity (n := n) iZero iInf d r gross := by
  obtain ⟨γ, ⟨f⟩⟩ := normalizedKummerFourierIso_actualMaps k n ℓ κ changeBase scale
  exact airyPhysicalRigidity_of_affine d iZero iInf qA r gross (rA γ) fills unramified
    (onStalks γ f) (rigid γ)

/-- Use Katz's original affine physical rigidity, with the isomorphism
of étale groups induced by the scaling and relative power of the inverse
Kummer coordinate. -/
theorem suzukiAiryPhysicalRigidity_of_original
    {ΓO : Type*} [Group ΓO] (n ℓ : ℕ) [Fact ℓ.Prime] (κ : kˣ)
    (iZero : I0 →* Γ) (iInf : IInf →* Γ) (d : Γ →* C) (qA : d.ker →* ΓA)
    (r : Representation E Γ V) (gross : Γ →* G n)
    (rO : Representation E ΓO VA) (φ : kˣ → ΓA ≃* ΓO)
    (changeBase : WittCompactBaseChange ℓ) (scale : WittCompactScaleInvariance ℓ)
    (onStalks : ∀ γ, NormalizedKummerFourierIsoAt k n ℓ κ γ →
      Nonempty (Representation.Equiv (r.comp d.ker.subtype)
        (rO.comp ((φ γ).toMonoidHom.comp qA))))
    (fills : ExtendsFiniteMonodromy d iZero qA (gross.comp d.ker.subtype))
    (unramified : ∀ a : (d.comp iZero).ker, gross (iZero a.val) = 1)
    (original : ∀ (γ : kˣ) (gA : ΓA →* G n), gA.comp qA = gross.comp d.ker.subtype →
      AffinePhysicallyRigid d iInf ((φ γ).toMonoidHom.comp qA) rO
        (gA.comp (φ γ).symm.toMonoidHom)) :
    AiryPhysicalRigidity (n := n) iZero iInf d r gross := by
  exact suzukiAiryPhysicalRigidity n ℓ κ iZero iInf d qA r gross
    (fun γ => rO.comp (φ γ).toMonoidHom) changeBase scale onStalks fills unramified
    (fun γ gA hg => affinePhysicallyRigid_of_isomorphism d iInf qA (φ γ) rO gA (original γ gA hg))

end Suzuki.GrossMonodromy
