/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossMonodromyRigidityApplication
import SuzukiGrossMonodromyKummerAffine
import SuzukiGrossMonodromyKummerSubgroup

/-! Physical rigidity on the Kummer subgroup with its homomorphism to
the filled inverse-coordinate affine line. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open AlgebraicGeometry CategoryTheory Ladic Representation
set_option autoImplicit false

section GroupTransport
variable {E Γ K A C : Type*} [Field E] [Group Γ] [Group K] [Group A] [Group C]
  {V W₀ : Type*} [AddCommGroup V] [Module E V] [AddCommGroup W₀] [Module E W₀]

theorem equivOnCoverKernel
    (d : Γ →* C) (e : K ≃* d.ker) (cover : K →* Γ) (fill : K →* A)
    (overCover : d.ker.subtype.comp e.toMonoidHom = cover)
    (r : Representation E Γ V) (s : Representation E A W₀)
    (iso : Nonempty (Representation.Equiv (r.comp cover) (s.comp fill))) :
    Nonempty (Representation.Equiv (r.comp d.ker.subtype) (s.comp (fill.comp e.symm.toMonoidHom))) := by
  obtain ⟨l⟩ := iso
  refine ⟨Representation.Equiv.mk l.toLinearEquiv (fun g => ?_)⟩
  have h : cover (e.symm g) = g.val := by
    rw [← overCover]
    change (e (e.symm g)).val = _
    rw [MulEquiv.apply_symm_apply]
  have w := l.toIntertwiningMap.isIntertwining' (e.symm g)
  change l.toLinearEquiv.toLinearMap ∘ₗ r (cover (e.symm g)) =
    s (fill (e.symm g)) ∘ₗ l.toLinearEquiv.toLinearMap at w
  rw [h] at w
  exact w
end GroupTransport

section Diagram
variable {Γ K A C : Type*} [Group Γ] [Group K] [Group A] [Group C]

/-- The Kummer source group with its maps to the punctured comparison
line and to the affine line after filling. -/
structure KummerAffineGroupDiagram (d : Γ →* C) where
  cover : K →* Γ
  fill : K →* A
  identify : K ≃* d.ker
  overCover : d.ker.subtype.comp identify.toMonoidHom = cover

def KummerAffineGroupDiagram.fillKernel {d : Γ →* C}
    (D : KummerAffineGroupDiagram (K := K) (A := A) d) : d.ker →* A :=
  D.fill.comp D.identify.symm.toMonoidHom

variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
  {E : Type} [Field E] {V VA : Type} [AddCommGroup V] [Module E V] [FiniteDimensional E V]
  [AddCommGroup VA] [Module E VA] {I0 IInf : Type*} [Group I0] [Group IInf]

/-- Standard geometric inputs at the specified group diagram. The
monodromy comparison is functoriality of the lisse stalk on a supplied
sheaf isomorphism. The extension is the finite étale inertia criterion
and physical rigidity is that of the original affine Airy sheaf,
transported along its specified affine power isomorphism. -/
structure KummerRigidityInputs {d : Γ →* C} (D : KummerAffineGroupDiagram (K := K) (A := A) d)
    (n ℓ : ℕ) [Fact ℓ.Prime] (κ : kˣ) (iZero : I0 →* Γ) (iInf : IInf →* Γ)
    (r : Representation E Γ V) (gross : Γ →* G n) where
  affine : kˣ → Representation E A VA
  monodromy (γ : kˣ) : NormalizedKummerFourierIsoAt k n ℓ κ γ →
    Nonempty (Representation.Equiv (r.comp D.cover) ((affine γ).comp D.fill))
  fills : ExtendsFiniteMonodromy d iZero D.fillKernel (gross.comp d.ker.subtype)
  original (γ : kˣ) (gA : A →* G n) : gA.comp D.fillKernel = gross.comp d.ker.subtype →
    AffinePhysicallyRigid d iInf D.fillKernel (affine γ) gA

theorem KummerRigidityInputs.rigid {d : Γ →* C} (D : KummerAffineGroupDiagram (K := K) (A := A) d)
    (n ℓ : ℕ) [Fact ℓ.Prime] (κ : kˣ) (iZero : I0 →* Γ) (iInf : IInf →* Γ)
    (r : Representation E Γ V) (gross : Γ →* G n)
    (inputs : KummerRigidityInputs (VA := VA) D n ℓ κ iZero iInf r gross)
    (changeBase : WittCompactBaseChange ℓ) (scale : WittCompactScaleInvariance ℓ)
    (unramified : ∀ a : (d.comp iZero).ker, gross (iZero a.val) = 1) :
    AiryPhysicalRigidity (n := n) iZero iInf d r gross := by
  apply suzukiAiryPhysicalRigidity n ℓ κ iZero iInf d D.fillKernel r gross inputs.affine
    changeBase scale _ inputs.fills unramified inputs.original
  intro γ iso
  exact equivOnCoverKernel d D.identify D.cover D.fill D.overCover r
    (inputs.affine γ) (inputs.monodromy γ iso)

end Diagram

section Kummer
variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k] {Ω : Type} [Field Ω] [IsAlgClosed Ω]
  (n : ℕ) (ξ : Spec (.of Ω) ⟶ multiplicativeLine k)
  (action : Multiplicative (ZMod (e n)) →* Aut (kummerCover k n))
  (z : (torusFiber ξ).obj (kummerCover k n))
  (regular : torsorRegular ξ (kummerCover k n) action z)
  (comparison : ConnectedRegularCoverSubgroup)

local notation "Γ" => FiniteEtaleFundamentalGroup ξ
local notation "deck" => torsorFiberMonodromy (torusFiber ξ) (kummerCover k n) action z regular
local notation "ζ" => filledKummerPoint n ξ z

/-- Instantiate the abstract diagram with the checked maps. -/
def nativeKummerAffineDiagram :
    KummerAffineGroupDiagram (K := FiniteEtaleFundamentalGroup z.val)
      (A := FiniteEtaleFundamentalGroup ζ) (deck) where
  cover := nativePointedCoverFundamentalMap ξ (kummerCover k n) z
  fill := nativeKummerSourceFillingMap n ξ z
  identify := nativeKummerSubgroupEquiv n ξ action z regular comparison
  overCover := nativeKummerSubgroupEquiv_over n ξ action z regular comparison

theorem nativeKummerAffineDiagram_fillKernel :
    (nativeKummerAffineDiagram n ξ action z regular comparison).fillKernel =
      filledKummerFundamentalMap n ξ action z regular comparison := rfl

variable {E : Type} [Field E] {V VA : Type} [AddCommGroup V] [Module E V] [FiniteDimensional E V]
  [AddCommGroup VA] [Module E VA] {I0 IInf : Type*} [Group I0] [Group IInf]

/-- The normalized original Airy rigidity on the Kummer subgroup and its
map to the filled inverse-coordinate affine line. -/
theorem nativeSuzukiAiryPhysicalRigidity
    (ℓ : ℕ) [Fact ℓ.Prime] (κ : kˣ)
    (iZero : I0 →* Γ) (iInf : IInf →* Γ)
    (r : Representation E Γ V) (gross : Γ →* G n)
    (inputs : KummerRigidityInputs (VA := VA) (nativeKummerAffineDiagram n ξ action z regular comparison)
      n ℓ κ iZero iInf r gross)
    (changeBase : WittCompactBaseChange ℓ) (scale : WittCompactScaleInvariance ℓ)
    (unramified : ∀ a : ((deck).comp iZero).ker, gross (iZero a.val) = 1) :
    AiryPhysicalRigidity (n := n) iZero iInf (deck) r gross :=
  KummerRigidityInputs.rigid (nativeKummerAffineDiagram n ξ action z regular comparison)
    n ℓ κ iZero iInf r gross inputs changeBase scale unramified

end Kummer
end Suzuki.GrossMonodromy
