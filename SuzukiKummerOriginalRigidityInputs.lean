/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossMonodromyRigidNative

/-! Separate the standard geometric inputs from the Kummer application.
The original affine groups vary with the affine-power geometric point. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open Representation
set_option autoImplicit false

variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
  {Γ K A T I0 IInf : Type*} [Group Γ] [Group K] [Group A] [Group T] [Group I0] [Group IInf]
  {d : Γ →* T} (D : KummerAffineGroupDiagram (K := K) (A := A) d)
  {E V VA : Type} [Field E] [AddCommGroup V] [Module E V] [AddCommGroup VA] [Module E VA]
  {Orig : kˣ → Type*} [∀ γ, Group (Orig γ)]
  (power : ∀ γ : kˣ, A ≃* Orig γ) (original : ∀ γ : kˣ, Representation E (Orig γ) VA)
  (n ℓ : ℕ) [Fact ℓ.Prime] (κ : kˣ)
  (r : Representation E Γ V) (gross : Γ →* G n) (iZero : I0 →* Γ) (iInf : IInf →* Γ)

/-- Lisse monodromy functoriality for the displayed sheaf isomorphism,
over the pointed Kummer cover. -/
def KummerOriginalStalkFunctoriality : Prop :=
  ∀ γ : kˣ, NormalizedKummerFourierIsoAt k n ℓ κ γ →
    Nonempty (Representation.Equiv (r.comp D.cover)
      (((original γ).comp (power γ).toMonoidHom).comp D.fill))

/-- Physical rigidity at the original affine points, with the finite
Gross comparisons and the transported inertia homomorphism. -/
def KummerOriginalPhysicalRigidity : Prop :=
  ∀ (γ : kˣ) (gA : A →* G n), gA.comp D.fillKernel = gross.comp d.ker.subtype →
    AffinePhysicallyRigid d iInf ((power γ).toMonoidHom.comp D.fillKernel)
      (original γ) (gA.comp (power γ).symm.toMonoidHom)

/-- Build the comparison input from functoriality on the original
affine stalks and physical rigidity on their original groups. -/
def KummerRigidityInputs.ofOriginal
    (stalks : KummerOriginalStalkFunctoriality D power original n ℓ κ r)
    (fills : ExtendsFiniteMonodromy d iZero D.fillKernel (gross.comp d.ker.subtype))
    (rigid : KummerOriginalPhysicalRigidity D power original n gross iInf) :
    KummerRigidityInputs (VA := VA) D n ℓ κ iZero iInf r gross where
  affine γ := (original γ).comp (power γ).toMonoidHom
  monodromy γ := stalks γ
  fills := fills
  original γ gA hg := affinePhysicallyRigid_of_isomorphism d iInf D.fillKernel (power γ)
    (original γ) gA (rigid γ gA hg)

end Suzuki.GrossMonodromy
