/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossMonodromy
import SuzukiGrossMonodromyKummerAiry

/-! Apply the physical rigidity on the original affine line after filling
the tame point on the Kummer line. The finite Gross monodromy extends
by the usual étale inertia criterion. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open Representation

variable {E : Type} [Field E]
variable {Γ ΓA I0 IInf C : Type*} [Group Γ] [Group ΓA] [Group I0] [Group IInf] [Group C]
variable {V VA : Type} [AddCommGroup V] [Module E V] [FiniteDimensional E V]
  [AddCommGroup VA] [Module E VA]

section Restriction
variable {G H : Type*} [Group G] [Group H]
  {V₁ V₂ : Type*} [AddCommGroup V₁] [Module E V₁] [AddCommGroup V₂] [Module E V₂]
  {r : Representation E G V₁} {s : Representation E G V₂}

private def restrictEquiv (equiv : r.Equiv s) (f : H →* G) :
    Representation.Equiv (r.comp f) (s.comp f) :=
  Representation.Equiv.mk equiv.toLinearEquiv (fun h => equiv.toIntertwiningMap.isIntertwining' (f h))
end Restriction

variable (d : Γ →* C) (iZero : I0 →* Γ) (iInf : IInf →* Γ) (qA : d.ker →* ΓA)
variable {n : ℕ}

/-- Physical rigidity of an affine lisse system, at the only point of its
projective compactification omitted from the affine line. The local
equivalence forces the comparator to have the same rank. -/
def AffinePhysicallyRigid (rA : Representation E ΓA VA) (gA : ΓA →* G n) : Prop :=
  ∀ t : Representation E (G n) (W n E),
    let sA := t.comp gA
    Nonempty (Representation.Equiv (rA.comp (qA.comp (kummerInertia d iInf)))
      (sA.comp (qA.comp (kummerInertia d iInf)))) →
    Nonempty (rA.Equiv sA)

/-- The consequence of the profinite inertia criterion needed here.
It applies to monodromy into a finite deck group of a finite-étale cover;
extension is along the map from the punctured curve to the filled curve.
Stating the finite-image criterion avoids an abstract normal-closure
statement about quotients of profinite groups. -/
def ExtendsFiniteMonodromy {H : Type} [Group H] (g : d.ker →* H) : Prop :=
  (∀ a : (d.comp iZero).ker, g (kummerInertia d iZero a) = 1) →
    ∃ gA : ΓA →* H, gA.comp qA = g

/-- The geometric Kummer and filling maps yield exactly the rigidity
condition used in the finite character comparison. The Airy isomorphism
on the punctured Kummer line comes from its phase identity. -/
theorem airyPhysicalRigidity_of_affine
    (r : Representation E Γ V) (g : Γ →* G n)
    (rA : Representation E ΓA VA)
    (extend : ExtendsFiniteMonodromy d iZero qA (g.comp d.ker.subtype))
    (unramified : ∀ a : (d.comp iZero).ker, g (iZero a.val) = 1)
    (phaseIso : Nonempty (Representation.Equiv (r.comp d.ker.subtype) (rA.comp qA)))
    (rigid : ∀ gA : ΓA →* G n, gA.comp qA = g.comp d.ker.subtype →
      AffinePhysicallyRigid d iInf qA rA gA) :
    AiryPhysicalRigidity (n := n) iZero iInf d r g := by
  obtain ⟨gA, hg⟩ := extend unramified
  obtain ⟨phase⟩ := phaseIso
  dsimp only [AiryPhysicalRigidity]
  intro t _ _ eqLocal
  let sA := t.comp gA
  let s := t.comp g
  have hs : sA.comp qA = s.comp d.ker.subtype := by
    apply MonoidHom.ext
    intro x
    exact congrArg t (DFunLike.congr_fun hg x)
  let up := kummerInertia d iInf
  have hsLocal : (sA.comp qA).comp up = s.comp (iInf.comp (d.comp iInf).ker.subtype) := by
    rw [hs]
    rfl
  obtain ⟨localEquiv⟩ := eqLocal
  have nativeLocal : Nonempty (Representation.Equiv (rA.comp (qA.comp up)) (sA.comp (qA.comp up))) := by
    rw [← MonoidHom.comp_assoc, ← MonoidHom.comp_assoc, hsLocal]
    exact ⟨(restrictEquiv phase up).symm.trans localEquiv⟩
  obtain ⟨global⟩ := rigid gA hg t nativeLocal
  have pulled := phase.trans (restrictEquiv global qA)
  exact hs ▸ (show Nonempty (Representation.Equiv (r.comp d.ker.subtype) (sA.comp qA)) from ⟨pulled⟩)

/-- Physical rigidity transports under an isomorphism of the affine
étale groups, with the wild inertia homomorphism transported along it.
The comparator remains a representation of the same finite Gross
cover. -/
theorem affinePhysicallyRigid_of_isomorphism {ΓO : Type*} [Group ΓO]
    (γ : ΓA ≃* ΓO) (rO : Representation E ΓO VA) (gA : ΓA →* G n)
    (original : AffinePhysicallyRigid d iInf (γ.toMonoidHom.comp qA) rO
      (gA.comp γ.symm.toMonoidHom)) :
    AffinePhysicallyRigid d iInf qA (rO.comp γ.toMonoidHom) gA := by
  dsimp only [AffinePhysicallyRigid]
  intro t localEquiv
  let s := t.comp gA
  let sO := t.comp (gA.comp γ.symm.toMonoidHom)
  have hs : sO.comp γ.toMonoidHom = s := by
    apply MonoidHom.ext
    intro x
    change t (gA (γ.symm (γ x))) = t (gA x)
    rw [MulEquiv.symm_apply_apply]
  let j := qA.comp (kummerInertia d iInf)
  have hsLocal : sO.comp (γ.toMonoidHom.comp j) = s.comp j := by
    rw [← MonoidHom.comp_assoc, hs]
  have localO : Nonempty (Representation.Equiv
      (rO.comp (γ.toMonoidHom.comp j)) (sO.comp (γ.toMonoidHom.comp j))) := by
    rw [hsLocal]
    exact localEquiv
  obtain ⟨g⟩ := original t localO
  change Nonempty (Representation.Equiv (rO.comp γ.toMonoidHom) s)
  rw [← hs]
  exact ⟨restrictEquiv g γ.toMonoidHom⟩

end Suzuki.GrossMonodromy
