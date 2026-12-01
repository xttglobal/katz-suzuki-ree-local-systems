/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ClassGroupPicardFractionalRepresentative
import Ladic.RingEquivSemilinearPicardBaseChange

/-! Naturality of the class-group/Picard isomorphism under the
fractional-ideal ring-isomorphism action and tensor base change. -/
noncomputable section
namespace Ladic
open scoped nonZeroDivisors
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]

theorem classGroupMulEquiv_fractionalRepresentative (g : R ≃+* S)
    (I : (FractionalIdeal R⁰ (FractionRing R))ˣ) :
    ClassGroup.mulEquiv g (ClassGroup.mk (FractionRing R) I) =
      ClassGroup.mk (FractionRing S)
        (Units.mapEquiv (FractionalIdeal.ringEquivOfRingEquiv
          (FractionRing R) (FractionRing S) g).toMulEquiv I) := by
  apply (ClassGroup.equiv (FractionRing S)).injective
  simp [ClassGroup.mulEquiv, ClassGroup.equiv_mk,
    FractionalIdeal.canonicalEquiv_self, Units.mapEquiv]

theorem classGroupEquivPic_ringEquiv_naturality (g : R ≃+* S) (x : ClassGroup R) :
    ClassGroup.equivPic S (ClassGroup.mulEquiv g x) =
      CommRing.Pic.mapRingHom g.toRingHom (ClassGroup.equivPic R x) := by
  refine ClassGroup.induction (FractionRing R) (fun I => ?_) x
  rw [classGroupMulEquiv_fractionalRepresentative,
    classGroupEquivPic_fractionalRepresentative,
    classGroupEquivPic_fractionalRepresentative]
  let J := FractionalIdeal.unitsMulEquivSubmodule I
  let I' := Units.mapEquiv (FractionalIdeal.ringEquivOfRingEquiv
    (FractionRing R) (FractionRing S) g).toMulEquiv I
  let J' := FractionalIdeal.unitsMulEquivSubmodule I'
  letI : RingHomInvPair g.toRingHom g.symm.toRingHom := RingHomInvPair.of_ringEquiv g
  letI : RingHomInvPair g.symm.toRingHom g.toRingHom := RingHomInvPair.of_ringEquiv g.symm
  letI : RingHomInvPair (g : R →+* S) (g.symm : S →+* R) := RingHomInvPair.of_ringEquiv g
  letI : RingHomInvPair (g.symm : S →+* R) (g : R →+* S) := RingHomInvPair.of_ringEquiv g.symm
  let θ : LinearEquiv (g : R →+* S) (σ' := (g.symm : S →+* R))
      (FractionRing R) (FractionRing S) :=
    IsFractionRing.semilinearEquivOfRingEquiv (FractionRing R) (FractionRing S) g
  have e : LinearEquiv g.toRingHom (σ' := g.symm.toRingHom) J J' :=
    Submodule.equivMapOfInjective θ.toLinearMap θ.injective J.val
  exact (picardMapRingEquiv_semilinear_mk g e).symm

end Ladic
