/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ClassGroupPicardRingEquivNaturality
import Mathlib.RingTheory.Ideal.Maps

/-! The fractional-ideal class-group action on an integral ideal is its
ideal image. This supplies point-divisor naturality without assuming
Picard/elliptic equivariance. -/
noncomputable section
namespace Ladic
open scoped nonZeroDivisors
set_option autoImplicit false
variable {R S : Type*} [CommRing R] [IsDedekindDomain R]
  [CommRing S] [IsDedekindDomain S]

theorem fractionalIdealRingEquiv_coeIdeal (e : R ≃+* S) (I : Ideal R) :
    FractionalIdeal.ringEquivOfRingEquiv (FractionRing R) (FractionRing S) e
      (I : FractionalIdeal R⁰ (FractionRing R)) =
        (I.map e.toRingHom : FractionalIdeal S⁰ (FractionRing S)) := by
  apply FractionalIdeal.ext
  intro z
  change z ∈ (FractionalIdeal.ringEquivOfRingEquiv
    (FractionRing R) (FractionRing S) e
    (I : FractionalIdeal R⁰ (FractionRing R))).val ↔ _
  rw [FractionalIdeal.ringEquivOfRingEquiv_apply_val, Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, hxe⟩
    obtain ⟨a, ha, rfl⟩ := (FractionalIdeal.mem_coeIdeal R⁰).mp hx
    apply (FractionalIdeal.mem_coeIdeal S⁰).mpr
    refine ⟨e a, (Ideal.mem_map_of_equiv e _).mpr ⟨a, ha, rfl⟩, ?_⟩
    exact (IsFractionRing.semilinearEquivOfRingEquiv_algebraMap
      (FractionRing R) (FractionRing S) e a).symm.trans hxe
  · intro hz
    obtain ⟨b, hb, hbz⟩ := (FractionalIdeal.mem_coeIdeal S⁰).mp hz
    obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_of_equiv e b).mp hb
    refine ⟨algebraMap R (FractionRing R) a,
      FractionalIdeal.mem_coeIdeal_of_mem R⁰ ha, ?_⟩
    exact (IsFractionRing.semilinearEquivOfRingEquiv_algebraMap
      (FractionRing R) (FractionRing S) e a).trans hbz

theorem classGroupMulEquiv_integralIdeal (e : R ≃+* S)
    (I : Ideal R) (J : Ideal S) (hI : I ∈ nonZeroDivisors (Ideal R))
    (hJ : J ∈ nonZeroDivisors (Ideal S)) (hIJ : I.map e.toRingHom = J) :
    ClassGroup.mulEquiv e (ClassGroup.mk0 ⟨I, hI⟩) =
      ClassGroup.mk0 ⟨J, hJ⟩ := by
  rw [← ClassGroup.mk_mk0 (FractionRing R),
    classGroupMulEquiv_fractionalRepresentative,
    ← ClassGroup.mk_mk0 (FractionRing S)]
  apply congrArg (ClassGroup.mk (FractionRing S))
  apply Units.ext
  change FractionalIdeal.ringEquivOfRingEquiv (FractionRing R) (FractionRing S) e
      (I : FractionalIdeal R⁰ (FractionRing R)) =
    (J : FractionalIdeal S⁰ (FractionRing S))
  rw [fractionalIdealRingEquiv_coeIdeal, hIJ]

end Ladic
