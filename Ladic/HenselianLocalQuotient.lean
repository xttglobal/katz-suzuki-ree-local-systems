/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.HenselianEtaleCriterion
public import Ladic.HenselianSurjective

@[expose] public section
open IsLocalRing Polynomial
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Unramified maps are determined after any map with Jacobson kernel. -/
theorem unramified_postcomp_injective_of_jacobson (R A B C : Type u)
    [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    [Algebra R A] [Algebra R B] [Algebra R C]
    [Algebra.EssFiniteType R A] [Algebra.FormallyUnramified R A]
    (k : B →ₐ[R] C) (hk : RingHom.ker k.toRingHom ≤ Ideal.jacobson ⊥) :
    Function.Injective (fun f : A →ₐ[R] B => k.comp f) := by
  intro f g h
  obtain ⟨J, hJ, heq, hker⟩ := unramified_coequalizing_quotient R A B C f g k h
  haveI := hJ
  have hz := etale_quotient_ideal_eq_bot B J (hker.trans hk)
  ext a
  have ha : f a - g a ∈ J := Ideal.Quotient.eq.mp (DFunLike.congr_fun heq a)
  exact sub_eq_zero.mp (by simpa only [hz, Ideal.mem_bot] using ha)

/-- Étale points over every proper quotient of a henselian local ring lift uniquely. -/
theorem henselianLocal_etale_quotient_comp_bijective (R A : Type u)
    [CommRing R] [CommRing A] [HenselianLocalRing R] [Algebra R A] [Algebra.Etale R A]
    (I : Ideal R) (hI : I ≠ ⊤) :
    Function.Bijective (fun f : A →ₐ[R] R => (Ideal.Quotient.mkₐ R I).comp f) := by
  have hIm := le_maximalIdeal hI
  have hj := hIm.trans (maximalIdeal_le_jacobson (⊥ : Ideal R))
  refine ⟨unramified_comp_quotient_injective R A R I hj, ?_⟩
  letI : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  letI : IsLocalRing (R ⧸ I) := IsLocalRing.of_surjective' (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective
  let k : R ⧸ I →ₐ[R] ResidueField R := Ideal.Quotient.liftₐ I
    (Ideal.Quotient.mkₐ R (maximalIdeal R))
    (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hIm ha))
  have hk : Function.Surjective k := Ideal.Quotient.lift_surjective_of_surjective I
    (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hIm ha)) residue_surjective
  have hker : RingHom.ker k.toRingHom ≤ Ideal.jacobson ⊥ := by
    rw [ker_eq_maximalIdeal k.toRingHom hk]
    exact maximalIdeal_le_jacobson ⊥
  intro f
  obtain ⟨g, hg⟩ := (henselianLocal_etale_comp_bijective R A).surjective (k.comp f)
  refine ⟨g, unramified_postcomp_injective_of_jacobson R A (R ⧸ I) (ResidueField R)
    k hker ?_⟩
  change (k.comp (Ideal.Quotient.mkₐ R I)).comp g = k.comp f
  rw [show k.comp (Ideal.Quotient.mkₐ R I) =
    Ideal.Quotient.mkₐ R (maximalIdeal R) from Ideal.Quotient.liftₐ_comp ..]
  exact hg

/-- A henselian local ring is henselian along any proper ideal. -/
theorem henselianRing_of_henselianLocal (R : Type u) [CommRing R] [HenselianLocalRing R]
    (I : Ideal R) (hI : I ≠ ⊤) : HenselianRing R I :=
  henselianRing_of_standardEtale_lifting R I
    ((le_maximalIdeal hI).trans (maximalIdeal_le_jacobson ⊥))
    (fun P => (henselianLocal_etale_quotient_comp_bijective R P.Ring I hI).surjective)

end Ladic
