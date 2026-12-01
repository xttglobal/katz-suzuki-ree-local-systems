/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EtaleCoequalizingQuotient
public import Mathlib.RingTheory.Nakayama

@[expose] public section
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- An étale quotient whose kernel lies in the Jacobson radical is trivial. -/
theorem etale_quotient_ideal_eq_bot (R : Type u) [CommRing R] (I : Ideal R)
    [Algebra.Etale R (R ⧸ I)] (hI : I ≤ Ideal.jacobson ⊥) : I = ⊥ := by
  have hfg : I.FG := by
    have h := Algebra.FinitePresentation.ker_fG_of_surjective (Ideal.Quotient.mkₐ R I)
      Ideal.Quotient.mk_surjective
    change (RingHom.ker (Ideal.Quotient.mk I)).FG at h
    simpa only [Ideal.mk_ker] using h
  have hid : IsIdempotentElem I := by
    simpa only [Ideal.Quotient.algebraMap_eq, Ideal.mk_ker] using
      (Algebra.FormallyEtale.iff_of_surjective (R := R) (S := R ⧸ I)
        Ideal.Quotient.mk_surjective).mp
        (inferInstanceAs (Algebra.FormallyEtale R (R ⧸ I)))
  exact Submodule.eq_bot_of_le_smul_of_le_jacobson_bot I I hfg
    (by simpa only [Ideal.smul_eq_mul] using hid.eq.ge) hI

/-- Unramified maps are determined by their reduction modulo a Jacobson ideal. -/
theorem unramified_comp_quotient_injective (R A B : Type u)
    [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [Algebra.EssFiniteType R A] [Algebra.FormallyUnramified R A]
    (I : Ideal B) (hI : I ≤ Ideal.jacobson ⊥) :
    Function.Injective (fun f : A →ₐ[R] B => (Ideal.Quotient.mkₐ R I).comp f) := by
  intro f g h
  obtain ⟨J, hJ, heq, hker⟩ := unramified_coequalizing_quotient R A B (B ⧸ I)
    f g (Ideal.Quotient.mkₐ R I) h
  haveI := hJ
  have hJI : J ≤ I := by
    change J ≤ RingHom.ker (Ideal.Quotient.mk I) at hker
    simpa only [Ideal.mk_ker] using hker
  have hzero := etale_quotient_ideal_eq_bot B J (hJI.trans hI)
  ext a
  have ha : f a - g a ∈ J := Ideal.Quotient.eq.mp (DFunLike.congr_fun heq a)
  exact sub_eq_zero.mp (by simpa [hzero] using ha)

end Ladic
