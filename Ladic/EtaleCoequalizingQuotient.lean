/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Finiteness.Ideal

@[expose] public section
open TensorProduct
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- A quotient by a finitely generated idempotent ideal is étale. -/
theorem etale_quotient_of_fg_idempotent {B : Type*} [CommRing B]
    (I : Ideal B) (hfg : I.FG) (hid : IsIdempotentElem I) :
    Algebra.Etale B (B ⧸ I) := by
  haveI : Algebra.FormallyEtale B (B ⧸ I) :=
    (Algebra.FormallyEtale.iff_of_surjective (Ideal.Quotient.mk_surjective)).mpr
      (by simpa only [Ideal.Quotient.algebraMap_eq, Ideal.mk_ker] using hid)
  haveI : Algebra.FinitePresentation B (B ⧸ I) := Algebra.FinitePresentation.quotient hfg
  exact ⟨inferInstance, inferInstance⟩

/-- Two maps from an essentially finite type unramified algebra can be coequalized
by an étale quotient, retaining any common factorization to a target algebra. -/
theorem unramified_coequalizing_quotient
    (R A B C : Type u) [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    [Algebra R A] [Algebra R B] [Algebra R C]
    [Algebra.EssFiniteType R A] [Algebra.FormallyUnramified R A]
    (f g : A →ₐ[R] B) (k : B →ₐ[R] C) (hk : k.comp f = k.comp g) :
    ∃ I : Ideal B, Algebra.Etale B (B ⧸ I) ∧
      (Ideal.Quotient.mkₐ R I).comp f = (Ideal.Quotient.mkₐ R I).comp g ∧
      I ≤ RingHom.ker k.toRingHom := by
  let h := Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)
  let J := KaehlerDifferential.ideal R A
  let I := J.map h.toRingHom
  have hJ : IsIdempotentElem J := (Ideal.cotangent_subsingleton_iff J).mp
    (inferInstanceAs (Subsingleton Ω[A⁄R]))
  have hI : IsIdempotentElem I := by
    change J.map h.toRingHom * J.map h.toRingHom = J.map h.toRingHom
    rw [← Ideal.map_mul, hJ.eq]
  refine ⟨I, etale_quotient_of_fg_idempotent I
    (Ideal.FG.map (KaehlerDifferential.ideal_fg R A) h.toRingHom) hI, ?_, ?_⟩
  · apply AlgHom.ext
    intro a
    change Ideal.Quotient.mk I (f a) = Ideal.Quotient.mk I (g a)
    apply Eq.symm
    apply Ideal.Quotient.eq.mpr
    simpa [I, J, h] using Ideal.mem_map_of_mem h.toRingHom
      (KaehlerDifferential.one_smul_sub_smul_one_mem_ideal R a)
  · have hkpoint (a : A) : k (f a) = k (g a) := DFunLike.congr_fun hk a
    have hkh : k.comp h = (k.comp f).comp (Algebra.TensorProduct.lmul' R (S := A)) := by
      ext a <;> simp [h, AlgHom.comp_apply, hkpoint]
    apply Ideal.map_le_iff_le_comap.mpr
    intro z hz
    change k (h z) = 0
    have hz' : Algebra.TensorProduct.lmul' R (S := A) z = 0 := hz
    exact (DFunLike.congr_fun hkh z).trans (by simp [AlgHom.comp_apply, hz'])

end Ladic
