/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EtaleQuotientRefinement

@[expose] public section
open CategoryTheory CategoryTheory.Limits Algebra TensorProduct
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable (R : Type u) [CommRing R] (I : Ideal R)
  (B : Type u) [CommRing B] [Algebra (R ⧸ I) B] [Algebra R B]
  [IsScalarTower R (R ⧸ I) B]

/-- Evaluation has exactly the extended base ideal as its kernel. -/
theorem etaleNeighborhoodEvaluation_kernel (hB : IsIndEtale (R ⧸ I) B) :
    RingHom.ker (etaleNeighborhoodEvaluation R B).hom.toRingHom =
      I.map (algebraMap R (etaleNeighborhoodColimit R B)) := by
  apply le_antisymm
  · intro x hx
    let F := etaleNeighborhoodDiagram R B
    obtain ⟨j, a, ha⟩ := Types.jointly_surjective_of_isColimit
      (isColimitOfPreserves (forget (CommAlgCat R)) (colimit.isColimit F)) x
    change F.obj j at a
    change (colimit.ι F j).hom a = x at ha
    let f := (colimit.ι F j ≫ etaleNeighborhoodEvaluation R B).hom
    have hfa : f a = 0 := by
      change (etaleNeighborhoodEvaluation R B).hom ((colimit.ι F j).hom a) = 0
      rw [ha]
      exact hx
    obtain ⟨D, hD, g, p, hgp, hga⟩ := etale_quotient_kernel_refinement R I B hB
      (F.obj j) f a hfa
    haveI := hD
    obtain ⟨k, hk⟩ := (etaleNeighborhoodEvaluation_bijective R B D).surjective
      (CommAlgCat.ofHom p)
    have hki : CommAlgCat.ofHom g ≫ k = colimit.ι F j := by
      apply (etaleNeighborhoodEvaluation_bijective R B (F.obj j)).injective
      exact (Category.assoc _ _ _).trans
        ((congrArg (CommAlgCat.ofHom g ≫ ·) hk).trans (CommAlgCat.hom_ext hgp))
    have hpoint : k.hom (g a) = x :=
      (congrArg (fun t : F.obj j ⟶ etaleNeighborhoodColimit R B => t.hom a) hki).trans ha
    have hm := Ideal.mem_map_of_mem k.hom.toRingHom hga
    have hid : (I.map (algebraMap R D)).map k.hom.toRingHom =
        I.map (algebraMap R (etaleNeighborhoodColimit R B)) :=
      (Ideal.map_map _ _).trans (congrArg (fun t => I.map t) k.hom.comp_algebraMap)
    exact hpoint ▸ (hid ▸ hm)
  · rw [Ideal.map_le_iff_le_comap]
    intro r hr
    change (etaleNeighborhoodEvaluation R B).hom
      (algebraMap R (etaleNeighborhoodColimit R B) r) = 0
    rw [(etaleNeighborhoodEvaluation R B).hom.commutes,
      IsScalarTower.algebraMap_apply R (R ⧸ I) B]
    change algebraMap (R ⧸ I) B (Ideal.Quotient.mk I r) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]

/-- The quotient comparison in Bhatt–Scholze Lemma 2.2.12, constructed
from evaluation and its proved kernel and surjectivity. -/
noncomputable def henselizationQuotientEquiv (hB : IsIndEtale (R ⧸ I) B) :
    ((etaleNeighborhoodColimit R B) ⧸ I.map (algebraMap R (etaleNeighborhoodColimit R B)))
      ≃ₐ[R ⧸ I] B :=
  AlgEquiv.extendScalarsOfSurjective (R := R) Ideal.Quotient.mk_surjective
    ((Ideal.quotientEquivAlgOfEq R (etaleNeighborhoodEvaluation_kernel R I B hB).symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective
        (etaleNeighborhoodEvaluation_surjective R (R ⧸ I) B Ideal.Quotient.mk_surjective hB)))

theorem henselizationQuotientEquiv_mk (hB : IsIndEtale (R ⧸ I) B)
    (x : etaleNeighborhoodColimit R B) :
    henselizationQuotientEquiv R I B hB (Ideal.Quotient.mk _ x) =
      (etaleNeighborhoodEvaluation R B).hom x := by
  simp [henselizationQuotientEquiv, Ideal.quotientKerAlgEquivOfSurjective]
  rfl

/-- Base change back to the quotient recovers the given ind-étale algebra. -/
noncomputable def henselizationQuotientBaseChangeEquiv (hB : IsIndEtale (R ⧸ I) B) :
    (R ⧸ I) ⊗[R] (etaleNeighborhoodColimit R B) ≃ₐ[R ⧸ I] B :=
  (Algebra.TensorProduct.quotIdealMapEquivQuotTensor (etaleNeighborhoodColimit R B) I).symm.trans
    (henselizationQuotientEquiv R I B hB)

end Ladic
