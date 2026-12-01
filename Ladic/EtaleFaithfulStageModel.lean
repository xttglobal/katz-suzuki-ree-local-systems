/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EtaleFiniteStageModel
public import Ladic.EtaleFaithfulStage

@[expose] public section
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- A faithfully flat étale algebra over a filtered ring colimit has a
faithfully flat étale model at a stage. This is the finite-stage cover
descent used in BS Lemma 5.1.1. -/
theorem etale_exists_faithfullyFlat_stage_model
    {J : Type u} [SmallCategory J] [IsFiltered J]
    (F : J ⥤ CommRingCat.{u}) (c : Cocone F) (hc : IsColimit c)
    (A : Type u) [CommRing A] [Algebra c.pt A]
    [Algebra.Etale c.pt A] [Module.FaithfullyFlat c.pt A] :
    ∃ (i : J) (A₀ : Type u) (_ : CommRing A₀) (_ : Algebra (F.obj i) A₀),
      Algebra.Etale (F.obj i) A₀ ∧ Module.FaithfullyFlat (F.obj i) A₀ ∧
      letI : Algebra (F.obj i) c.pt := (c.ι.app i).hom.toAlgebra
      Nonempty (A ≃ₐ[c.pt] c.pt ⊗[F.obj i] A₀) := by
  obtain ⟨i, A₀, hA₀, hAlg, he, ⟨e⟩⟩ := etale_exists_stage_model F c hc A
  letI := hA₀
  letI := hAlg
  haveI := he
  letI : Algebra (F.obj i) c.pt := (c.ι.app i).hom.toAlgebra
  have ht : Module.FaithfullyFlat c.pt (c.pt ⊗[F.obj i] A₀) :=
    Module.FaithfullyFlat.of_linearEquiv c.pt A e.symm.toLinearEquiv
  obtain ⟨j, f, hf⟩ := etale_exists_faithfullyFlat_stage F c hc i A₀ ht
  letI : Algebra (F.obj i) (F.obj j) := (F.map f).hom.toAlgebra
  letI : Algebra (F.obj j) c.pt := (c.ι.app j).hom.toAlgebra
  haveI : IsScalarTower (F.obj i) (F.obj j) c.pt := .of_algebraMap_eq (fun x =>
    (congrArg (fun k : F.obj i ⟶ c.pt => k.hom x) (c.w f)).symm)
  refine ⟨j, (F.obj j) ⊗[F.obj i] A₀, inferInstance, inferInstance,
    inferInstance, hf, ?_⟩
  exact ⟨e.trans
    (Algebra.TensorProduct.cancelBaseChange (F.obj i) (F.obj j) c.pt c.pt A₀).symm⟩

end Ladic
