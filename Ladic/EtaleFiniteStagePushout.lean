/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.TensorModelPushout
public import Ladic.EtaleFaithfulStageModel
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.RingHom.FaithfullyFlat

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- A faithfully flat étale cover of an algebra colimit descends to a
faithfully flat étale stage map and a pushout square of R-algebras. -/
theorem etale_exists_faithfullyFlat_stage_pushout (R : Type u) [CommRing R]
    {J : Type u} [SmallCategory J] [IsFiltered J]
    (F : J ⥤ CommAlgCat.{u} R) (c : Cocone F) (hc : IsColimit c)
    (T : CommAlgCat.{u} R) (g : c.pt ⟶ T)
    (he : g.hom.toRingHom.Etale) (hf : g.hom.toRingHom.FaithfullyFlat) :
    ∃ (i : J) (A : CommAlgCat.{u} R) (f : F.obj i ⟶ A) (k : A ⟶ T),
      f.hom.toRingHom.Etale ∧ f.hom.toRingHom.FaithfullyFlat ∧
        IsPushout (c.ι.app i) f g k := by
  haveI : IsConnected J := IsFiltered.isConnected J
  letI : Algebra c.pt T := g.hom.toRingHom.toAlgebra
  haveI : Algebra.Etale c.pt T := he
  haveI : Module.FaithfullyFlat c.pt T := hf
  obtain ⟨i, A, hA, hAlg, hEt, hFF, ⟨e⟩⟩ :=
    @etale_exists_faithfullyFlat_stage_model J inferInstance inferInstance
      (F ⋙ forget₂ (CommAlgCat R) CommRingCat)
      ((forget₂ (CommAlgCat R) CommRingCat).mapCocone c)
      (isColimitOfPreserves (forget₂ (CommAlgCat R) CommRingCat) hc) T inferInstance
      (inferInstanceAs (Algebra c.pt T)) (inferInstanceAs (Algebra.Etale c.pt T))
      (inferInstanceAs (Module.FaithfullyFlat c.pt T))
  letI := hA
  letI : Algebra (F.obj i) A := hAlg
  letI : Algebra R A := Algebra.compHom A (algebraMap R (F.obj i))
  letI : Algebra (F.obj i) c.pt := (c.ι.app i).hom.toRingHom.toAlgebra
  haveI : IsScalarTower R (F.obj i) A := .of_algebraMap_eq' rfl
  haveI : IsScalarTower R (F.obj i) c.pt :=
    .of_algebraMap_eq' (c.ι.app i).hom.comp_algebraMap.symm
  haveI : IsScalarTower R c.pt T := .of_algebraMap_eq' g.hom.comp_algebraMap.symm
  obtain ⟨k, hk⟩ := commAlg_tensor_model_isPushout R (F.obj i) c.pt A T e
  refine ⟨i, CommAlgCat.of R A, CommAlgCat.ofHom (IsScalarTower.toAlgHom R (F.obj i) A), k,
    RingHom.etale_algebraMap.mpr hEt, RingHom.faithfullyFlat_algebraMap_iff.mpr hFF, ?_⟩
  exact hk

end Ladic
