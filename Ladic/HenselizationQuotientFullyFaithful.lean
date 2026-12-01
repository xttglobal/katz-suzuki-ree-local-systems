/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.HenselizationQuotient
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful

@[expose] public section
open CategoryTheory CategoryTheory.Limits Algebra TensorProduct
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

theorem indEtaleCoreflection_counit (R : Type u) [CommRing R] (B : CommAlgCat.{u} R) :
    (indEtaleCoreflectionAdjunction R).counit.app B = etaleNeighborhoodEvaluation R B := by
  change (𝟙 _) ≫ etaleNeighborhoodEvaluation R B = _
  exact Category.id_comp _

theorem indEtaleHenselization_counit_one_tmul (R S : Type u)
    [CommRing R] [CommRing S] [Algebra R S] (B : IndEtaleAlgebra S) :
    letI : Algebra R B.obj := Algebra.compHom B.obj (algebraMap R S)
    ∀ x : etaleNeighborhoodColimit R B.obj,
      ((indEtaleHenselizationAdjunction R S).counit.app B).hom.hom (1 ⊗ₜ[R] x) =
        (etaleNeighborhoodEvaluation R B.obj).hom x := by
  letI : Algebra R B.obj := Algebra.compHom B.obj (algebraMap R S)
  intro x
  change ((indEtaleAlgebraInclusion S).map
    ((indEtaleHenselizationAdjunction R S).counit.app B)).hom (1 ⊗ₜ[R] x) = _
  rw [indEtaleHenselizationAdjunction, Adjunction.map_restrictFullyFaithful_counit_app]
  simp only [Iso.refl_inv, NatTrans.id_app, Functor.map_id, Category.id_comp]
  rw [Adjunction.comp_counit_app, indEtaleCoreflection_counit]
  change (algebraMap S B.obj 1) * (etaleNeighborhoodEvaluation R B.obj).hom x = _
  rw [map_one, one_mul]

theorem henselizationQuotientBaseChangeEquiv_one_tmul (R : Type u) [CommRing R] (I : Ideal R)
    (B : Type u) [CommRing B] [Algebra (R ⧸ I) B] [Algebra R B]
    [IsScalarTower R (R ⧸ I) B] (hB : IsIndEtale (R ⧸ I) B)
    (x : etaleNeighborhoodColimit R B) :
    henselizationQuotientBaseChangeEquiv R I B hB (1 ⊗ₜ[R] x) =
      (etaleNeighborhoodEvaluation R B).hom x := by
  rw [henselizationQuotientBaseChangeEquiv, AlgEquiv.trans_apply,
    ← Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk,
    AlgEquiv.symm_apply_apply, henselizationQuotientEquiv_mk]

/-- The counit is the proved base-change isomorphism, not merely an unrelated
objectwise isomorphism. -/
instance henselizationQuotient_counit_isIso (R : Type u) [CommRing R] (I : Ideal R)
    (B : IndEtaleAlgebra (R ⧸ I)) :
    IsIso ((indEtaleHenselizationAdjunction R (R ⧸ I)).counit.app B) := by
  letI : Algebra R B.obj := Algebra.compHom B.obj (algebraMap R (R ⧸ I))
  haveI : IsScalarTower R (R ⧸ I) B.obj := .of_algebraMap_eq' rfl
  let e := henselizationQuotientBaseChangeEquiv R I B.obj B.property
  have he : ((indEtaleHenselizationAdjunction R (R ⧸ I)).counit.app B).hom =
      (CommAlgCat.isoMk e).hom := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro z
    obtain ⟨x, rfl⟩ := Algebra.TensorProduct.includeRight_surjective
      (etaleNeighborhoodColimit R B.obj) (S := R ⧸ I) Ideal.Quotient.mk_surjective z
    exact (indEtaleHenselization_counit_one_tmul R (R ⧸ I) B x).trans
      (henselizationQuotientBaseChangeEquiv_one_tmul R I B.obj B.property x).symm
  haveI : IsIso (((indEtaleHenselizationAdjunction R (R ⧸ I)).counit.app B).hom) :=
    he.symm ▸ inferInstance
  exact (ObjectProperty.isIso_hom_iff _).mp inferInstance

/-- Bhatt–Scholze Lemma 2.2.12: henselization along a quotient base is fully faithful. -/
noncomputable def henselizationQuotient_fullyFaithful (R : Type u) [CommRing R] (I : Ideal R) :
    (indEtaleHenselization R (R ⧸ I)).FullyFaithful := by
  haveI : IsIso (indEtaleHenselizationAdjunction R (R ⧸ I)).counit :=
    NatIso.isIso_of_isIso_app _
  exact (indEtaleHenselizationAdjunction R (R ⧸ I)).fullyFaithfulROfIsIsoCounit

end Ladic
