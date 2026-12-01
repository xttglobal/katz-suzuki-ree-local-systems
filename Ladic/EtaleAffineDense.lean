/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EtaleAlgebraSpec
public import Ladic.CommAlgSpecReflection
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

instance etaleAlgebraSpec_full (R : Type u) [CommRing R] :
    (etaleAlgebraSpec R).Full := by
  haveI : (etaleAlgebraInclusion R).Full := by
    unfold etaleAlgebraInclusion
    infer_instance
  haveI := commAlgSpecOver_full R
  exact Functor.Full.of_comp_faithful_iso
    (show etaleAlgebraSpec R ⋙ Etale.forget _ ≅
      (etaleAlgebraInclusion R).op ⋙ commAlgSpecOver R from Iso.refl _)

instance etaleAlgebraSpec_faithful (R : Type u) [CommRing R] :
    (etaleAlgebraSpec R).Faithful := by
  haveI : (etaleAlgebraInclusion R).Faithful := by
    unfold etaleAlgebraInclusion
    infer_instance
  haveI := commAlgSpecOver_faithful R
  exact Functor.Faithful.of_comp_iso
    (show etaleAlgebraSpec R ⋙ Etale.forget _ ≅
      (etaleAlgebraInclusion R).op ⋙ commAlgSpecOver R from Iso.refl _)

/-- Every affine object of the small étale site is the spectrum of an
étale algebra, with its original structure morphism. -/
theorem etale_affine_exists_algebra (R : Type u) [CommRing R]
    (U : (Spec (.of R)).Etale) [IsAffine U.left] :
    ∃ (B : EtaleAlgebra R), Nonempty (U ≅ (etaleAlgebraSpec R).obj (.op B)) := by
  let B : CommRingCat := Γ(U.left, ⊤)
  let f : Spec B ⟶ Spec (.of R) := U.left.isoSpec.inv ≫ U.hom
  haveI : Etale f := by dsimp [f]; infer_instance
  obtain ⟨φ, hφ : Spec.map φ = f⟩ := Spec.homEquiv.symm.surjective f
  letI : Algebra R B := φ.hom.toAlgebra
  haveI : Algebra.Etale R B := RingHom.etale_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @Etale)).mp
      (hφ.symm ▸ (inferInstanceAs (Etale f))))
  refine ⟨⟨.of R B, inferInstance⟩, ⟨MorphismProperty.Over.isoMk U.left.isoSpec ?_⟩⟩
  change U.left.isoSpec.hom ≫ Spec.map φ = U.hom
  rw [hφ]
  change U.left.isoSpec.hom ≫ (U.left.isoSpec.inv ≫ U.hom) = U.hom
  simp

/-- Affine étale spectra cover the small étale site. -/
instance etaleAlgebraSpec_coverDense (R : Type u) [CommRing R] :
    (etaleAlgebraSpec R).IsCoverDense (smallEtaleTopology (Spec (.of R))) where
  is_cover U := by
    let C := U.left.affineCover
    let V (i : C.I₀) : (Spec (.of R)).Etale := Etale.mk (C.f i ≫ U.hom)
    let f (i : C.I₀) : V i ⟶ U := MorphismProperty.Over.homMk (C.f i)
    have hc : Sieve.ofArrows V f ∈ smallEtaleTopology (Spec (.of R)) U := by
      apply (ofArrows_mem_smallEtaleTopology_iff f).mpr
      apply Set.eq_univ_of_forall
      intro x
      obtain ⟨i, y, hy⟩ := C.exists_eq x
      exact Set.mem_iUnion.mpr ⟨i, y, hy⟩
    apply (smallEtaleTopology (Spec (.of R))).superset_covering _ hc
    apply (Sieve.generate_le_iff _ _).mpr
    rintro W g ⟨i⟩
    haveI : IsAffine (V i).left := inferInstanceAs (IsAffine (C.X i))
    obtain ⟨B, ⟨e⟩⟩ := etale_affine_exists_algebra R (V i)
    exact ⟨⟨Opposite.op B, e.hom, e.inv ≫ f i, by simp⟩⟩

end Ladic
