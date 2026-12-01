/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EtaleNeighborhoods
public import Ladic.CommAlgSpecLimit
public import Ladic.CommAlgConnectedColimits
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.CategoryTheory.Sites.EqualizerSheafCondition

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Relative affine spectrum as an object of the small étale site. -/
noncomputable def etaleAlgebraSpec (R : Type u) [CommRing R] :
    (EtaleAlgebra R)ᵒᵖ ⥤ (Scheme.Spec.obj (.op (.of R))).Etale :=
  MorphismProperty.Comma.lift ((etaleAlgebraInclusion R).op ⋙ commAlgSpecOver R)
    (fun A => by
      change Etale (Scheme.Spec.map (CommRingCat.ofHom (algebraMap R A.unop.obj)).op)
      exact (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
        (RingHom.etale_algebraMap.mpr A.unop.property))
    (fun _ => trivial) (fun _ => trivial)

/-- An algebraic pushout among étale algebras gives a pullback in the small site. -/
theorem etaleAlgebraSpec_isPullback (R : Type u) [CommRing R]
    {A B C D : EtaleAlgebra R} (f : A ⟶ B) (g : A ⟶ C)
    (i : B ⟶ D) (j : C ⟶ D) (h : IsPushout f.hom g.hom i.hom j.hom) :
    IsPullback ((etaleAlgebraSpec R).map j.op) ((etaleAlgebraSpec R).map i.op)
      ((etaleAlgebraSpec R).map g.op) ((etaleAlgebraSpec R).map f.op) := by
  apply IsPullback.of_map_of_faithful (Scheme.Etale.forget _)
  apply IsPullback.of_map_of_faithful (Over.forget _)
  exact Scheme.Spec.map_isPullback
    ((forget₂ (CommAlgCat R) CommRingCat).map_isPushout h).op

/-- Faithfully flat affine arrows generate covering sieves in the small étale site. -/
theorem etaleAlgebraSpec_cover (R : Type u) [CommRing R]
    {A B : EtaleAlgebra R} (f : A ⟶ B) (hf : f.hom.hom.toRingHom.FaithfullyFlat) :
    Sieve.generate (Presieve.singleton ((etaleAlgebraSpec R).map f.op)) ∈
      smallEtaleTopology _ ((etaleAlgebraSpec R).obj (.op A)) := by
  have hs : Surjective ((etaleAlgebraSpec R).map f.op).left :=
    ((flat_and_surjective_SpecMap_iff (CommRingCat.ofHom f.hom.hom.toRingHom)).mpr hf).2
  rw [← Presieve.ofArrows_pUnit.{0}]
  apply (ofArrows_mem_smallEtaleTopology_iff _).mpr
  simpa only [Set.iUnion_const, Set.range_eq_univ] using hs.surj

/-- Restriction of an étale sheaf to affine étale algebras. -/
noncomputable def etaleAffinePresheaf (R : Type u) [CommRing R]
    (S : Sheaf (smallEtaleTopology (Scheme.Spec.obj (.op (.of R)))) (Type (u + 1))) :
    EtaleAlgebra R ⥤ Type (u + 1) :=
  (etaleAlgebraSpec R).rightOp ⋙ S.obj

/-- The singleton-cover sheaf condition yields the affine pushout equalizer. -/
noncomputable def etaleAffineSheaf_isLimit (R : Type u) [CommRing R]
    (S : Sheaf (smallEtaleTopology (Scheme.Spec.obj (.op (.of R)))) (Type (u + 1)))
    {A B D : EtaleAlgebra R} (f : A ⟶ B) (i j : B ⟶ D)
    (h : IsPushout f.hom f.hom i.hom j.hom)
    (hf : f.hom.hom.toRingHom.FaithfullyFlat) :
    IsLimit (Fork.ofι ((etaleAffinePresheaf R S).map f)
      (f := (etaleAffinePresheaf R S).map i)
      (g := (etaleAffinePresheaf R S).map j) (by
        rw [← Functor.map_comp, ← Functor.map_comp]
        congr 1
        exact ObjectProperty.hom_ext _ h.w)) := by
  have hp := (etaleAlgebraSpec_isPullback R f f i j h).flip
  have hs := (isSheaf_iff_isSheaf_of_type _ _).mp S.property
  exact Classical.choice ((Equalizer.Presieve.isSheafFor_singleton_iff hp.cone hp.isLimit).mp
    (hs.isSheafFor _ (etaleAlgebraSpec_cover R f hf)))

end Ladic
