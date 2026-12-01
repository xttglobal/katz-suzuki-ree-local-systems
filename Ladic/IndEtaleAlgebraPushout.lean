/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EtaleKanIndAlgebraZariski
public import Mathlib.AlgebraicGeometry.Morphisms.Flat

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- The ambient algebra pushout, retained as an ind-étale object. -/
noncomputable def indEtaleAlgebraPushout (R : Type u) [CommRing R]
    {A B C : IndEtaleAlgebra R} (f : A ⟶ B) (g : A ⟶ C) : IndEtaleAlgebra R :=
  ⟨pushout f.hom g.hom, indEtale_pushout R f g⟩

noncomputable def indEtaleAlgebraPushoutInl (R : Type u) [CommRing R]
    {A B C : IndEtaleAlgebra R} (f : A ⟶ B) (g : A ⟶ C) :
    B ⟶ indEtaleAlgebraPushout R f g := ObjectProperty.homMk (pushout.inl f.hom g.hom)

noncomputable def indEtaleAlgebraPushoutInr (R : Type u) [CommRing R]
    {A B C : IndEtaleAlgebra R} (f : A ⟶ B) (g : A ⟶ C) :
    C ⟶ indEtaleAlgebraPushout R f g := ObjectProperty.homMk (pushout.inr f.hom g.hom)

/-- This concrete construction is a pullback in the algebra site. -/
theorem indEtaleAlgebraPushout_isPullback (R : Type u) [CommRing R]
    {A B C : IndEtaleAlgebra R} (f : A ⟶ B) (g : A ⟶ C) :
    IsPullback (indEtaleAlgebraPushoutInr R f g).op
      (indEtaleAlgebraPushoutInl R f g).op g.op f.op := by
  apply IsPullback.of_map_of_faithful (indEtaleAlgebraSpec R)
  exact indEtaleAlgebraSpec_isPullback R f g _ _ (IsPushout.of_hasPushout f.hom g.hom)

/-- The same square is the geometric pullback of spectra. -/
theorem indEtaleAlgebraPushout_spec_isPullback (R : Type u) [CommRing R]
    {A B C : IndEtaleAlgebra R} (f : A ⟶ B) (g : A ⟶ C) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (indEtaleAlgebraPushoutInr R f g).hom.hom.toRingHom))
      (Spec.map (CommRingCat.ofHom (indEtaleAlgebraPushoutInl R f g).hom.hom.toRingHom))
      (Spec.map (CommRingCat.ofHom g.hom.hom.toRingHom))
      (Spec.map (CommRingCat.ofHom f.hom.hom.toRingHom)) :=
  Scheme.Spec.map_isPullback
    ((forget₂ (CommAlgCat R) CommRingCat).map_isPushout
      (IsPushout.of_hasPushout f.hom g.hom)).op

/-- Faithful flatness survives this algebra pushout. -/
theorem indEtaleAlgebraPushout_faithfullyFlat (R : Type u) [CommRing R]
    {A B C : IndEtaleAlgebra R} (f : A ⟶ B) (g : A ⟶ C)
    (hf : f.hom.hom.toRingHom.FaithfullyFlat) :
    (indEtaleAlgebraPushoutInr R f g).hom.hom.toRingHom.FaithfullyFlat := by
  have h := (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom f.hom.hom.toRingHom)).mpr hf
  have hp := (indEtaleAlgebraPushout_spec_isPullback R f g).flip
  apply (flat_and_surjective_SpecMap_iff
    (CommRingCat.ofHom (indEtaleAlgebraPushoutInr R f g).hom.hom.toRingHom)).mp
  exact ⟨MorphismProperty.of_isPullback hp h.1, MorphismProperty.of_isPullback hp h.2⟩

end Ladic
