/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EtaleAlgebraSpec
public import Ladic.EtaleKanCoverReduction

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- The algebraic overlap of an étale cover is étale over the base. -/
theorem etale_pushout_self (R : Type u) [CommRing R]
    {A B : CommAlgCat.{u} R} (f : A ⟶ B) (hB : Algebra.Etale R B)
    (hf : f.hom.toRingHom.Etale) : Algebra.Etale R (pushout f f : CommAlgCat R) := by
  have hp := (forget₂ (CommAlgCat R) CommRingCat).map_isPushout
    (IsPushout.of_hasPushout f f)
  haveI : (RingHom.toMorphismProperty @RingHom.Etale).IsStableUnderCobaseChange :=
    RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr
      RingHom.Etale.isStableUnderBaseChange
  have ht : (pushout.inl f f).hom.toRingHom.Etale :=
    MorphismProperty.of_isPushout (P := RingHom.toMorphismProperty @RingHom.Etale) hp hf
  have hh := RingHom.Etale.stableUnderComposition (algebraMap R B)
    (pushout.inl f f).hom.toRingHom (RingHom.etale_algebraMap.mpr hB) ht
  rw [AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap] at hh
  exact RingHom.etale_algebraMap.mp hh

/-- On a classical étale algebra the pointwise extension unit is invertible. -/
instance etaleKanUnit_isIso (R : Type u) [CommRing R]
    (P : EtaleAlgebra R ⥤ Type (u + 1)) (A : EtaleAlgebra R) :
    IsIso (((etaleAlgebraInclusion R).leftKanExtensionUnit P).app A) :=
  (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit
    (etaleAlgebraInclusion R) P ((etaleAlgebraInclusion R).obj A)).isIso_hom_app

/-- An étale sheaf supplies the classical covering equalizers of its
pointwise presheaf extension, via the natural extension unit. -/
noncomputable def etaleKan_classical_cover_isLimit (R : Type u) [CommRing R]
    (S : Sheaf (smallEtaleTopology (Scheme.Spec.obj (.op (.of R)))) (Type (u + 1)))
    (A B : CommAlgCat.{u} R) (hA : Algebra.Etale R A) (hB : Algebra.Etale R B)
    (f : A ⟶ B) (he : f.hom.toRingHom.Etale) (hf : f.hom.toRingHom.FaithfullyFlat) :
    IsLimit (pushoutCechFork
      ((etaleAlgebraInclusion R).leftKanExtension (etaleAffinePresheaf R S)) f) := by
  let X : EtaleAlgebra R := ⟨A, hA⟩
  let Y : EtaleAlgebra R := ⟨B, hB⟩
  let Z : EtaleAlgebra R := ⟨pushout f f, etale_pushout_self R f hB he⟩
  let q : X ⟶ Y := ObjectProperty.homMk f
  let i : Y ⟶ Z := ObjectProperty.homMk (pushout.inl f f)
  let j : Y ⟶ Z := ObjectProperty.homMk (pushout.inr f f)
  let P := etaleAffinePresheaf R S
  let η := (etaleAlgebraInclusion R).leftKanExtensionUnit P
  haveI (T : EtaleAlgebra R) : IsIso (η.app T) := etaleKanUnit_isIso R P T
  have h := etaleAffineSheaf_isLimit R S q i j (IsPushout.of_hasPushout f f) hf
  exact Fork.isLimitOfIsos _ h _ (asIso (η.app Y)) (asIso (η.app Z))
    (asIso (η.app X)) (η.naturality i).symm (η.naturality j).symm
    (η.naturality q).symm

end Ladic
