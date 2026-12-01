/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CommAlgRestrictComparison
public import Ladic.EtaleKanIndAlgebraZariski
public import Ladic.IndEtaleCancellation
public import Mathlib.CategoryTheory.Limits.Types.Equalizers

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- The affine extension has the covering equalizer for every faithfully
flat arrow between ind-étale R-algebras. -/
noncomputable def etaleKan_indAlgebra_cover_isLimit (R : Type u) [CommRing R]
    (S : Sheaf (smallEtaleTopology (Spec (.of R))) (Type (u + 1)))
    {A B : IndEtaleAlgebra R} (f : A ⟶ B)
    (hf : f.hom.hom.toRingHom.FaithfullyFlat) :
    IsLimit (pushoutCechFork
      ((etaleAlgebraInclusion R).leftKanExtension (etaleAffinePresheaf R S)) f.hom) := by
  letI : Algebra A.obj B.obj := f.hom.hom.toRingHom.toAlgebra
  haveI : IsScalarTower R A.obj B.obj :=
    .of_algebraMap_eq (fun r => (f.hom.hom.commutes r).symm)
  haveI : Module.FaithfullyFlat A.obj B.obj :=
    RingHom.faithfullyFlat_algebraMap_iff.mp hf
  have hB := indEtale_of_restrictScalars R A.obj B.obj A.property B.property
  have h := etaleKan_sheaf_cover_isLimit R A.obj S A.property
    (CommAlgCat.of A.obj B.obj) hB
  exact tensorCechFork_originalIsLimitEquiv R A.obj B.obj _ h

/-- The ordinary sheaf condition for each faithfully flat singleton on
the ind-étale algebra site. Compatibility is tested inside that category. -/
theorem etaleKanIndAlgebra_faithfullyFlat_isSheafFor (R : Type u) [CommRing R]
    (S : Sheaf (smallEtaleTopology (Spec (.of R))) (Type (u + 1)))
    {A B : IndEtaleAlgebra R} (f : A ⟶ B)
    (hf : f.hom.hom.toRingHom.FaithfullyFlat) :
    Presieve.IsSheafFor (etaleKanIndAlgebraPresheaf R S) (Presieve.singleton f.op) := by
  rw [Presieve.isSheafFor_singleton]
  intro x hx
  let D : IndEtaleAlgebra R := ⟨pushout f.hom f.hom, indEtale_pushout R f f⟩
  let l : B ⟶ D := ObjectProperty.homMk (pushout.inl f.hom f.hom)
  let r : B ⟶ D := ObjectProperty.homMk (pushout.inr f.hom f.hom)
  have hcompat := hx l.op r.op (congrArg Quiver.Hom.op
    (ObjectProperty.hom_ext _ (pushout.condition (f := f.hom) (g := f.hom))))
  exact Types.unique_of_type_equalizer _ _ (etaleKan_indAlgebra_cover_isLimit R S f hf)
    x hcompat

end Ladic
