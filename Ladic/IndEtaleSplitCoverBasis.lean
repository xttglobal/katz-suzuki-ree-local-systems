/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.WeaklyEtaleSplitCover
public import Ladic.IndEtaleAlgebraTopology
public import Mathlib.CategoryTheory.Sites.LocallyBijective

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite
universe u v
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- The split-cover refinement of an arbitrary ind-étale affine object. -/
noncomputable def indEtaleSplitCover (R : Type u) [CommRing R] (A : IndEtaleAlgebra R) :
    IndEtaleAlgebra R := by
  let T := wStrictCover A.obj
  letI : Algebra R T := Algebra.compHom T (algebraMap R A.obj)
  haveI : IsScalarTower R A.obj T := .of_algebraMap_eq (fun _ => rfl)
  exact ⟨CommAlgCat.of R T, indEtale_comp R A.obj T A.property (wStrictCover_properties A.obj).1⟩

noncomputable def indEtaleSplitCoverMap (R : Type u) [CommRing R] (A : IndEtaleAlgebra R) :
    A ⟶ indEtaleSplitCover R A := by
  let T := wStrictCover A.obj
  letI : Algebra R T := Algebra.compHom T (algebraMap R A.obj)
  haveI : IsScalarTower R A.obj T := .of_algebraMap_eq (fun _ => rfl)
  exact ObjectProperty.homMk (CommAlgCat.ofHom (IsScalarTower.toAlgHom R A.obj T))

theorem indEtaleSplitCover_splits (R : Type u) [CommRing R] (A : IndEtaleAlgebra R) :
    HasSplitWeaklyEtaleCovers (indEtaleSplitCover R A).obj :=
  wStrictCover_splitCovers A.obj

theorem indEtaleSplitCoverMap_cover (R : Type u) [CommRing R] (A : IndEtaleAlgebra R) :
    Sieve.generate (Presieve.singleton (indEtaleSplitCoverMap R A).op) ∈
      indEtaleAlgebraTopology R (.op A) := by
  apply indEtaleAlgebra_faithfullyFlat_cover
  change (algebraMap A.obj (wStrictCover A.obj)).FaithfullyFlat
  exact RingHom.faithfullyFlat_algebraMap_iff.mpr (wStrictCover_properties A.obj).2.1

/-- Surjectivity on the constructed split objects detects local surjectivity
on the whole affine site. No splitting hypothesis is placed on the base ring. -/
theorem locallySurjective_of_surjective_splitObjects (R : Type u) [CommRing R]
    {P Q : (IndEtaleAlgebra R)ᵒᵖᵒᵖ ⥤ Type v} (φ : P ⟶ Q)
    (h : ∀ A : IndEtaleAlgebra R, HasSplitWeaklyEtaleCovers A.obj →
      Function.Surjective (φ.app (op (op A)))) :
    Presheaf.IsLocallySurjective (indEtaleAlgebraTopology R) φ where
  imageSieve_mem {U} s := by
    let A := U.unop
    let q := indEtaleSplitCoverMap R A
    apply (indEtaleAlgebraTopology R).superset_covering ?_ (indEtaleSplitCoverMap_cover R A)
    apply (Sieve.generate_le_iff _ _).mpr
    intro V f hf
    cases hf
    exact h (indEtaleSplitCover R A) (indEtaleSplitCover_splits R A) (Q.map q.op.op s)

/-- Injectivity on split objects detects local injectivity on the whole site. -/
theorem locallyInjective_of_injective_splitObjects (R : Type u) [CommRing R]
    {P Q : (IndEtaleAlgebra R)ᵒᵖᵒᵖ ⥤ Type v} (φ : P ⟶ Q)
    (h : ∀ A : IndEtaleAlgebra R, HasSplitWeaklyEtaleCovers A.obj →
      Function.Injective (φ.app (op (op A)))) :
    Presheaf.IsLocallyInjective (indEtaleAlgebraTopology R) φ where
  equalizerSieve_mem {U} x y hxy := by
    let A := U.unop.unop
    let q := indEtaleSplitCoverMap R A
    apply (indEtaleAlgebraTopology R).superset_covering ?_ (indEtaleSplitCoverMap_cover R A)
    apply (Sieve.generate_le_iff _ _).mpr
    intro V f hf
    cases hf
    apply h (indEtaleSplitCover R A) (indEtaleSplitCover_splits R A)
    rw [NatTrans.naturality_apply φ, NatTrans.naturality_apply φ, hxy]

/-- A morphism of sheaves is an isomorphism if its values on the split
affine covers are bijective. This supplies the enough-objects test. -/
theorem sheaf_isIso_of_bijective_splitObjects (R : Type u) [CommRing R]
    {F G : Sheaf (indEtaleAlgebraTopology R) (Type v)} (φ : F ⟶ G)
    (h : ∀ A : IndEtaleAlgebra R, HasSplitWeaklyEtaleCovers A.obj →
      Function.Bijective (φ.hom.app (op (op A)))) : IsIso φ := by
  letI := locallyInjective_of_injective_splitObjects R φ.hom (fun A hA => (h A hA).1)
  letI := locallySurjective_of_surjective_splitObjects R φ.hom (fun A hA => (h A hA).2)
  exact (Sheaf.isLocallyBijective_iff_isIso φ).mp ⟨inferInstance, inferInstance⟩

end Ladic
