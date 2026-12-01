/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ComplexMapExtend
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open CochainComplex HomologicalComplex
universe w v u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- The usual transport of a Hom group along two isomorphisms. -/
def isoHomAddEquiv {C : Type u} [Category.{v} C] [Preadditive C]
    {X X' Y Y' : C} (e : X ≅ X') (f : Y ≅ Y') :
    (X ⟶ Y) ≃+ (X' ⟶ Y') where
  toEquiv := Iso.homCongr e f
  map_add' a b := by simp [Iso.homCongr, Preadditive.comp_add, Preadditive.add_comp]

section HomComplex
variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Hom from a degree-zero single complex is the ordinary covariant Hom
functor applied to the target complex, including its differential. -/
def homComplexSingleCoyonedaIso (X : C) (K : CochainComplex C ℤ) :
    HomComplex ((CochainComplex.singleFunctor C 0).obj X) K ≅
      ((preadditiveCoyoneda.obj (op X)).mapHomologicalComplex (.up ℤ)).obj K :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (HomComplex.Cochain.fromSingleEquiv (X := X) (K := K)
      (zero_add n)).toAddCommGrpIso) (by
        intro i j hij
        ext α
        obtain ⟨f, rfl⟩ := HomComplex.Cochain.fromSingleMk_surjective α i (zero_add i)
        change (HomComplex.Cochain.fromSingleEquiv (zero_add i)
          (HomComplex.Cochain.fromSingleMk f (zero_add i))) ≫ K.d i j =
          HomComplex.Cochain.fromSingleEquiv (zero_add j)
            (HomComplex.δ i j (HomComplex.Cochain.fromSingleMk f (zero_add i)))
        rw [HomComplex.Cochain.δ_fromSingleMk _ _ _ j (zero_add j)]
        simp)

variable [HasDerivedCategory C]

/-- For a K-injective target, Hom-complex cohomology is the Hom group in
the derived category. The bijectivity is Mathlib's K-injective
localization theorem. -/
def homComplexDerivedHomAddEquiv (K L : CochainComplex C ℤ)
    [L.IsKInjective] (n : ℤ) :
    (HomComplex K L).homology n ≃+
      (DerivedCategory.Q.obj K ⟶ (DerivedCategory.Q.obj L)⟦n⟧) :=
  (HomComplex.homologyAddEquiv K L n).trans <|
    HomComplex.CohomologyClass.homAddEquiv.trans <|
      (AddEquiv.ofBijective DerivedCategory.Qh.mapAddHom
        (CochainComplex.IsKInjective.Qh_map_bijective
          ((HomotopyCategory.quotient C (.up ℤ)).obj K) (L⟦n⟧))).trans <|
        isoHomAddEquiv ((DerivedCategory.quotientCompQhIso C).app K)
          ((DerivedCategory.quotientCompQhIso C).app (L⟦n⟧) ≪≫
            (DerivedCategory.Q.commShiftIso n).app L)

/-- The augmentation of an injective resolution gives this isomorphism
in the derived category after extension from ℕ to ℤ. -/
def injectiveResolutionDerivedIso {Y : C} (I : InjectiveResolution Y) :
    (DerivedCategory.singleFunctor C 0).obj Y ≅
      DerivedCategory.Q.obj (I.cocomplex.extend ComplexShape.embeddingUpNat) :=
  (DerivedCategory.singleFunctorIsoCompQ C 0).app Y ≪≫
    DerivedCategory.Q.mapIso
      (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat Y 0 0 rfl).symm ≪≫
    asIso (DerivedCategory.Q.map
      (HomologicalComplex.extendMap I.ι ComplexShape.embeddingUpNat))

end HomComplex

section Ext
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

/-- The derived-category Ext group is computed by the Hom complex of any
injective resolution. This connects the two independent definitions,
without redefining either one. -/
def extInjectiveResolutionHomologyAddEquiv (X : C) {Y : C}
    (I : InjectiveResolution Y) (n : ℕ) :
    Ext.{w} X Y n ≃+
      (((preadditiveCoyoneda.obj (op X)).mapHomologicalComplex (.up ℕ)).obj
        I.cocomplex).homology n := by
  letI := HasDerivedCategory.standard C
  let K := (CochainComplex.singleFunctor C 0).obj X
  let L := I.cocomplex.extend ComplexShape.embeddingUpNat
  let F := preadditiveCoyoneda.obj (op X)
  exact Ext.homAddEquiv.trans <|
    (isoHomAddEquiv ((DerivedCategory.singleFunctorIsoCompQ C 0).app X)
      ((CategoryTheory.shiftFunctor (DerivedCategory C) (n : ℤ)).mapIso
        (injectiveResolutionDerivedIso I))).trans <|
      (homComplexDerivedHomAddEquiv K L (n : ℤ)).symm.trans <|
        ((HomologicalComplex.homologyFunctor _ (.up ℤ) (n : ℤ)).mapIso
          (homComplexSingleCoyonedaIso X L)).addCommGroupIsoToAddEquiv.trans <|
          ((HomologicalComplex.homologyFunctor _ (.up ℤ) (n : ℤ)).mapIso
            (mapComplexExtendIso F I.cocomplex ComplexShape.embeddingUpNat)).addCommGroupIsoToAddEquiv.trans <|
            ((((F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex).extendHomologyIso
              ComplexShape.embeddingUpNat (j := n) rfl)).addCommGroupIsoToAddEquiv

/-- Ext and existing right-derived covariant Hom agree in every degree.
The source and target retain their original library definitions. -/
def extRightDerivedCoyonedaAddEquiv [HasInjectiveResolutions C]
    (X Y : C) (n : ℕ) :
    Ext.{w} X Y n ≃+
      (((preadditiveCoyoneda.obj (op X)).rightDerived n).obj Y) :=
  (extInjectiveResolutionHomologyAddEquiv X (injectiveResolution Y) n).trans
    (((injectiveResolution Y).isoRightDerivedObj
      (preadditiveCoyoneda.obj (op X)) n).symm.addCommGroupIsoToAddEquiv)

end Ext
end Ladic
