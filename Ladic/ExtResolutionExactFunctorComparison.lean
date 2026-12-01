/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.HomComplexExactFunctorSourceTarget
public import Ladic.NativeInjectiveResolutionDerivedIsoSquare
public import Ladic.ExtInjectiveResolutionNaturality
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-! Yoneda Ext exact-functor transport agrees with the exact-functor
Homcomplex map on injective resolutions. Single-object and augmentation
factors are retained; intermediate K-injectivity comes from the mapped
resolution. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits CategoryTheory.Abelian HomologicalComplex CochainComplex
universe w w' u u' v
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {D : Type u'} [Category.{v} D] [Abelian D] [HasExt.{w'} D]
  (F : C ⥤ D) [F.Additive] [F.PreservesHomology] [F.PreservesInjectiveObjects]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def resolutionExactFunctorHomComplexMap (X : C) {Y : C} (I : InjectiveResolution Y) :
    HomComplex ((singleFunctor C 0).obj X)
        (I.cocomplex.extend ComplexShape.embeddingUpNat) ⟶
      HomComplex ((singleFunctor D 0).obj (F.obj X))
        ((mapInjectiveResolution F I).cocomplex.extend ComplexShape.embeddingUpNat) :=
  homComplexExactFunctorSourceTargetMap F ((singleFunctor C 0).obj X)
    (I.cocomplex.extend ComplexShape.embeddingUpNat)
    ((singleMapHomologicalComplex F (.up ℤ) 0).inv.app X)
    (mapComplexExtendIso F I.cocomplex ComplexShape.embeddingUpNat).hom

theorem extResolutionHomComplexAddEquiv_localized
    (X : C) {Y : C} (I : InjectiveResolution Y) (n : ℕ) (x : Ext.{w} X Y n) :
    letI := HasDerivedCategory.standard C
    homComplexDerivedHomAddEquiv ((singleFunctor C 0).obj X)
        (I.cocomplex.extend ComplexShape.embeddingUpNat) (n : ℤ)
        (extResolutionHomComplexAddEquiv X I n x) =
      x.hom ≫ (injectiveResolutionDerivedIso I).hom⟦(n : ℤ)⟧' := by
  letI := HasDerivedCategory.standard C
  change homComplexDerivedHomAddEquiv _ _ (n : ℤ)
    ((homComplexDerivedHomAddEquiv _ _ (n : ℤ)).symm
      (((DerivedCategory.singleFunctorIsoCompQ C 0).app X).inv ≫
        x.hom ≫ (injectiveResolutionDerivedIso I).hom⟦(n : ℤ)⟧')) = _
  rw [AddEquiv.apply_symm_apply]
  change 𝟙 _ ≫ x.hom ≫ (injectiveResolutionDerivedIso I).hom⟦(n : ℤ)⟧' = _
  exact Category.id_comp _

theorem extResolutionHomComplexAddEquiv_exactFunctor
    (X : C) {Y : C} (I : InjectiveResolution Y) (n : ℕ) (x : Ext.{w} X Y n) :
    extResolutionHomComplexAddEquiv (F.obj X) (mapInjectiveResolution F I) n
        (x.mapExactFunctor F) =
      homologyMap (resolutionExactFunctorHomComplexMap F X I) (n : ℤ)
        (extResolutionHomComplexAddEquiv X I n x) := by
  letI := HasDerivedCategory.standard C
  letI := HasDerivedCategory.standard D
  let K := (singleFunctor C 0).obj X
  let L := I.cocomplex.extend ComplexShape.embeddingUpNat
  let J := mapInjectiveResolution F I
  let L' := J.cocomplex.extend ComplexShape.embeddingUpNat
  let t := (mapComplexExtendIso F I.cocomplex ComplexShape.embeddingUpNat).hom
  let p := (singleMapHomologicalComplex F (.up ℤ) 0).inv.app X
  letI : ∀ k : ℕ, Injective (J.cocomplex.X k) := fun k => J.injective k
  letI : CochainComplex.IsKInjective L' := by
    change CochainComplex.IsKInjective (J.cocomplex.extend ComplexShape.embeddingUpNat)
    infer_instance
  letI : CochainComplex.IsKInjective
      (((F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex).extend
        ComplexShape.embeddingUpNat) :=
    (inferInstance : CochainComplex.IsKInjective L')
  letI : CochainComplex.IsKInjective ((F.mapHomologicalComplex (.up ℤ)).obj L) :=
    (CochainComplex.isKInjective_iff_of_iso
      (mapComplexExtendIso F I.cocomplex ComplexShape.embeddingUpNat)).mpr
        (inferInstance : CochainComplex.IsKInjective
          (((F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex).extend
            ComplexShape.embeddingUpNat))
  apply (homComplexDerivedHomAddEquiv ((singleFunctor D 0).obj (F.obj X))
    L' (n : ℤ)).injective
  have hc := extResolutionHomComplexAddEquiv_localized X I n x
  have hd := extResolutionHomComplexAddEquiv_localized (F.obj X) J n
    (x.mapExactFunctor F)
  have hm := homComplexDerivedHomAddEquiv_exactFunctor_sourceTarget F K L p t
    (n : ℤ) (extResolutionHomComplexAddEquiv X I n x)
  have hs : (F.mapDerivedCategorySingleFunctor 0).inv.app X ≫
      F.mapDerivedCategoryFactors.hom.app K = DerivedCategory.Q.map p := by
    dsimp only [K, p]
    simpa only [Functor.mapCochainComplexSingleFunctor, singleFunctor,
      CochainComplex.singleFunctors] using
      F.mapDerivedCategorySingleFunctor_inv_app_mapDerivedCategoryFactors_hom_app X
  have ha : F.mapDerivedCategory.map (injectiveResolutionDerivedIso I).hom ≫
      F.mapDerivedCategoryFactors.hom.app L ≫ DerivedCategory.Q.map t =
      (F.mapDerivedCategorySingleFunctor 0).hom.app Y ≫
        (injectiveResolutionDerivedIso J).hom := by
    have h := congrArg
      (fun f => (F.mapDerivedCategorySingleFunctor 0).hom.app Y ≫ f)
      (injectiveResolutionDerivedIso_exactFunctor F I)
    simpa only [L, t, J, Category.assoc, Iso.hom_inv_id_app_assoc] using h
  have has : (F.mapDerivedCategory.map (injectiveResolutionDerivedIso I).hom)⟦(n : ℤ)⟧' ≫
      (F.mapDerivedCategoryFactors.hom.app L)⟦(n : ℤ)⟧' ≫
      (DerivedCategory.Q.map t)⟦(n : ℤ)⟧' =
      ((F.mapDerivedCategorySingleFunctor 0).hom.app Y)⟦(n : ℤ)⟧' ≫
        (injectiveResolutionDerivedIso J).hom⟦(n : ℤ)⟧' := by
    simpa only [Functor.map_comp, Category.assoc] using
      congrArg (fun f => f⟦(n : ℤ)⟧') ha
  have hn := Functor.commShiftIso_hom_naturality F.mapDerivedCategory
    (injectiveResolutionDerivedIso I).hom (n : ℤ)
  have hsource : DerivedCategory.Q.map p ≫
      F.mapDerivedCategoryFactors.inv.app K =
      (F.mapDerivedCategorySingleFunctor 0).inv.app X := by
    have h := congrArg (fun f => f ≫ F.mapDerivedCategoryFactors.inv.app K) hs
    have h' : DerivedCategory.Q.map p ≫ F.mapDerivedCategoryFactors.inv.app K =
        (F.mapDerivedCategorySingleFunctor 0).inv.app X ≫
          𝟙 ((DerivedCategory.Q ⋙ F.mapDerivedCategory).obj K) := by
      simpa only [Category.assoc, Iso.hom_inv_id_app] using h.symm
    exact h'.trans (Category.comp_id _)
  have htarget :
      F.mapDerivedCategory.map ((injectiveResolutionDerivedIso I).hom⟦(n : ℤ)⟧') ≫
        (F.mapDerivedCategory.commShiftIso (n : ℤ)).hom.app (DerivedCategory.Q.obj L) ≫
        (F.mapDerivedCategoryFactors.hom.app L)⟦(n : ℤ)⟧' ≫
        (DerivedCategory.Q.map t)⟦(n : ℤ)⟧' =
      (F.mapDerivedCategory.commShiftIso (n : ℤ)).hom.app
          ((DerivedCategory.singleFunctor C 0).obj Y) ≫
        ((F.mapDerivedCategorySingleFunctor 0).hom.app Y)⟦(n : ℤ)⟧' ≫
        (injectiveResolutionDerivedIso J).hom⟦(n : ℤ)⟧' := by
    calc
      _ = (F.mapDerivedCategory.commShiftIso (n : ℤ)).hom.app
          ((DerivedCategory.singleFunctor C 0).obj Y) ≫
          (F.mapDerivedCategory.map (injectiveResolutionDerivedIso I).hom)⟦(n : ℤ)⟧' ≫
          (F.mapDerivedCategoryFactors.hom.app L)⟦(n : ℤ)⟧' ≫
          (DerivedCategory.Q.map t)⟦(n : ℤ)⟧' := by
        simpa only [Category.assoc] using congrArg
          (fun f => f ≫ (F.mapDerivedCategoryFactors.hom.app L)⟦(n : ℤ)⟧' ≫
            (DerivedCategory.Q.map t)⟦(n : ℤ)⟧') hn
      _ = _ := congrArg
        (fun f => (F.mapDerivedCategory.commShiftIso (n : ℤ)).hom.app
          ((DerivedCategory.singleFunctor C 0).obj Y) ≫ f) has
  have hv : DerivedCategory.Q.map p ≫ F.mapDerivedCategoryFactors.inv.app K ≫
      F.mapDerivedCategory.map
        (x.hom ≫ (injectiveResolutionDerivedIso I).hom⟦(n : ℤ)⟧') ≫
      (F.mapDerivedCategory.commShiftIso (n : ℤ)).hom.app (DerivedCategory.Q.obj L) ≫
      (F.mapDerivedCategoryFactors.hom.app L)⟦(n : ℤ)⟧' ≫
      (DerivedCategory.Q.map t)⟦(n : ℤ)⟧' =
      (x.mapExactFunctor F).hom ≫ (injectiveResolutionDerivedIso J).hom⟦(n : ℤ)⟧' := by
    calc
      _ = (F.mapDerivedCategorySingleFunctor 0).inv.app X ≫
          F.mapDerivedCategory.map x.hom ≫
          F.mapDerivedCategory.map ((injectiveResolutionDerivedIso I).hom⟦(n : ℤ)⟧') ≫
          (F.mapDerivedCategory.commShiftIso (n : ℤ)).hom.app (DerivedCategory.Q.obj L) ≫
          (F.mapDerivedCategoryFactors.hom.app L)⟦(n : ℤ)⟧' ≫
          (DerivedCategory.Q.map t)⟦(n : ℤ)⟧' := by
        simpa only [Category.assoc, F.mapDerivedCategory.map_comp] using congrArg
          (fun f => f ≫ F.mapDerivedCategory.map
            (x.hom ≫ (injectiveResolutionDerivedIso I).hom⟦(n : ℤ)⟧') ≫
            (F.mapDerivedCategory.commShiftIso (n : ℤ)).hom.app (DerivedCategory.Q.obj L) ≫
            (F.mapDerivedCategoryFactors.hom.app L)⟦(n : ℤ)⟧' ≫
            (DerivedCategory.Q.map t)⟦(n : ℤ)⟧') hsource
      _ = (F.mapDerivedCategorySingleFunctor 0).inv.app X ≫
          F.mapDerivedCategory.map x.hom ≫
          (F.mapDerivedCategory.commShiftIso (n : ℤ)).hom.app
            ((DerivedCategory.singleFunctor C 0).obj Y) ≫
          ((F.mapDerivedCategorySingleFunctor 0).hom.app Y)⟦(n : ℤ)⟧' ≫
          (injectiveResolutionDerivedIso J).hom⟦(n : ℤ)⟧' :=
        congrArg (fun f => (F.mapDerivedCategorySingleFunctor 0).inv.app X ≫
          F.mapDerivedCategory.map x.hom ≫ f) htarget
      _ = _ := by
        rw [Ext.mapExactFunctor_hom]
        simp only [ShiftedHom.map, Category.assoc]
  have hr := hm.trans ((congrArg
    (fun f => DerivedCategory.Q.map p ≫ F.mapDerivedCategoryFactors.inv.app K ≫
      F.mapDerivedCategory.map f ≫
      (F.mapDerivedCategory.commShiftIso (n : ℤ)).hom.app (DerivedCategory.Q.obj L) ≫
      (F.mapDerivedCategoryFactors.hom.app L)⟦(n : ℤ)⟧' ≫
      (DerivedCategory.Q.map t)⟦(n : ℤ)⟧') hc).trans hv)
  exact hd.trans hr.symm

end Ladic
