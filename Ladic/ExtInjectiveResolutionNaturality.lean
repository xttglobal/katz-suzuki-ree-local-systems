/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.HomComplexDerivedNaturality
public import Ladic.ExtendedCoyonedaHomologyNaturality
public import Ladic.RightDerivedAdditive

/-! Ext and existing right-derived covariant Hom agree naturally for
coefficient morphisms and injective-resolution lifts. -/
@[expose] public noncomputable section
universe w v u
namespace Ladic
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open CochainComplex HomologicalComplex
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

def extResolutionHomComplexAddEquiv (X : C) {Y : C} (I : InjectiveResolution Y) (n : ℕ) :
    Ext.{w} X Y n ≃+
      (HomComplex ((CochainComplex.singleFunctor C 0).obj X)
        (I.cocomplex.extend ComplexShape.embeddingUpNat)).homology (n : ℤ) := by
  letI := HasDerivedCategory.standard C
  exact Ext.homAddEquiv.trans <|
    (isoHomAddEquiv ((DerivedCategory.singleFunctorIsoCompQ C 0).app X)
      ((CategoryTheory.shiftFunctor (DerivedCategory C) (n : ℤ)).mapIso
        (injectiveResolutionDerivedIso I))).trans <|
      (homComplexDerivedHomAddEquiv ((CochainComplex.singleFunctor C 0).obj X)
        (I.cocomplex.extend ComplexShape.embeddingUpNat) (n : ℤ)).symm

theorem extInjectiveResolutionHomologyAddEquiv_factor (X : C) {Y : C}
    (I : InjectiveResolution Y) (n : ℕ) :
    extInjectiveResolutionHomologyAddEquiv X I n =
      (extResolutionHomComplexAddEquiv X I n).trans
        (extendedCoyonedaHomologyIso X I.cocomplex n).addCommGroupIsoToAddEquiv := by
  ext x
  rfl

theorem extResolutionHomComplexAddEquiv_naturality (X : C) {Y Z : C}
    (I : InjectiveResolution Y) (J : InjectiveResolution Z) (f : Y ⟶ Z)
    (φ : I.cocomplex ⟶ J.cocomplex)
    (hφ : I.ι ≫ φ = (CochainComplex.single₀ C).map f ≫ J.ι)
    (n : ℕ) (x : Ext.{w} X Y n) :
    extResolutionHomComplexAddEquiv X J n (x.comp (Ext.mk₀ f) (add_zero n)) =
      homologyMap (homComplexPostcomp ((CochainComplex.singleFunctor C 0).obj X)
        (extendMap φ ComplexShape.embeddingUpNat)) (n : ℤ)
          (extResolutionHomComplexAddEquiv X I n x) := by
  letI := HasDerivedCategory.standard C
  apply (homComplexDerivedHomAddEquiv ((CochainComplex.singleFunctor C 0).obj X)
    (J.cocomplex.extend ComplexShape.embeddingUpNat) (n : ℤ)).injective
  rw [homComplexDerivedHomAddEquiv_postcomp]
  let S := CategoryTheory.shiftFunctor (DerivedCategory C) (n : ℤ)
  let e := (DerivedCategory.singleFunctorIsoCompQ C 0).app X
  let tI := isoHomAddEquiv e (S.mapIso (injectiveResolutionDerivedIso I))
  let tJ := isoHomAddEquiv e (S.mapIso (injectiveResolutionDerivedIso J))
  let dI := homComplexDerivedHomAddEquiv ((CochainComplex.singleFunctor C 0).obj X)
    (I.cocomplex.extend ComplexShape.embeddingUpNat) (n : ℤ)
  let dJ := homComplexDerivedHomAddEquiv ((CochainComplex.singleFunctor C 0).obj X)
    (J.cocomplex.extend ComplexShape.embeddingUpNat) (n : ℤ)
  let q := S.map (DerivedCategory.Q.map (extendMap φ ComplexShape.embeddingUpNat))
  have ht : tJ (x.comp (Ext.mk₀ f) (add_zero n)).hom = tI x.hom ≫ q := by
    change e.inv ≫ (x.comp (Ext.mk₀ f) (add_zero n)).hom ≫
      S.map (injectiveResolutionDerivedIso J).hom =
      (e.inv ≫ x.hom ≫ S.map (injectiveResolutionDerivedIso I).hom) ≫ q
    rw [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.comp_mk₀]
    have hnat := injectiveResolutionDerivedIso_naturality I J f φ hφ
    have hs : S.map ((DerivedCategory.singleFunctor C 0).map f) ≫
        S.map (injectiveResolutionDerivedIso J).hom =
      S.map (injectiveResolutionDerivedIso I).hom ≫ q :=
      (S.map_comp _ _).symm.trans ((congrArg S.map hnat).trans (S.map_comp _ _))
    simpa only [Category.assoc] using congrArg (fun g => e.inv ≫ x.hom ≫ g) hs
  change dJ (dJ.symm (tJ (x.comp (Ext.mk₀ f) (add_zero n)).hom)) =
    dI (dI.symm (tI x.hom)) ≫ q
  exact (dJ.apply_symm_apply _).trans (ht.trans
    (congrArg (fun g => g ≫ q) (dI.apply_symm_apply _)).symm)

theorem extInjectiveResolutionHomologyAddEquiv_naturality (X : C) {Y Z : C}
    (I : InjectiveResolution Y) (J : InjectiveResolution Z) (f : Y ⟶ Z)
    (φ : I.cocomplex ⟶ J.cocomplex)
    (hφ : I.ι ≫ φ = (CochainComplex.single₀ C).map f ≫ J.ι)
    (n : ℕ) (x : Ext.{w} X Y n) :
    extInjectiveResolutionHomologyAddEquiv X J n (x.comp (Ext.mk₀ f) (add_zero n)) =
      homologyMap (((preadditiveCoyoneda.obj (op X)).mapHomologicalComplex (.up ℕ)).map φ) n
        (extInjectiveResolutionHomologyAddEquiv X I n x) := by
  rw [extInjectiveResolutionHomologyAddEquiv_factor, extInjectiveResolutionHomologyAddEquiv_factor]
  change (extendedCoyonedaHomologyIso X J.cocomplex n).hom
    (extResolutionHomComplexAddEquiv X J n (x.comp (Ext.mk₀ f) (add_zero n))) = _
  rw [extResolutionHomComplexAddEquiv_naturality X I J f φ hφ n x]
  exact extendedCoyonedaHomologyIso_apply_naturality X φ n _

theorem extRightDerivedCoyonedaAddEquiv_naturality [HasInjectiveResolutions C]
    (X : C) {Y Z : C} (f : Y ⟶ Z) (n : ℕ) (x : Ext.{w} X Y n) :
    extRightDerivedCoyonedaAddEquiv X Z n (x.comp (Ext.mk₀ f) (add_zero n)) =
      ((preadditiveCoyoneda.obj (op X)).rightDerived n).map f
        (extRightDerivedCoyonedaAddEquiv X Y n x) := by
  let I := injectiveResolution Y
  let J := injectiveResolution Z
  let φ := InjectiveResolution.desc f J I
  have hφ : I.ι ≫ φ = (CochainComplex.single₀ C).map f ≫ J.ι :=
    InjectiveResolution.desc_commutes f J I
  have hφ₀ : I.ι.f 0 ≫ φ.f 0 = f ≫ J.ι.f 0 := by
    simpa only [HomologicalComplex.comp_f, CochainComplex.single₀_map_f_zero] using
      HomologicalComplex.congr_hom hφ 0
  change (J.isoRightDerivedObj (preadditiveCoyoneda.obj (op X)) n).inv
    (extInjectiveResolutionHomologyAddEquiv X J n
      (x.comp (Ext.mk₀ f) (add_zero n))) = _
  rw [extInjectiveResolutionHomologyAddEquiv_naturality X I J f φ hφ n x]
  exact ConcreteCategory.congr_hom
    (InjectiveResolution.isoRightDerivedObj_inv_naturality f I J φ hφ₀
      (preadditiveCoyoneda.obj (op X)) n).symm (extInjectiveResolutionHomologyAddEquiv X I n x)

end Ladic
