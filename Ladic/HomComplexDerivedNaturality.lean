/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.HomComplexPostcomposition
public import Ladic.InjectiveResolutionPlusNaturality

/-! Naturality of the K-injective Hom-complex localization comparison and of
the injective-resolution augmentation in the derived category. -/
@[expose] public noncomputable section
universe v u
namespace Ladic
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open CochainComplex HomologicalComplex
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory C]

theorem homComplexDerivedHomAddEquiv_postcomp (K : CochainComplex C ℤ)
    {L M : CochainComplex C ℤ} [L.IsKInjective] [M.IsKInjective]
    (φ : L ⟶ M) (n : ℤ) (x : (HomComplex K L).homology n) :
    homComplexDerivedHomAddEquiv K M n (homologyMap (homComplexPostcomp K φ) n x) =
      homComplexDerivedHomAddEquiv K L n x ≫ (DerivedCategory.Q.map φ)⟦n⟧' := by
  change ((DerivedCategory.quotientCompQhIso C).app K).inv ≫
    DerivedCategory.Qh.map (HomComplex.CohomologyClass.homAddEquiv
      (HomComplex.homologyAddEquiv K M n (homologyMap (homComplexPostcomp K φ) n x))) ≫
      ((DerivedCategory.quotientCompQhIso C).app (M⟦n⟧)).hom ≫
        (DerivedCategory.Q.commShiftIso n).hom.app M =
    (((DerivedCategory.quotientCompQhIso C).app K).inv ≫
      DerivedCategory.Qh.map (HomComplex.CohomologyClass.homAddEquiv
        (HomComplex.homologyAddEquiv K L n x)) ≫
        ((DerivedCategory.quotientCompQhIso C).app (L⟦n⟧)).hom ≫
          (DerivedCategory.Q.commShiftIso n).hom.app L) ≫ (DerivedCategory.Q.map φ)⟦n⟧'
  rw [homComplexHomologyAddEquiv_postcomp, homComplexCohomologyHomAddEquiv_postcomp,
    Functor.map_comp]
  simp only [Category.assoc]
  have hs := Functor.commShiftIso_hom_naturality DerivedCategory.Q φ n
  have ht : DerivedCategory.Qh.map ((HomotopyCategory.quotient C (.up ℤ)).map (φ⟦n⟧')) ≫
      ((DerivedCategory.quotientCompQhIso C).app (M⟦n⟧)).hom ≫
        (DerivedCategory.Q.commShiftIso n).hom.app M =
    ((DerivedCategory.quotientCompQhIso C).app (L⟦n⟧)).hom ≫
      (DerivedCategory.Q.commShiftIso n).hom.app L ≫ (DerivedCategory.Q.map φ)⟦n⟧' := by
    calc
      _ = ((DerivedCategory.quotientCompQhIso C).app (L⟦n⟧)).hom ≫
          DerivedCategory.Q.map (φ⟦n⟧') ≫ (DerivedCategory.Q.commShiftIso n).hom.app M := by
        exact (DerivedCategory.quotientCompQhIso_hom_naturality_assoc (φ⟦n⟧')
          ((DerivedCategory.Q.commShiftIso n).hom.app M)).trans (Category.assoc _ _ _)
      _ = _ := congrArg
        (fun f : DerivedCategory.Q.obj (L⟦n⟧) ⟶ (DerivedCategory.Q.obj M)⟦n⟧ =>
          ((DerivedCategory.quotientCompQhIso C).app (L⟦n⟧)).hom ≫ f) hs
  exact congrArg
    (fun f : DerivedCategory.Qh.obj ((HomotopyCategory.quotient C (.up ℤ)).obj (L⟦n⟧)) ⟶
      (DerivedCategory.Q.obj M)⟦n⟧ => ((DerivedCategory.quotientCompQhIso C).app K).inv ≫
        DerivedCategory.Qh.map (HomComplex.CohomologyClass.homAddEquiv
          (HomComplex.homologyAddEquiv K L n x)) ≫ f) ht

theorem injectiveResolutionDerivedIso_hom {Y : C} (I : InjectiveResolution Y) :
    (injectiveResolutionDerivedIso I).hom =
      (DerivedCategory.singleFunctorIsoCompQ C 0).hom.app Y ≫
        DerivedCategory.Q.map (extendedResolutionUnit I) := by
  simp only [injectiveResolutionDerivedIso, Iso.trans_hom, Functor.mapIso_hom,
    Iso.symm_hom, asIso_hom, extendedResolutionUnit, Functor.map_comp]
  rfl

theorem injectiveResolutionDerivedIso_naturality {Y Z : C}
    (I : InjectiveResolution Y) (J : InjectiveResolution Z) (f : Y ⟶ Z)
    (φ : I.cocomplex ⟶ J.cocomplex)
    (hφ : I.ι ≫ φ = (CochainComplex.single₀ C).map f ≫ J.ι) :
    (DerivedCategory.singleFunctor C 0).map f ≫ (injectiveResolutionDerivedIso J).hom =
      (injectiveResolutionDerivedIso I).hom ≫
        DerivedCategory.Q.map (extendMap φ ComplexShape.embeddingUpNat) := by
  rw [injectiveResolutionDerivedIso_hom, injectiveResolutionDerivedIso_hom,
    ← Category.assoc, (DerivedCategory.singleFunctorIsoCompQ C 0).hom.naturality]
  simp only [Functor.comp_map, Category.assoc]
  rw [← Functor.map_comp, extendedResolutionUnit_naturality I J f φ hφ, Functor.map_comp]
  rfl

end Ladic
