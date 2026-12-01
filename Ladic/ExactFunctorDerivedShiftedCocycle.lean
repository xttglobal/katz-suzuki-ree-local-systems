/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ExactFunctorLocalizationCoherence

/-! The localized shifted morphism of a mapped cocycle is the
exact-functor image of its independently localized original morphism.
Factor naturality and native shift coherence prove the square. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits CochainComplex HomologicalComplex
universe u u' v t t'
variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v} D] [Abelian D]
  [HasDerivedCategory.{t} C] [HasDerivedCategory.{t'} D]
  (F : C ⥤ D) [F.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (K L : CochainComplex C ℤ)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem exactFunctorDerivedShiftedCocycle_square
    (n : ℤ) (z : HomComplex.Cocycle K L n) :
    F.mapDerivedCategoryFactors.hom.app K ≫
      DerivedCategory.Q.map (HomComplex.Cocycle.equivHomShift.symm
        (homComplexAdditiveFunctorCocycle F K L n z)) ≫
      (DerivedCategory.Q.commShiftIso n).hom.app
        ((F.mapHomologicalComplex (.up ℤ)).obj L) =
    F.mapDerivedCategory.map
        (DerivedCategory.Q.map (HomComplex.Cocycle.equivHomShift.symm z) ≫
          (DerivedCategory.Q.commShiftIso n).hom.app L) ≫
      (F.mapDerivedCategory.commShiftIso n).hom.app (DerivedCategory.Q.obj L) ≫
      (F.mapDerivedCategoryFactors.hom.app L)⟦n⟧' := by
  let f := HomComplex.Cocycle.equivHomShift.symm z
  let g := ((F.mapHomologicalComplex (.up ℤ)).commShiftIso n).hom.app L
  have hq : DerivedCategory.Q.map (HomComplex.Cocycle.equivHomShift.symm
      (homComplexAdditiveFunctorCocycle F K L n z)) =
      DerivedCategory.Q.map ((F.mapHomologicalComplex (.up ℤ)).map f) ≫
        DerivedCategory.Q.map g :=
    (congrArg (fun q => DerivedCategory.Q.map q)
      (homComplexAdditiveFunctorCocycle_shiftHom F K L n z)).trans
        (DerivedCategory.Q.map_comp _ _)
  have hn := F.mapDerivedCategoryFactors.hom.naturality f
  have hs := exactFunctorDerivedFactors_shift_component F L n
  calc
    _ = F.mapDerivedCategoryFactors.hom.app K ≫
        DerivedCategory.Q.map ((F.mapHomologicalComplex (.up ℤ)).map f) ≫
        DerivedCategory.Q.map g ≫ (DerivedCategory.Q.commShiftIso n).hom.app
          ((F.mapHomologicalComplex (.up ℤ)).obj L) := by
      simpa only [Category.assoc] using congrArg
        (fun q => F.mapDerivedCategoryFactors.hom.app K ≫ q ≫
          (DerivedCategory.Q.commShiftIso n).hom.app
            ((F.mapHomologicalComplex (.up ℤ)).obj L)) hq
    _ = F.mapDerivedCategory.map (DerivedCategory.Q.map f) ≫
        F.mapDerivedCategoryFactors.hom.app (L⟦n⟧) ≫
        DerivedCategory.Q.map g ≫ (DerivedCategory.Q.commShiftIso n).hom.app
          ((F.mapHomologicalComplex (.up ℤ)).obj L) := by
      simpa only [Functor.comp_map, Category.assoc] using
        congrArg (fun q => q ≫ DerivedCategory.Q.map g ≫
          (DerivedCategory.Q.commShiftIso n).hom.app
            ((F.mapHomologicalComplex (.up ℤ)).obj L)) hn.symm
    _ = F.mapDerivedCategory.map (DerivedCategory.Q.map f) ≫
        F.mapDerivedCategory.map ((DerivedCategory.Q.commShiftIso n).hom.app L) ≫
        (F.mapDerivedCategory.commShiftIso n).hom.app (DerivedCategory.Q.obj L) ≫
        (F.mapDerivedCategoryFactors.hom.app L)⟦n⟧' :=
      congrArg (fun q => F.mapDerivedCategory.map (DerivedCategory.Q.map f) ≫ q) hs
    _ = _ := by
      dsimp only [f]
      simp only [F.mapDerivedCategory.map_comp, Category.assoc]

end Ladic
