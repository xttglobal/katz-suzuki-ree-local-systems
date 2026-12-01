/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.HomComplexPrecomposition
public import Ladic.HomComplexDerivedExactFunctorComparison

/-! The Homcomplex exact-functor map, with source and target morphisms,
has the expected localized map. All three constituent cochain maps are
the maps already proved on independent homology. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits HomologicalComplex CochainComplex
universe u u' v
variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] (K L : CochainComplex C ℤ)
  {K' L' : CochainComplex D ℤ}
  (p : K' ⟶ (F.mapHomologicalComplex (.up ℤ)).obj K)
  (t : (F.mapHomologicalComplex (.up ℤ)).obj L ⟶ L')
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def homComplexExactFunctorSourceTargetMap : HomComplex K L ⟶ HomComplex K' L' :=
  homComplexAdditiveFunctorMap F K L ≫
    homComplexPrecomp p ((F.mapHomologicalComplex (.up ℤ)).obj L) ≫
    homComplexPostcomp K' t

theorem homComplexDerivedHomAddEquiv_exactFunctor_sourceTarget
    [HasDerivedCategory C] [HasDerivedCategory D]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [CochainComplex.IsKInjective L]
    [CochainComplex.IsKInjective ((F.mapHomologicalComplex (.up ℤ)).obj L)]
    [CochainComplex.IsKInjective L']
    (n : ℤ) (x : (HomComplex K L).homology n) :
    homComplexDerivedHomAddEquiv K' L' n
        (homologyMap (homComplexExactFunctorSourceTargetMap F K L p t) n x) =
      DerivedCategory.Q.map p ≫ F.mapDerivedCategoryFactors.inv.app K ≫
        F.mapDerivedCategory.map (homComplexDerivedHomAddEquiv K L n x) ≫
        (F.mapDerivedCategory.commShiftIso n).hom.app (DerivedCategory.Q.obj L) ≫
        (F.mapDerivedCategoryFactors.hom.app L)⟦n⟧' ≫
        (DerivedCategory.Q.map t)⟦n⟧' := by
  have h := congrArg (fun f => F.mapDerivedCategoryFactors.inv.app K ≫ f)
    (homComplexDerivedHomAddEquiv_exactFunctor F K L n x)
  have hf : homComplexDerivedHomAddEquiv
      ((F.mapHomologicalComplex (.up ℤ)).obj K)
      ((F.mapHomologicalComplex (.up ℤ)).obj L) n
      (homologyMap (homComplexAdditiveFunctorMap F K L) n x) =
      F.mapDerivedCategoryFactors.inv.app K ≫
        F.mapDerivedCategory.map (homComplexDerivedHomAddEquiv K L n x) ≫
        (F.mapDerivedCategory.commShiftIso n).hom.app (DerivedCategory.Q.obj L) ≫
        (F.mapDerivedCategoryFactors.hom.app L)⟦n⟧' := by
    simpa only [Category.assoc, Iso.inv_hom_id_app_assoc] using h
  simp only [homComplexExactFunctorSourceTargetMap, homologyMap_comp,
    AddCommGrpCat.comp_apply]
  rw [homComplexDerivedHomAddEquiv_postcomp,
    homComplexDerivedHomAddEquiv_precomp, hf]
  simp only [Category.assoc]

end Ladic
