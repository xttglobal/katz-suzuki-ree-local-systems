/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ExtResolutionExactFunctorComparison

/-! Source precomposition in Yoneda Ext is the source-precomposition map
on the same injective Hom complex. Both the single source and the
original target resolution remain. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits CategoryTheory.Abelian HomologicalComplex CochainComplex
universe w u v
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem extResolutionHomComplexAddEquiv_precomp
    {A A' Y : C} (a : A' ⟶ A) (I : InjectiveResolution Y)
    (n : ℕ) (x : Ext.{w} A Y n) :
    extResolutionHomComplexAddEquiv A' I n
        ((Ext.mk₀ a).comp x (zero_add n)) =
      homologyMap (homComplexPrecomp ((singleFunctor C 0).map a)
        (I.cocomplex.extend ComplexShape.embeddingUpNat)) (n : ℤ)
        (extResolutionHomComplexAddEquiv A I n x) := by
  letI := HasDerivedCategory.standard C
  apply (homComplexDerivedHomAddEquiv ((singleFunctor C 0).obj A')
    (I.cocomplex.extend ComplexShape.embeddingUpNat) (n : ℤ)).injective
  rw [extResolutionHomComplexAddEquiv_localized,
    homComplexDerivedHomAddEquiv_precomp,
    extResolutionHomComplexAddEquiv_localized]
  rw [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.mk₀_comp]
  change ((DerivedCategory.singleFunctor C 0).map a ≫ x.hom) ≫
      (injectiveResolutionDerivedIso I).hom⟦(n : ℤ)⟧' =
    ((DerivedCategory.singleFunctor C 0).map a) ≫ x.hom ≫
      (injectiveResolutionDerivedIso I).hom⟦(n : ℤ)⟧'
  exact Category.assoc _ _ _

end Ladic
