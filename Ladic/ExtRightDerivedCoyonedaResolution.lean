/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ExtInjectiveResolutionNaturality

/-! The Ext/right-derived Hom equivalence is computed by any injective
resolution. Resolution-lift naturality proves compatibility with the
original globally chosen resolution. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits CategoryTheory.Abelian Opposite HomologicalComplex CochainComplex
universe w u v
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  [HasInjectiveResolutions C]
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem extRightDerivedCoyonedaAddEquiv_resolution
    (A : C) {Y : C} (I : InjectiveResolution Y) (n : ℕ) (x : Ext.{w} A Y n) :
    extRightDerivedCoyonedaAddEquiv A Y n x =
      (I.isoRightDerivedObj (preadditiveCoyoneda.obj (op A)) n).inv
        (extInjectiveResolutionHomologyAddEquiv A I n x) := by
  let J := injectiveResolution Y
  let φ := InjectiveResolution.desc (𝟙 Y) I J
  have hφ : J.ι ≫ φ = (single₀ C).map (𝟙 Y) ≫ I.ι :=
    InjectiveResolution.desc_commutes (𝟙 Y) I J
  have hφ₀ : J.ι.f 0 ≫ φ.f 0 = (𝟙 Y) ≫ I.ι.f 0 := by
    simpa only [HomologicalComplex.comp_f, CochainComplex.single₀_map_f_zero] using
      HomologicalComplex.congr_hom hφ 0
  have hx := extInjectiveResolutionHomologyAddEquiv_naturality A J I
    (𝟙 Y) φ hφ n x
  simp only [Ext.comp_mk₀_id] at hx
  have hi := InjectiveResolution.isoRightDerivedObj_inv_naturality (𝟙 Y)
    J I φ hφ₀ (preadditiveCoyoneda.obj (op A)) n
  simp only [CategoryTheory.Functor.map_id, Category.comp_id] at hi
  change (J.isoRightDerivedObj (preadditiveCoyoneda.obj (op A)) n).inv
    (extInjectiveResolutionHomologyAddEquiv A J n x) = _
  rw [hx]
  exact ConcreteCategory.congr_hom hi
    (extInjectiveResolutionHomologyAddEquiv A J n x)

end Ladic
