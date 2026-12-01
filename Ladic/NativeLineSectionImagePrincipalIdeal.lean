/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NativeLineSectionPrincipalChart

/-! The intrinsic zero ideal of the same section is principal on the
image of its affine frame. The generator is transported by the
structure-ring isomorphism of that chart. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem nativeImageIdeal_of_principal_comap {B : CommRingCat.{u}}
    {Y : Scheme.{u}} (f : Spec B ⟶ Y) [IsOpenImmersion f]
    (I : Y.IdealSheafData) (b : B)
    (h : I.comap f = affineIdealSheaf B (Ideal.span {b})) :
    I.ideal ⟨f ''ᵁ ⊤, (isAffineOpen_top (Spec B)).image_of_isOpenImmersion f⟩ =
      Ideal.span {(f.appIso ⊤).inv (algebraMap B Γ(Spec B, ⊤) b)} := by
  let V : (Spec B).affineOpens := ⟨⊤, isAffineOpen_top (Spec B)⟩
  let U : Y.affineOpens := ⟨f ''ᵁ V, V.2.image_of_isOpenImmersion f⟩
  have ht := congrArg (fun J : (Spec B).IdealSheafData => J.ideal V) h
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
    affineIdealSheaf_top] at ht
  have hmap := congrArg (fun J => J.map (f.appIso V.1).inv.hom) ht
  rw [Ideal.map_comap_of_surjective _
    (ConcreteCategory.bijective_of_isIso (f.appIso V.1).inv).surjective,
    Ideal.map_span, Set.image_singleton, Ideal.map_span,
    Set.image_singleton] at hmap
  exact hmap

theorem nativeLineSectionImagePrincipalIdeal_exists {B : CommRingCat.{u}}
    {Y : Scheme.{u}} (f : Spec B ⟶ Y) [IsOpenImmersion f]
    (M : Y.Modules)
    (e : (Scheme.Modules.restrictFunctor f).obj M ≅
      SheafOfModules.unit (Spec B).ringCatSheaf)
    (s : Γ(M, ⊤)) (I : Y.IdealSheafData)
    (hI : ∀ y, idealSheafStalk I y = nativeGlobalLineSectionZeroIdeal M s y) :
    ∃ b : B,
      e.hom.app ⊤
        (M.presheaf.map (homOfLE (le_top : f ''ᵁ ⊤ ≤ ⊤)).op s) =
          algebraMap B Γ(Spec B, ⊤) b ∧
      I.ideal ⟨f ''ᵁ ⊤, (isAffineOpen_top (Spec B)).image_of_isOpenImmersion f⟩ =
        Ideal.span {(f.appIso ⊤).inv (algebraMap B Γ(Spec B, ⊤) b)} := by
  obtain ⟨t, b, hres, ht, hcomap⟩ := nativeLineSectionPrincipalChart_exists
    f M (SheafOfModules.unit (Spec B).ringCatSheaf) e (Iso.refl _) s I hI
  refine ⟨b, ?_, nativeImageIdeal_of_principal_comap f I b hcomap⟩
  have hr := congrArg (fun z => e.hom.app ⊤ z) hres
  have he := nativeModuleIso_inv_hom_apply e.symm ⊤ t
  exact hr.trans (he.trans ht)

end Ladic
