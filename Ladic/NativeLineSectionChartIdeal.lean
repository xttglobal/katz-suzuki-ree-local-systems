/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NativeOpenDifferentialPushforward
public import Ladic.NativeOpenLineNativeLinearCoordinate
public import Ladic.LineBasisCoefficientIdeal
public import Ladic.IdealSheafStalkOpen
public import Ladic.EffectiveCartierDivisorData
public import Ladic.NativeModuleLocalSectionLifts

/-! The affine principal coefficient ideal of a line section has precisely
the stalk image of its intrinsic quotient annihilator. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {B : CommRingCat.{u}} {Y : Scheme.{u}} (f : Spec B ⟶ Y) [IsOpenImmersion f]
  (M : Y.Modules) (N : (Spec B).Modules)
  (e : (Scheme.Modules.restrictFunctor f).obj M ≅ N)
  (c : N ≅ SheafOfModules.unit (Spec B).ringCatSheaf)

def nativeGlobalLineSectionZeroIdeal (s : Γ(M, ⊤)) (y : Y) : Ideal (Y.presheaf.stalk y) :=
  Module.annihilator (Y.presheaf.stalk y)
    (M.presheaf.stalk y ⧸ Submodule.span (Y.presheaf.stalk y) {M.presheaf.germ ⊤ y trivial s})

theorem affinePrincipalIdealSheaf_stalk_germ (b : B) (x : Spec B) :
    idealSheafStalk (affineIdealSheaf B (Ideal.span {b})) x =
      Ideal.span {(Spec B).presheaf.germ ⊤ x trivial (algebraMap B Γ(Spec B, ⊤) b)} := by
  rw [idealSheafStalk_eq_map_germ _ ⟨⊤, isAffineOpen_top (Spec B)⟩ x trivial,
    affineIdealSheaf_top, Ideal.map_span, Set.image_singleton,
    Ideal.map_span, Set.image_singleton]
  rfl

theorem nativeGlobalLineSection_chart_coefficient (s : Γ(M, ⊤)) (t : Γ(N, ⊤))
    (hres : M.presheaf.map (homOfLE (le_top : f ''ᵁ (⊤ : (Spec B).Opens) ≤ ⊤)).op s =
      e.inv.app ⊤ t) (x : Spec B) :
    (nativeOpenLineStalkCoordinate f M N e c x).hom (M.presheaf.germ ⊤ (f x) trivial s) =
      (asIso (f.stalkMap x)).inv ((Spec B).presheaf.germ ⊤ x trivial (c.hom.app ⊤ t)) := by
  have hg := M.presheaf.germ_res_apply
    (homOfLE (le_top : f ''ᵁ (⊤ : (Spec B).Opens) ≤ ⊤)) (f x) (by simp) s
  have hc := nativeOpenLineStalkCoordinate_germ f M N e c x ⊤ trivial (e.inv.app ⊤ t)
  have he := nativeModuleIso_inv_hom_apply e.symm ⊤ t
  exact (congrArg (nativeOpenLineStalkCoordinate f M N e c x).hom hg).symm.trans
    ((congrArg (fun z => (nativeOpenLineStalkCoordinate f M N e c x).hom
      (M.presheaf.germ (f ''ᵁ (⊤ : (Spec B).Opens)) (f x) (by simp) z)) hres).trans
      (hc.trans (congrArg (fun z => (asIso (f.stalkMap x)).inv
        ((Spec B).presheaf.germ ⊤ x trivial (c.hom.app ⊤ z))) he)))

theorem nativeGlobalLineSection_affineIdeal_stalk (s : Γ(M, ⊤)) (t : Γ(N, ⊤)) (b : B)
    (hres : M.presheaf.map (homOfLE (le_top : f ''ᵁ (⊤ : (Spec B).Opens) ≤ ⊤)).op s =
      e.inv.app ⊤ t)
    (ht : c.hom.app ⊤ t = algebraMap B Γ(Spec B, ⊤) b) (x : Spec B) :
    idealSheafStalk (affineIdealSheaf B (Ideal.span {b})) x =
      (nativeGlobalLineSectionZeroIdeal M s (f x)).map (f.stalkMap x).hom := by
  have ha := lineSectionQuotient_annihilator
    (nativeOpenLineStalkNativeLinearCoordinate f M N e c x) (M.presheaf.germ ⊤ (f x) trivial s)
  change nativeGlobalLineSectionZeroIdeal M s (f x) =
    Ideal.span {(nativeOpenLineStalkCoordinate f M N e c x).hom
      (M.presheaf.germ ⊤ (f x) trivial s)} at ha
  rw [ha, Ideal.map_span, Set.image_singleton,
    nativeGlobalLineSection_chart_coefficient f M N e c s t hres x, ht]
  have he := ConcreteCategory.congr_hom (asIso (f.stalkMap x)).inv_hom_id
    ((Spec B).presheaf.germ ⊤ x trivial (algebraMap B Γ(Spec B, ⊤) b))
  exact (affinePrincipalIdealSheaf_stalk_germ b x).trans (congrArg (fun z => Ideal.span {z}) he).symm

end Ladic
