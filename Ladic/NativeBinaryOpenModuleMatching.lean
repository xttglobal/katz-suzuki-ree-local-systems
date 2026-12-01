/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits

/-! The module matching object for two original scheme opens. All
structural-module restrictions and overlap maps are independently
native. This constructs the global candidate before proving effective
gluing; it does not assume that the candidate restricts isomorphically
to the two given modules. -/
noncomputable section
namespace Ladic
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u
variable {X : Scheme.{u}}

def nativeOpenModuleRestrictionMap (U W : X.Opens) (h : W ≤ U) (M : U.toScheme.Modules) :
    (Scheme.Modules.pushforward U.ι).obj M ⟶
      (Scheme.Modules.pushforward W.ι).obj (M.restrict (X.homOfLE h)) :=
  (Scheme.Modules.pushforward U.ι).map
      ((Scheme.Modules.restrictAdjunction (X.homOfLE h)).unit.app M) ≫
    (Scheme.Modules.pushforwardComp (X.homOfLE h) U.ι).hom.app _ ≫
      (Scheme.Modules.pushforwardCongr (X.homOfLE_ι h)).hom.app _

theorem nativeOpenModuleRestrictionMap_isIso_app
    (U W T : X.Opens) (h : W ≤ U) (hT : T ⊓ U ≤ W)
    (M : U.toScheme.Modules) :
    IsIso ((nativeOpenModuleRestrictionMap U W h M).app T) := by
  let j := X.homOfLE h
  have hrange : U.ι ⁻¹ᵁ T ≤ j.opensRange := by
    change U.ι ⁻¹ᵁ T ≤ (X.homOfLE h).opensRange
    rw [Scheme.opensRange_homOfLE]
    simpa only [Scheme.Hom.preimage_inf, U.ι_preimage_self, inf_top_eq]
      using U.ι.preimage_mono hT
  have heq : j ''ᵁ (j ⁻¹ᵁ (U.ι ⁻¹ᵁ T)) = U.ι ⁻¹ᵁ T := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf]
    exact inf_eq_right.mpr hrange
  have hi : IsIso (homOfLE (j.image_preimage_le (U.ι ⁻¹ᵁ T))) := by
    have hh : homOfLE (j.image_preimage_le (U.ι ⁻¹ᵁ T)) = eqToHom heq :=
      Subsingleton.elim _ _
    rw [hh]
    infer_instance
  have hu : IsIso (((Scheme.Modules.restrictAdjunction j).unit.app M).app
      (U.ι ⁻¹ᵁ T)) := by
    change IsIso (M.presheaf.map (homOfLE (j.image_preimage_le (U.ι ⁻¹ᵁ T))).op)
    infer_instance
  unfold nativeOpenModuleRestrictionMap
  rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app,
    Scheme.Modules.pushforward_map_app]
  infer_instance

variable (U V : X.Opens) (M : U.toScheme.Modules) (N : V.toScheme.Modules)
  (e : M.restrict (X.homOfLE (inf_le_left : U ⊓ V ≤ U)) ≅
    N.restrict (X.homOfLE (inf_le_right : U ⊓ V ≤ V)))

def nativeBinaryOpenModuleMatching : X.Modules :=
  pullback (nativeOpenModuleRestrictionMap U (U ⊓ V) inf_le_left M)
    (nativeOpenModuleRestrictionMap V (U ⊓ V) inf_le_right N ≫
      (Scheme.Modules.pushforward (U ⊓ V).ι).map e.inv)

def nativeBinaryOpenModuleMatchingLeft :
    (nativeBinaryOpenModuleMatching U V M N e).restrict U.ι ⟶ M :=
  ((Scheme.Modules.restrictAdjunction U.ι).homEquiv _ _).symm (pullback.fst _ _)

def nativeBinaryOpenModuleMatchingRight :
    (nativeBinaryOpenModuleMatching U V M N e).restrict V.ι ⟶ N :=
  ((Scheme.Modules.restrictAdjunction V.ι).homEquiv _ _).symm (pullback.snd _ _)

theorem nativeBinaryOpenModuleMatching_condition :
    pullback.fst
        (nativeOpenModuleRestrictionMap U (U ⊓ V) inf_le_left M)
        (nativeOpenModuleRestrictionMap V (U ⊓ V) inf_le_right N ≫
          (Scheme.Modules.pushforward (U ⊓ V).ι).map e.inv) ≫
      nativeOpenModuleRestrictionMap U (U ⊓ V) inf_le_left M =
    pullback.snd
        (nativeOpenModuleRestrictionMap U (U ⊓ V) inf_le_left M)
        (nativeOpenModuleRestrictionMap V (U ⊓ V) inf_le_right N ≫
          (Scheme.Modules.pushforward (U ⊓ V).ι).map e.inv) ≫
      nativeOpenModuleRestrictionMap V (U ⊓ V) inf_le_right N ≫
        (Scheme.Modules.pushforward (U ⊓ V).ι).map e.inv :=
  pullback.condition

theorem nativeBinaryOpenModuleMatchingLeft_isIso :
    IsIso (nativeBinaryOpenModuleMatchingLeft U V M N e) := by
  let a := nativeOpenModuleRestrictionMap U (U ⊓ V) inf_le_left M
  let b := nativeOpenModuleRestrictionMap V (U ⊓ V) inf_le_right N ≫
    (Scheme.Modules.pushforward (U ⊓ V).ι).map e.inv
  have hp : IsIso ((Scheme.Modules.restrictFunctor U.ι).map (pullback.fst a b)) := by
    apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
    intro T
    let W := U.ι ''ᵁ T
    let E : X.Modules ⥤ Ab := SheafOfModules.evaluation X.ringCatSheaf (op W) ⋙
      forget₂ (ModuleCat (X.ringCatSheaf.obj.obj (op W))) Ab
    letI : PreservesFiniteLimits
        (SheafOfModules.evaluation X.ringCatSheaf (op W)) :=
      SheafOfModules.Finite.evaluationPreservesFiniteLimits X.ringCatSheaf (op W)
    letI : PreservesFiniteLimits
        (forget₂ (ModuleCat (X.ringCatSheaf.obj.obj (op W))) Ab) :=
      PreservesLimits.preservesFiniteLimits _
    letI : PreservesFiniteLimits E :=
      comp_preservesFiniteLimits
        (SheafOfModules.evaluation X.ringCatSheaf (op W))
        (forget₂ (ModuleCat (X.ringCatSheaf.obj.obj (op W))) Ab)
    letI : PreservesLimit (cospan a b) E := by
      infer_instance
    have hW : W ≤ U := by
      simpa only [Scheme.Opens.opensRange_ι] using U.ι.image_le_opensRange T
    have hb₀ : IsIso ((nativeOpenModuleRestrictionMap V (U ⊓ V) inf_le_right N).app W) :=
      nativeOpenModuleRestrictionMap_isIso_app V (U ⊓ V) W inf_le_right
        (inf_le_inf hW le_rfl) N
    have hb : IsIso (E.map b) := by
      change IsIso (b.app W)
      dsimp only [b]
      rw [Scheme.Modules.Hom.comp_app]
      infer_instance
    have he : E.map (pullback.fst a b) =
        (PreservesPullback.iso E a b).hom ≫ pullback.fst (E.map a) (E.map b) :=
      (PreservesPullback.iso_hom_fst E a b).symm
    change IsIso (E.map (pullback.fst a b))
    rw [he]
    infer_instance
  change IsIso ((Scheme.Modules.restrictFunctor U.ι).map (pullback.fst a b) ≫
    (Scheme.Modules.restrictAdjunction U.ι).counit.app M)
  infer_instance

theorem nativeBinaryOpenModuleMatchingRight_isIso :
    IsIso (nativeBinaryOpenModuleMatchingRight U V M N e) := by
  let a := nativeOpenModuleRestrictionMap U (U ⊓ V) inf_le_left M
  let b := nativeOpenModuleRestrictionMap V (U ⊓ V) inf_le_right N ≫
    (Scheme.Modules.pushforward (U ⊓ V).ι).map e.inv
  have hp : IsIso ((Scheme.Modules.restrictFunctor V.ι).map (pullback.snd a b)) := by
    apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
    intro T
    let W := V.ι ''ᵁ T
    let E : X.Modules ⥤ Ab := SheafOfModules.evaluation X.ringCatSheaf (op W) ⋙
      forget₂ (ModuleCat (X.ringCatSheaf.obj.obj (op W))) Ab
    letI : PreservesFiniteLimits
        (SheafOfModules.evaluation X.ringCatSheaf (op W)) :=
      SheafOfModules.Finite.evaluationPreservesFiniteLimits X.ringCatSheaf (op W)
    letI : PreservesFiniteLimits
        (forget₂ (ModuleCat (X.ringCatSheaf.obj.obj (op W))) Ab) :=
      PreservesLimits.preservesFiniteLimits _
    letI : PreservesFiniteLimits E :=
      comp_preservesFiniteLimits
        (SheafOfModules.evaluation X.ringCatSheaf (op W))
        (forget₂ (ModuleCat (X.ringCatSheaf.obj.obj (op W))) Ab)
    letI : PreservesLimit (cospan a b) E := by
      infer_instance
    have hW : W ≤ V := by
      simpa only [Scheme.Opens.opensRange_ι] using V.ι.image_le_opensRange T
    have ha : IsIso (E.map a) := by
      change IsIso ((nativeOpenModuleRestrictionMap U (U ⊓ V) inf_le_left M).app W)
      exact nativeOpenModuleRestrictionMap_isIso_app U (U ⊓ V) W inf_le_left
        (le_inf inf_le_right (inf_le_left.trans hW)) M
    have he : E.map (pullback.snd a b) =
        (PreservesPullback.iso E a b).hom ≫ pullback.snd (E.map a) (E.map b) :=
      (PreservesPullback.iso_hom_snd E a b).symm
    change IsIso (E.map (pullback.snd a b))
    rw [he]
    infer_instance
  change IsIso ((Scheme.Modules.restrictFunctor V.ι).map (pullback.snd a b) ≫
    (Scheme.Modules.restrictAdjunction V.ι).counit.app N)
  infer_instance

def nativeBinaryOpenModuleMatchingLeftIso :
    (nativeBinaryOpenModuleMatching U V M N e).restrict U.ι ≅ M := by
  letI := nativeBinaryOpenModuleMatchingLeft_isIso U V M N e
  exact asIso (nativeBinaryOpenModuleMatchingLeft U V M N e)

def nativeBinaryOpenModuleMatchingRightIso :
    (nativeBinaryOpenModuleMatching U V M N e).restrict V.ι ≅ N := by
  letI := nativeBinaryOpenModuleMatchingRight_isIso U V M N e
  exact asIso (nativeBinaryOpenModuleMatchingRight U V M N e)

end Ladic
